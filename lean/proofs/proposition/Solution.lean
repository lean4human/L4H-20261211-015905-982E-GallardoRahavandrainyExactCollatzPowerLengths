import Target

open Polynomial

noncomputable def GR.y : (ZMod 2)[X] := X * (X - C 1)
noncomputable def GR.M : (ZMod 2)[X] := X ^ 2 + X + 1
noncomputable def GR.odd (p : (ZMod 2)[X]) :=
  p /ₘ (X ^ p.rootMultiplicity 0 * (X - C 1) ^ p.rootMultiplicity 1)
noncomputable def GR.step (p : (ZMod 2)[X]) := GR.odd (1 + GR.M * p)
noncomputable def GR.start (n : ℕ) := GR.odd (GR.M ^ n + 1)

open GR

theorem GR.my : M = y + 1 := by
  unfold M y
  rw [CharTwo.sub_eq_add, map_one]
  ring

theorem GR.yn : y ≠ 0 :=
  mul_ne_zero X_ne_zero (monic_X_sub_C _).ne_zero

theorem GR.mn : M ≠ 0 := by
  intro h
  have e := congrArg (eval 0) h
  simp [M] at e

theorem GR.strip (p : (ZMod 2)[X]) : GR.odd (y * p) = GR.odd p := by
  by_cases hp : p = 0
  · simp [hp]
  have h0 : y.rootMultiplicity 0 = 1 := by
    rw [show y = (X - C 0) * (X - C 1) by simp [y],
      rootMultiplicity_mul (mul_ne_zero (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero)]
    rw [rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
    simp
  have h1 : y.rootMultiplicity 1 = 1 := by
    rw [show y = (X - C 0) * (X - C 1) by simp [y],
      rootMultiplicity_mul (mul_ne_zero (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero)]
    rw [rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
    simp
  unfold GR.odd
  rw [rootMultiplicity_mul (mul_ne_zero yn hp), rootMultiplicity_mul (mul_ne_zero yn hp),
    h0, h1, pow_add, pow_add, pow_one, pow_one, mul_mul_mul_comm]
  change y * p /ₘ (y * _) = _
  have hym : y.Monic := monic_X.mul (monic_X_sub_C _)
  have hm := (monic_X (R := ZMod 2)).pow (p.rootMultiplicity 0)
  have hd := hm.mul ((monic_X_sub_C 1).pow (p.rootMultiplicity 1))
  have hc : IsCoprime (X : (ZMod 2)[X]) (X - C 1) := by
    simpa only [map_zero, sub_zero] using
      (isCoprime_X_sub_C_of_isUnit_sub (show IsUnit ((0 : ZMod 2) - 1) by simp))
  have ha : X ^ p.rootMultiplicity 0 ∣ p := by
    simpa only [map_zero, sub_zero] using pow_rootMultiplicity_dvd p 0
  obtain ⟨q,hq⟩ := (hc.pow_left.pow_right).mul_dvd ha (pow_rootMultiplicity_dvd p 1)
  conv_lhs => arg 1; rw [hq, ← mul_assoc]
  conv_rhs => arg 1; rw [hq]
  rw [mul_divByMonic_cancel_left _ (hym.mul hd), mul_divByMonic_cancel_left _ hd]

theorem GR.stripPow (n : ℕ) (p : (ZMod 2)[X]) :
    GR.odd (y ^ n * p) = GR.odd p := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, strip, ih]

theorem GR.fixed (p : (ZMod 2)[X]) (h : ∀ x : ZMod 2, p.eval x = 1) :
    GR.odd p = p := by
  have e (x : ZMod 2) : p.rootMultiplicity x = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot, h])
  simp [GR.odd, e]

theorem GR.frob (r : ℕ) : M ^ (2 ^ r) = y ^ (2 ^ r) + 1 := by
  rw [my, add_pow_char_pow, one_pow]

-- Within a block each step transfers one factor of y to M.
theorem GR.walk (b : ℕ) (Q : (ZMod 2)[X]) (hQ : Q ≠ 0) :
    let F := fun i : ℕ => 1 + y ^ (b-i) * M ^ i * Q
    (step^[b] (GR.odd (F 0)) = GR.odd (F b)) ∧
    ∀ i < b, step^[i] (GR.odd (F 0)) ≠ 1 := by
  intro F
  have hf (i : ℕ) (hi : i < b) : GR.odd (F i) = F i := by
    apply fixed
    intro x
    have hy : y.eval x = 0 := by rw [y, eval_mul, eval_sub, eval_X, eval_C]; fin_cases x <;> decide
    simp [F, hy, zero_pow (show b-i ≠ 0 by omega)]
  have it (i : ℕ) (hi : i ≤ b) : step^[i] (GR.odd (F 0)) = GR.odd (F i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega), hf i hi]
      have h : 1 + M * F i = y * F (i+1) := by
        unfold F
        rw [show b-i = (b-(i+1))+1 by omega, pow_succ, pow_succ M, mul_add, mul_one,
          ← add_assoc, show 1 + M = y by rw [my, add_comm 1, add_assoc,
            CharTwo.add_self_eq_zero, add_zero]]
        ring
      unfold step
      rw [h, strip]
  refine ⟨it b le_rfl, ?_⟩
  intro i hi
  rw [it i hi.le, hf i hi]
  exact fun he => (mul_ne_zero (mul_ne_zero (pow_ne_zero _ yn) (pow_ne_zero _ mn)) hQ)
    (add_left_cancel (he.trans (add_zero 1).symm))

theorem GR.block (r c : ℕ) (hc : 2 ≤ c) :
    let b := 2 ^ r
    let a := b * (2*c-1)
    step^[b] (start a) = start (a+b) ∧ ∀ i < b, step^[i] (start a) ≠ 1 := by
  intro b a
  let d := 2 ^ (r+1) * (c-1)
  have hb : M ^ b = y ^ b + 1 := frob r
  have ha : a = d + b := by
    unfold a d b
    rw [pow_succ, show 2*c-1 = 2*(c-1)+1 by omega]
    ring
  have hd : y ^ (b+b) ∣ M ^ d + 1 := by
    have u := sub_dvd_pow_sub_pow (M ^ (2 ^ (r+1))) 1 (c-1)
    rw [one_pow, ← pow_mul, CharTwo.sub_eq_add, CharTwo.sub_eq_add,
      frob (r+1), add_assoc, CharTwo.add_self_eq_zero, add_zero] at u
    rw [show b+b = 2^(r+1) by unfold b; rw [pow_succ]; omega]
    exact u
  obtain ⟨P,hP⟩ := hd
  have hp : P ≠ 0 := by
    intro he
    rw [he, mul_zero] at hP
    have h : M ^ d = 1 := by
      apply add_right_cancel (b := (1 : (ZMod 2)[X]))
      rw [hP, CharTwo.add_self_eq_zero]
    have hdpos : 0 < d := Nat.mul_pos (by positivity) (by omega)
    have hm : M.natDegree = 2 := by
      have hy : y.natDegree = 2 := by
        rw [y, natDegree_mul X_ne_zero (monic_X_sub_C _).ne_zero,
          natDegree_X, natDegree_X_sub_C]
      rw [my, natDegree_add_eq_left_of_natDegree_lt (by rw [hy, natDegree_one]; decide), hy]
    have e := congrArg natDegree h
    rw [natDegree_pow, hm, natDegree_one] at e
    omega
  let Q := M ^ b * P
  have eq : M ^ a + 1 = y ^ b * (1 + y ^ b * Q) := by
    have e : M ^ d = y ^ (b+b) * P + 1 := by
      rw [← hP, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [ha, pow_add, e, pow_add]
    unfold Q
    rw [add_mul, one_mul, add_assoc, hb, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    ring
  have en : M ^ (a+b) + 1 = y ^ (b+b) * (1 + M ^ b * Q) := by
    have e : M ^ a = y ^ b * (1 + y ^ b * Q) + 1 := by
      rw [← eq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [pow_add, pow_add, e, add_mul, one_mul, add_assoc, hb,
      add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hz : y ^ b + y ^ b = 0 := CharTwo.add_self_eq_zero _
    linear_combination hz
  have w := walk b Q (mul_ne_zero (pow_ne_zero _ mn) hp)
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, one_mul] at w
  unfold start
  rw [eq, en, stripPow, stripPow]
  exact w

theorem GR.segment (r c j : ℕ) (hc : 2 ≤ c) (hj : j < 2^r) :
    let n := 2^r*c
    step^[j] (start (n-j)) = start n ∧ ∀ i < j, step^[i] (start (n-j)) ≠ 1 := by
  induction r generalizing c j with
  | zero =>
    have : j = 0 := by simp at hj; omega
    subst j
    simp
  | succ r ih =>
    rw [pow_succ] at hj ⊢
    intro n
    by_cases h : j < 2^r
    · simpa only [n, mul_assoc] using ih (2*c) j (by omega) h
    let b := 2^r
    let q := j-b
    let a := b*(2*c-1)
    have hn : n = a+b := by
      unfold n a b
      rw [mul_assoc, ← mul_add_one, Nat.sub_add_cancel (by omega)]
    have hjq : j = b+q := by unfold q b; omega
    have hq : q < 2^r := by unfold q b; omega
    have hsub : n-j = a-q := by omega
    obtain ⟨u,v⟩ := ih (2*c-1) q (by omega) hq
    obtain ⟨s,t⟩ := block r c hc
    change step^[q] (start (a-q)) = start a at u
    rw [hsub]
    constructor
    · rw [hjq, Function.iterate_add_apply, u, hn]
      exact s
    · intro i hi
      by_cases he : i < q
      · exact v i he
      rw [show i = i-q+q by omega, Function.iterate_add_apply, u]
      exact t (i-q) (show i-q < b by omega)

theorem wishpool_solution : wishpool_target_prop := by
  intro r j hr hj
  have hs := segment (r-1) 2 j le_rfl hj
  have hr' : 2^(r-1)*2 = 2^r := by rw [← pow_succ, Nat.sub_add_cancel hr]
  dsimp only at hs
  rw [hr'] at hs
  have ht : start (2^r) = 1 := by
    unfold start
    rw [frob, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    simpa using (stripPow (2^r) 1).trans (fixed 1 (by simp))
  rw [ht] at hs
  let A := M ^ (2^r-j) + 1
  let F := fun k : ℕ => Nat.rec (motive := fun _ => (ZMod 2)[X])
    (GR.odd A) (fun _ p => step p) k
  have e (k : ℕ) : F k = step^[k] (start (2^r-j)) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  change F j = 1 ∧ ∀ k < j, F k ≠ 1
  simp only [e]
  exact hs
