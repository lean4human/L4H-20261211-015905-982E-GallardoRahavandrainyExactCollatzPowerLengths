import Mathlib

def wishpool_target_prop : Prop :=
  let X : Polynomial (ZMod 2) := Polynomial.X
  let M₁ : Polynomial (ZMod 2) := X ^ 2 + X + 1
  let oddPart := fun S : Polynomial (ZMod 2) =>
    S.divByMonic (X ^ S.rootMultiplicity 0 * (X - Polynomial.C 1) ^ S.rootMultiplicity 1)
  ∀ r j : ℕ, 1 ≤ r → j < 2 ^ (r - 1) →
    let A : Polynomial (ZMod 2) := M₁ ^ (2 ^ r - j) + 1
    let oddAt := fun k : ℕ =>
      Nat.rec (motive := fun _ => Polynomial (ZMod 2))
        (oddPart A) (fun _ F => oddPart (1 + M₁ * F)) k
    oddAt j = 1 ∧ ∀ k : ℕ, k < j → oddAt k ≠ 1
