/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Basic

/-!
# Quantum divided powers in braided tensor products

If `x` and `y` are homogeneous of degrees `i` and `j` and `χ j i = q ^ 2`, then `x ⊗ 1` and `1 ⊗ y`
commute up to `q ^ 2` in the braided tensor product. For `n` with `[n]_q! ≠ 0`, the divided-power
`q`-binomial theorem expands the `n`-th divided power of `x ⊗ 1 + 1 ⊗ y`. For a primitive element of
a braided bialgebra this is the coproduct of its `n`-th divided power.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §1.4.2.
-/

public section

namespace TauCeti.BraidedTensorProduct

variable {K G₁ G₂ A B : Type*} [Field K] [AddMonoid G₁] [AddMonoid G₂] [DecidableEq G₁]
  [DecidableEq G₂] [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]
  (𝒜 : G₁ → Submodule K A) [GradedAlgebra 𝒜] (ℬ : G₂ → Submodule K B) [GradedAlgebra ℬ]
  (χ : AddChar G₂ (AddChar G₁ K))

/-- For homogeneous `x` and `y` with braiding scalar `q ^ 2` and `[n]_q! ≠ 0`,
`(x ⊗ 1 + 1 ⊗ y)^(n) = ∑ a + b = n, q ^ (a * b) • x^(a) ⊗ y^(b)`. -/
theorem quantumDividedPower_tmul_one_add_one_tmul {q : K} {x : A} {y : B} {i : G₁} {j : G₂}
    (hx : x ∈ 𝒜 i) (hy : y ∈ ℬ j) (hq : χ j i = q ^ 2) {n : ℕ} (hn : quantumFactorial q n ≠ 0) :
    quantumDividedPower q (tmul 𝒜 ℬ χ x 1 + tmul 𝒜 ℬ χ 1 y) n =
      ∑ p ∈ Finset.antidiagonal n, q ^ (p.1 * p.2) •
        tmul 𝒜 ℬ χ (quantumDividedPower q x p.1) (quantumDividedPower q y p.2) := by
  have h1 (a : A) (b : B) : includeLeft 𝒜 ℬ χ a * includeRight 𝒜 ℬ χ b = tmul 𝒜 ℬ χ a b := by
    rw [includeLeft_apply, includeRight_apply, tmul_one_mul_one_tmul]
  rw [← includeLeft_apply, ← includeRight_apply, quantumDividedPower_add (q := q) ?_ hn,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  · simp only [← map_quantumDividedPower, h1]
  · rw [h1, includeRight_mul_includeLeft_of_mem 𝒜 ℬ χ hx hy, hq, h1]

end TauCeti.BraidedTensorProduct
