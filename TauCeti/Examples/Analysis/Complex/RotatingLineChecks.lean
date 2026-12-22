/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.RotatingLine.Isomorphism
public import TauCeti.Analysis.Complex.Wirtinger.ConstantForcing

/-!
# Checks for the normalized disc problem with rotating-line boundary values

The normalized disc solver `TauCeti.rotatingLineAugmentedEquiv` inverts the augmented operator
`u ↦ (∂u/∂(conj z), u 0, ∂ₛu(0))` on the elements of `C^{1,α}(D)` with boundary values on the
rotating lines `e^{3iθ/2} ℝ`. With zero forcing its inverse is the cubic
`a + b z + conj b z² + conj a z³` (`TauCeti.extend_rotatingLineAugmentedEquiv_symm_zero`). This
file evaluates it on the basis vectors of the centre value and the first jet, and checks the
normalization `∂/∂(conj z) = (∂ₛ + i ∂ₜ) / 2` of the operator.

* Centre value `1` and first jet `0` give `h(z) = 1 + z³`
  (`TauCeti.Examples.RotatingLine.extend_symm_zero_one_zero`). On the unit circle
  `e^{-3iθ/2} h(e^{iθ}) = 2 cos (3θ/2)` is real (`exp_mul_one_add_exp_pow_three`), which is the
  boundary condition.
* Centre value `0` and first jet `1` give `h(z) = z + z²`
  (`TauCeti.Examples.RotatingLine.extend_symm_zero_zero_one`), with
  `e^{-3iθ/2} h(e^{iθ}) = 2 cos (θ / 2)` (`exp_mul_exp_add_exp_pow_two`). This `h` is a nonzero
  solution with zero forcing whose centre value vanishes, so the centre value alone does not
  determine a solution (`exists_ne_zero_conjWirtingerDerivL_eq_zero_extend_zero_eq_zero`), while
  the centre value and the first jet together do
  (`eq_zero_of_augmentedConjWirtingerDerivL_eq_zero`).
* `∂(conj z)/∂(conj z) = 1` and `∂z/∂(conj z) = 0` (`conjWirtingerDeriv_conj_apply_one`,
  `conjWirtingerDeriv_id_apply_one`): without the factor `1 / 2` the first value would be `2`.
-/

public section

noncomputable section

open Complex Metric TauCeti.CkHolderSpaceOn
open scoped ComplexConjugate NNReal

namespace TauCeti.Examples.RotatingLine

variable {α : ℝ≥0}

/-- The solution with zero forcing, centre value `1` and first jet `0` is `1 + z³`. -/
theorem extend_symm_zero_one_zero (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ((rotatingLineAugmentedEquiv hα0 hα1).symm (0, 1, 0) :
        CkHolderSpaceOn 1 α (unitBallOpens ℂ) ℂ).extend z = 1 + z ^ 3 := by
  simpa using extend_rotatingLineAugmentedEquiv_symm_zero hα0 hα1 1 0 hz

/-- On the unit circle `1 + z³` lies on the rotating lines `e^{3iθ/2} ℝ`:
`e^{-3iθ/2} (1 + e^{3iθ}) = 2 cos (3θ/2)`. -/
theorem exp_mul_one_add_exp_pow_three (θ : ℝ) :
    exp (-(3 * θ / 2 : ℝ) * I) * (1 + exp (θ * I) ^ 3) = 2 * Real.cos (3 * θ / 2) := by
  rw [← exp_natCast_mul, ofReal_cos, two_cos, mul_add, mul_one, ← exp_add]
  push_cast
  ring_nf

/-- The solution with zero forcing, centre value `0` and first jet `1` is `z + z²`. -/
theorem extend_symm_zero_zero_one (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ((rotatingLineAugmentedEquiv hα0 hα1).symm (0, 0, 1) :
        CkHolderSpaceOn 1 α (unitBallOpens ℂ) ℂ).extend z = z + z ^ 2 := by
  simpa using extend_rotatingLineAugmentedEquiv_symm_zero hα0 hα1 0 1 hz

/-- On the unit circle `z + z²` lies on the rotating lines `e^{3iθ/2} ℝ`:
`e^{-3iθ/2} (e^{iθ} + e^{2iθ}) = 2 cos (θ / 2)`. -/
theorem exp_mul_exp_add_exp_pow_two (θ : ℝ) :
    exp (-(3 * θ / 2 : ℝ) * I) * (exp (θ * I) + exp (θ * I) ^ 2) = 2 * Real.cos (θ / 2) := by
  rw [← exp_natCast_mul, ofReal_cos, two_cos, mul_add, ← exp_add, ← exp_add]
  push_cast
  ring_nf

/-- **The centre value alone leaves a nonzero kernel.** Some nonzero element of `C^{1,α}(D)` with
boundary values on the rotating lines `e^{3iθ/2} ℝ` has `∂u/∂(conj z) = 0` and `u 0 = 0`: the
solution `z + z²`, with first jet `1`. -/
theorem exists_ne_zero_conjWirtingerDerivL_eq_zero_extend_zero_eq_zero (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ u ∈ rotatingLineSubspace 3 α, conjWirtingerDerivL α (unitBallOpens ℂ) ℂ u = 0 ∧
      u.extend 0 = 0 ∧ u ≠ 0 := by
  set u := (rotatingLineAugmentedEquiv hα0 hα1).symm (0, 0, 1)
  have hu := (rotatingLineAugmentedEquiv hα0 hα1).apply_symm_apply (0, 0, 1)
  rw [rotatingLineAugmentedEquiv_apply, augmentedConjWirtingerDerivL_apply] at hu
  simp only [Prod.mk.injEq] at hu
  refine ⟨u, u.property, hu.1, hu.2.1, fun h ↦ ?_⟩
  have h1 := hu.2.2
  rw [h] at h1
  simp at h1

/-- **The centre value and the first jet determine the solution.** An element of `C^{1,α}(D)` with
boundary values on the rotating lines `e^{3iθ/2} ℝ`, with `∂u/∂(conj z) = 0`, `u 0 = 0` and
`∂ₛu(0) = 0`, vanishes: the kernel cubic `a₀ + a₁ z + conj a₁ z² + conj a₀ z³` has `a₀ = a₁ = 0`. -/
theorem eq_zero_of_augmentedConjWirtingerDerivL_eq_zero
    {u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) ℂ} (hu : u ∈ rotatingLineSubspace 3 α)
    (h : augmentedConjWirtingerDerivL α ℂ u = 0) : u = 0 :=
  injOn_augmentedConjWirtingerDerivL hu (zero_mem _) (h.trans (map_zero _).symm)

/-- The normalization `∂/∂(conj z) = (∂ₛ + i ∂ₜ) / 2`: `∂(conj z)/∂(conj z) = 1`. -/
theorem conjWirtingerDeriv_conj_apply_one (z : ℂ) :
    conjWirtingerDeriv (fun w : ℂ ↦ conj w) z 1 = 1 := by
  simpa using conjWirtingerDeriv_conj_sub_smul_apply_one 0 (1 : ℂ) z

/-- `∂z/∂(conj z) = 0`. -/
theorem conjWirtingerDeriv_id_apply_one (z : ℂ) : conjWirtingerDeriv (id : ℂ → ℂ) z 1 = 0 := by
  simp

end TauCeti.Examples.RotatingLine
