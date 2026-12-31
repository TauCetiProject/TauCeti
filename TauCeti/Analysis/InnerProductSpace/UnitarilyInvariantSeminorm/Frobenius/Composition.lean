/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic

/-!
# The Frobenius seminorm of a composition

Let `A : E → F` and `C : F → G` be linear maps between finite-dimensional inner product spaces,
where `E`, `F` and `G` may be different. If `C` is bounded by `c`, then `‖C A‖_F ≤ c ‖A‖_F`
(`LinearMap.frobenius_comp_le_left`), and if `A` is bounded by `c ≥ 0`, then `‖C A‖_F ≤ c ‖C‖_F`
(`LinearMap.frobenius_comp_le_right`).

For the factors that are endomorphisms, these are the ideal inequalities
`TauCeti.UnitarilyInvariantSeminorm.map_comp_le_left` and
`TauCeti.UnitarilyInvariantSeminorm.map_comp_le_right`, which hold for every unitarily invariant
seminorm. Such a seminorm is attached to one pair of spaces, whereas the Frobenius seminorm is
defined for all of them.
-/

public section

open Module LinearMap

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

omit [FiniteDimensional 𝕜 F] in
/-- If `‖C y‖ ≤ c * ‖y‖` for every `y`, then `‖C A‖_F ≤ c ‖A‖_F`. -/
theorem _root_.LinearMap.frobenius_comp_le_left (C : F →ₗ[𝕜] G) (A : E →ₗ[𝕜] F) {c : ℝ}
    (hC : ∀ y, ‖C y‖ ≤ c * ‖y‖) :
    frobenius 𝕜 E G (C ∘ₗ A) ≤ c * frobenius 𝕜 E F A := by
  rcases lt_or_ge c 0 with hc | hc
  · -- A negative constant forces `F = 0`.
    have hA : A = 0 := LinearMap.ext fun x ↦ norm_le_zero_iff.mp <|
      nonpos_of_mul_nonneg_right ((norm_nonneg _).trans (hC (A x))) hc
    simp [hA]
  let b := stdOrthonormalBasis 𝕜 E
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (apply_nonneg _ _))
  rw [mul_pow, sq_frobenius_apply b, sq_frobenius_apply b, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC (A (b i))) 2

/-- If `0 ≤ c` and `‖A x‖ ≤ c * ‖x‖` for every `x`, then `‖C A‖_F ≤ c ‖C‖_F`. -/
theorem _root_.LinearMap.frobenius_comp_le_right [FiniteDimensional 𝕜 G] (C : F →ₗ[𝕜] G)
    (A : E →ₗ[𝕜] F) {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ x, ‖A x‖ ≤ c * ‖x‖) :
    frobenius 𝕜 E G (C ∘ₗ A) ≤ c * frobenius 𝕜 F G C := by
  rw [← frobenius_adjoint, adjoint_comp, ← frobenius_adjoint C]
  exact frobenius_comp_le_left _ _ (norm_adjoint_apply_le hc hA)

end TauCeti.UnitarilyInvariantSeminorm
