/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.InnerProductSpace.Operator.VectorFunctional

/-!
# Vector functionals of a representation

For a representation `π` of a C⋆-algebra `A` on a Hilbert space `H` and a vector `ξ` of `H`, the
functional `a ↦ ⟪ξ, π a ξ⟫` is positive (`NonUnitalStarAlgHom.vectorPositiveFunctional`), and its
norm is at most `‖ξ‖ ^ 2` (`NonUnitalStarAlgHom.norm_vectorPositiveFunctional_le`). Its value at
`star a * a` is `‖π a ξ‖ ^ 2` (`NonUnitalStarAlgHom.inner_apply_star_mul_self_apply`).

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.
-/

public section

open scoped CStarAlgebra ComplexOrder InnerProductSpace

namespace NonUnitalStarAlgHom

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a representation `π` of a star ring, `⟪ξ, π (star a * a) ξ⟫ = ‖π a ξ‖ ^ 2`. -/
theorem inner_apply_star_mul_self_apply {R : Type*} [NonUnitalSemiring R] [Module ℂ R] [Star R]
    (π : R →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (a : R) :
    ⟪ξ, π (star a * a) ξ⟫_ℂ = ((‖π a ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)

/-- The vector functional `a ↦ ⟪ξ, π a ξ⟫` of a representation `π` of a C⋆-algebra, as a positive
continuous functional. -/
noncomputable def vectorPositiveFunctional : A →P[ℂ] ℂ :=
  .mk₀ ((TauCeti.vectorFunctional ξ ξ).comp ⟨(π : A →ₗ[ℂ] H →L[ℂ] H), map_continuous π⟩)
    fun a ha ↦ by
      obtain ⟨x, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
      rw [ContinuousLinearMap.comp_apply, TauCeti.vectorFunctional_apply]
      -- the bundled continuous linear map underlying `π` has the values of `π`
      change 0 ≤ ⟪ξ, π (star x * x) ξ⟫_ℂ
      rw [inner_apply_star_mul_self_apply]
      exact Complex.zero_le_real.mpr (sq_nonneg _)

@[simp]
theorem vectorPositiveFunctional_apply (a : A) :
    π.vectorPositiveFunctional ξ a = ⟪ξ, π a ξ⟫_ℂ := by
  rw [vectorPositiveFunctional, PositiveContinuousLinearMap.mk₀_apply,
    ContinuousLinearMap.comp_apply, TauCeti.vectorFunctional_apply]
  -- the bundled continuous linear map underlying `π` has the values of `π`
  rfl

/-- The vector functional of `ξ` has norm at most `‖ξ‖ ^ 2`. -/
theorem norm_vectorPositiveFunctional_le :
    ‖(π.vectorPositiveFunctional ξ : A →L[ℂ] ℂ)‖ ≤ ‖ξ‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
  rw [PositiveContinuousLinearMap.coe_toContinuousLinearMap, vectorPositiveFunctional_apply]
  calc ‖⟪ξ, π a ξ⟫_ℂ‖ ≤ ‖ξ‖ * (‖a‖ * ‖ξ‖) :=
        (norm_inner_le_norm _ _).trans (by
          gcongr
          exact (π a).le_of_opNorm_le (norm_apply_le π a) ξ)
    _ = ‖ξ‖ ^ 2 * ‖a‖ := by ring

end NonUnitalStarAlgHom
