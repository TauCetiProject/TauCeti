/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import TauCeti.Analysis.InnerProductSpace.Positive.VectorFunctional

/-!
# Vector functionals of a representation

For a representation `π` of a C⋆-algebra `A` on a Hilbert space `H` and a vector `ξ` of `H`, the
functional `a ↦ ⟪ξ, π a ξ⟫` is positive (`NonUnitalStarAlgHom.vectorPositiveFunctional`), and its
norm is at most `‖ξ‖ ^ 2` (`NonUnitalStarAlgHom.norm_vectorPositiveFunctional_le`), with equality
if `A` is unital and `π 1 = 1`
(`NonUnitalStarAlgHom.norm_vectorPositiveFunctional_of_map_one`). So a unit vector gives a state.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.
-/

public section

open scoped ComplexOrder InnerProductSpace

namespace NonUnitalStarAlgHom

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section NonUnital

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)

/-- The vector functional `a ↦ ⟪ξ, π a ξ⟫` of a representation `π` of a C⋆-algebra, as a positive
continuous functional. -/
noncomputable def vectorPositiveFunctional : A →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.ofClass
    ((ContinuousLinearMap.innerPositiveLinearMap ℂ ξ).comp (.ofClass π))

@[simp]
theorem vectorPositiveFunctional_apply (a : A) :
    π.vectorPositiveFunctional ξ a = ⟪ξ, π a ξ⟫_ℂ := by
  simp [vectorPositiveFunctional, PositiveLinearMap.ofClass]

/-- The vector functional of `ξ` has norm at most `‖ξ‖ ^ 2`. -/
theorem norm_vectorPositiveFunctional_le :
    ‖(π.vectorPositiveFunctional ξ : A →L[ℂ] ℂ)‖ ≤ ‖ξ‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
  rw [PositiveContinuousLinearMap.coe_toContinuousLinearMap, vectorPositiveFunctional_apply,
    ← ContinuousLinearMap.innerPositiveLinearMap_apply]
  refine (ContinuousLinearMap.norm_innerPositiveLinearMap_apply_le ξ (π a)).trans ?_
  gcongr
  exact norm_apply_le π a

end NonUnital

/-- The vector functional of `ξ` for a unital representation of a unital C⋆-algebra has norm
`‖ξ‖ ^ 2`. -/
theorem norm_vectorPositiveFunctional_of_map_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : π 1 = 1) (ξ : H) :
    ‖(π.vectorPositiveFunctional ξ : A →L[ℂ] ℂ)‖ = ‖ξ‖ ^ 2 := by
  have h := (π.vectorPositiveFunctional ξ).ofReal_opNorm_eq_map_one
  rw [vectorPositiveFunctional_apply, hπ, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective (h.trans ?_)
  norm_cast

end NonUnitalStarAlgHom
