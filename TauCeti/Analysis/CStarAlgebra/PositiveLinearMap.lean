/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Positive linear maps on unital C⋆-algebras

A positive linear map `ψ` on a unital C⋆-algebra is controlled by its value at `1`: every positive
`a` satisfies `0 ≤ ψ a ≤ ‖a‖ • ψ 1`, and the positive elements span the algebra. If `ψ` is unital,
it maps strictly positive elements to strictly positive elements.

## Main declarations

* `PositiveLinearMap.map_le_norm_smul_map_one`: `ψ a ≤ ‖a‖ • ψ 1` for positive `a`.
* `PositiveLinearMap.eq_zero_of_map_one_eq_zero`: a positive linear map on a unital C⋆-algebra
  that vanishes at `1` is zero.
* `PositiveLinearMap.isStrictlyPositive_map`: a positive unital map preserves strict positivity.
-/

public section

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [AddCommMonoid B]
  [PartialOrder B] [Module ℂ B]

/-- A positive map `ψ` on a unital C⋆-algebra satisfies `ψ a ≤ ‖a‖ • ψ 1` for every positive
`a`. -/
theorem PositiveLinearMap.map_le_norm_smul_map_one (ψ : A →ₚ[ℂ] B) {a : A} (ha : 0 ≤ a) :
    ψ a ≤ (‖a‖ : ℂ) • ψ 1 :=
  calc ψ a ≤ ψ (algebraMap ℝ A ‖a‖) := ψ.monotone ha.isSelfAdjoint.le_algebraMap_norm_self
    _ = (‖a‖ : ℂ) • ψ 1 := by
      rw [IsScalarTower.algebraMap_apply ℝ ℂ A, Algebra.algebraMap_eq_smul_one, map_smul,
        Complex.coe_algebraMap]

/-- A positive map on a unital C⋆-algebra that vanishes at `1` is zero. -/
theorem PositiveLinearMap.eq_zero_of_map_one_eq_zero (ψ : A →ₚ[ℂ] B) (h1 : ψ 1 = 0) :
    ψ = 0 := by
  refine PositiveLinearMap.toLinearMap_injective <|
    LinearMap.ext_on (CStarAlgebra.span_nonneg (A := A)) fun a (ha : 0 ≤ a) => ?_
  refine le_antisymm ?_ (ψ.map_nonneg ha)
  simpa [h1] using ψ.map_le_norm_smul_map_one ha

/-- A positive unital map between unital C⋆-algebras preserves strict positivity. -/
theorem PositiveLinearMap.isStrictlyPositive_map {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] (ψ : A →ₚ[ℂ] C) (h1 : ψ 1 = 1) {a : A} (ha : IsStrictlyPositive a) :
    IsStrictlyPositive (ψ a) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim a 1, h1]
    exact isStrictlyPositive_one
  -- `c • 1 ≤ a` for some `c > 0`, hence `c • 1 = ψ (c • 1) ≤ ψ a`
  obtain ⟨c, hc, hca⟩ := (CFC.exists_pos_algebraMap_le_iff a).2 fun _ hx ↦ ha.spectrum_pos hx
  refine (isStrictlyPositive_algebraMap (A := C) hc).of_le ?_
  calc algebraMap ℝ C c = ψ (algebraMap ℝ A c) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ψ.map_smul_of_tower,
          h1]
    _ ≤ ψ a := ψ.monotone hca
