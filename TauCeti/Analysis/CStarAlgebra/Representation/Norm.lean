/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

/-!
# Operator norms of C⋆-representations

Using the contractive `CStarAlgebra.approximateUnit`, `NonUnitalStarAlgHom.opNorm_eq_one_of_ne_zero`
shows that a nonzero nonunital star algebra homomorphism has norm one.
`NonUnitalStarAlgHom.opNorm_eq_zero_of_eq_zero` gives the zero case.
Taking the codomain to be the `ContinuousLinearMap` endomorphisms of a complex Hilbert space
gives the norm dichotomy for Hilbert space representations.
-/

public section

open scoped Topology

namespace NonUnitalStarAlgHom

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- A nonzero nonunital star algebra homomorphism `φ` has operator norm one. -/
theorem opNorm_eq_one_of_ne_zero (φ : A →⋆ₙₐ[ℂ] B) (hφ : φ ≠ 0) :
    ‖φ.toContinuousLinearMap‖ = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : A, φ a ≠ 0 := by
    by_contra! h
    exact hφ (NonUnitalStarAlgHom.ext (fun a ↦ (h a).trans (zero_apply a).symm))
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have hl := CStarAlgebra.increasingApproximateUnit A
  have hlim : Filter.Tendsto (fun e : A ↦ φ (e * a)) (CStarAlgebra.approximateUnit A)
      (𝓝 (φ a)) := by
    simpa only [Function.comp_def, coe_toContinuousLinearMap] using
      φ.toContinuousLinearMap.continuous.continuousAt.tendsto.comp (hl.tendsto_mul_right a)
  have hbound : ‖φ a‖ ≤ ‖φ.toContinuousLinearMap‖ * ‖φ a‖ := by
    refine le_of_tendsto hlim.norm (hl.eventually_nnNorm.mono fun e he ↦ ?_)
    have heNorm : ‖e‖ ≤ 1 := by exact_mod_cast he
    have hφe : ‖φ e‖ ≤ ‖φ.toContinuousLinearMap‖ := by
      simpa only [coe_toContinuousLinearMap] using φ.toContinuousLinearMap.unit_le_opNorm e heNorm
    rw [map_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hφe (norm_nonneg _))
  have hlower : 1 ≤ ‖φ.toContinuousLinearMap‖ :=
    le_of_mul_le_mul_right (by simpa only [one_mul] using hbound) (norm_pos_iff.mpr ha)
  exact le_antisymm (φ.norm_toContinuousLinearMap_le) hlower

/-- The zero nonunital star algebra homomorphism has operator norm zero. -/
@[simp] theorem opNorm_zero : ‖(0 : A →⋆ₙₐ[ℂ] B).toContinuousLinearMap‖ = 0 := by
  apply norm_eq_zero.mpr
  ext a
  simp only [coe_toContinuousLinearMap, _root_.zero_apply, zero_apply]

end NonUnitalStarAlgHom
