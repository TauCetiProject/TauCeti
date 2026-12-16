/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import TauCeti.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

/-!
# Operator norms of C⋆-representations

Using the contractive `CStarAlgebra.approximateUnit`,
`NonUnitalStarAlgHom.norm_toContinuousLinearMap_of_ne_zero` shows that a nonzero nonunital star
algebra homomorphism has norm one. The zero case follows by simp using
`NonUnitalStarAlgHom.toContinuousLinearMap_zero` and `norm_zero`.
Taking the codomain to be the `ContinuousLinearMap` endomorphisms of a complex Hilbert space
gives the norm dichotomy for Hilbert space representations.
-/

public section

open scoped Topology

namespace NonUnitalStarAlgHom

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- A nonzero nonunital star algebra homomorphism `φ` between complex C⋆-algebras has
operator norm one. -/
theorem norm_toContinuousLinearMap_of_ne_zero {φ : A →⋆ₙₐ[ℂ] B} (hφ : φ ≠ 0) :
    ‖φ.toContinuousLinearMap‖ = 1 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.mp hφ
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

/-- Contractivity of a representation bounds its action on the image of a bounded operator. -/
theorem norm_apply_apply_le_of_opNorm_le {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {T : E →L[ℂ] H} {C : ℝ} (hT : ‖T‖ ≤ C) (a : A) (v : E) :
    ‖π a (T v)‖ ≤ C * ‖a‖ * ‖v‖ := by
  rw [mul_comm C, mul_assoc]
  exact (π a).le_of_opNorm_le_of_le (norm_apply_le π a) (T.le_of_opNorm_le hT v)

end NonUnitalStarAlgHom
