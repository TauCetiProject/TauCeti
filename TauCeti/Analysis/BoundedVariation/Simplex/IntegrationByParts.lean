/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Simplex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Divergence moments on a simplex

Green's formula (`Affine.Simplex.setIntegral_trace_fderiv_mul_eq_sum_sub`) determines the
moment of the divergence against a test function from the normal moments on the facets and
the cell moment against the derivative of the test function. The resulting equality of
divergence moments also holds on lower-dimensional simplices, which have zero volume.
-/

public section

open MeasureTheory Module
open scoped RealInnerProductSpace

namespace Affine.Simplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [NeZero n] (K : Simplex ℝ E n)

/-- The moment `∫_K div u φ` of the divergence of a `C¹` field `u` on a simplex `K` is determined by
the moments of the normal components of `u` against `φ` on the facets and by `∫_K Dφ(u)`. -/
theorem setIntegral_trace_fderiv_mul_congr {φ : E → ℝ} {u v : E → E}
    (hφ : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 φ x)
    (hu : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 v x)
    (hfacet : ∀ i, ∫ x in (K.faceOpposite i).closedInterior,
        ⟪u x, K.facetNormal i⟫ * φ x ∂μHE[n - 1] =
      ∫ x in (K.faceOpposite i).closedInterior, ⟪v x, K.facetNormal i⟫ * φ x ∂μHE[n - 1])
    (hcell : ∫ x in K.closedInterior, fderiv ℝ φ x (u x) =
      ∫ x in K.closedInterior, fderiv ℝ φ x (v x)) :
    ∫ x in K.closedInterior, LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E) * φ x =
      ∫ x in K.closedInterior, LinearMap.trace ℝ E (fderiv ℝ v x : E →ₗ[ℝ] E) * φ x := by
  -- A simplex that does not span the space is a null set.
  by_cases hK : affineSpan ℝ (Set.range K.points) = ⊤
  swap
  · have h0 : volume K.closedInterior = 0 :=
      measure_mono_null K.closedInterior_subset_affineSpan (Measure.addHaar_affineSubspace _ _ hK)
    simp [Measure.restrict_eq_zero.2 h0]
  have hrank : finrank ℝ E = n := by
    simpa using (K.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.1 hK).symm
  rw [K.setIntegral_trace_fderiv_mul_eq_sum_sub hrank hu hφ,
    K.setIntegral_trace_fderiv_mul_eq_sum_sub hrank hv hφ, hcell,
    Finset.sum_congr rfl fun i _ ↦ hfacet i]

end Affine.Simplex
