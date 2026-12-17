/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
public import TauCeti.Geometry.Euclidean.Altitude
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.Sobolev.LipschitzDomain.Simplex
import TauCeti.MeasureTheory.Measure.Simplex

/-!
# The outer normal of a simplex

For a full-dimensional simplex of dimension at least two,
`Affine.Simplex.ae_outerNormal_interior_closedInterior_eq_facetNormal` identifies the
measure-theoretic outer normal with the outward unit normal almost everywhere on each facet.
Distinct facets meet in a null set. Away from these intersections the open simplex is locally
a half-space, so the identification follows at reduced-boundary points.
-/

public section

open MeasureTheory Module Set Filter TopologicalSpace TauCeti

namespace Affine.Simplex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [MeasurableSpace F] [BorelSpace F]

/-- **The outer normal of a simplex is the facet normal.** Let `K` be a simplex of dimension
`n + 2 ≥ 2` spanning a space of the same dimension and let `μ` be an additive Haar measure. At
`Hⁿ⁺¹`-almost every point `x` of the closed facet opposite `vᵢ` lying in the open set `U`, the
outer normal of the open simplex in `U` is the facet normal `νᵢ`. -/
theorem ae_outerNormal_interior_closedInterior_eq_facetNormal [FiniteDimensional ℝ F]
    {μ : Measure F} [μ.IsAddHaarMeasure] {n : ℕ} (K : Simplex ℝ F (n + 2))
    (hF : finrank ℝ F = n + 2) (U : Opens F) (i : Fin (n + 3)) :
    ∀ᵐ x ∂(μHE[n + 1] : Measure F).restrict (K.faceOpposite i).closedInterior,
      x ∈ U → outerNormal μ U (interior K.closedInterior) x = K.facetNormal i := by
  have hs := K.affineSpan_eq_top hF
  have hn : 2 ≤ finrank ℝ F := by omega
  rw [ae_restrict_iff' (K.faceOpposite i).isCompact_closedInterior.isClosed.measurableSet]
  -- Almost every frontier point in `U` is a reduced-boundary point.
  have h1 : ∀ᵐ x ∂μHE[n + 1], x ∈ (K.faceOpposite i).closedInterior → x ∈ U →
      x ∈ reducedBoundary μ U (interior K.closedInterior) := by
    have h := (ae_eq_set.1 ((K.isLipschitzDomain_interior_closedInterior
      hF).frontier_inter_ae_eq_reducedBoundary (μ := μ) hn U)).1
    simp only [hF, show n + 2 - 1 = n + 1 from rfl] at h
    refine ae_iff.2 (measure_mono_null (fun x hx ↦ ?_) h)
    simp only [mem_ofPred_eq, not_imp] at hx
    exact ⟨⟨K.closedInterior_faceOpposite_subset_frontier_interior_closedInterior hs i hx.1,
      hx.2.1⟩, hx.2.2⟩
  -- Almost every point of the facet lies on no other facet.
  have h2 : ∀ᵐ x ∂μHE[n + 1], ∀ j, j ≠ i → x ∈ (K.faceOpposite i).closedInterior →
      x ∉ (K.faceOpposite j).closedInterior := by
    refine ae_all_iff.2 fun j ↦ ?_
    by_cases hj : j = i
    · exact .of_forall fun _ h ↦ absurd hj h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (K.euclideanHausdorffMeasure_inter_closedInterior_faceOpposite_eq_zero (Ne.symm hj))]
        with x hx _ hxi hxj using hx ⟨hxi, hxj⟩
  filter_upwards [h1, h2] with x hx1 hx2 hx hxU
  exact outerNormal_eq_of_eventually_mem_iff_inner_lt hn (hx1 hx hxU) (K.norm_facetNormal i)
    (K.eventually_mem_interior_closedInterior_iff_inner_facetNormal_lt hs hx
      fun j hj ↦ hx2 j hj hx)

end Affine.Simplex
