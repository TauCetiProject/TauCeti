/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.SurfaceArea
public import TauCeti.Geometry.Euclidean.Altitude
import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Affine.Simplex
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Geometry.Euclidean.Volume.Simplex

/-!
# The divergence theorem on a simplex

Let `K` be an `n`-simplex spanning a real inner product space `E` of dimension `n ≥ 1`, with
closed facets `Fᵢ` (the closed faces opposite the vertices `vᵢ`) and outward unit facet normals
`nᵢ` (`Affine.Simplex.facetNormal`). For every vector field `u` that is `C¹` near the closed
simplex,

`∫_K div u = ∑ᵢ ∫_{Fᵢ} ⟪u, nᵢ⟫ dHⁿ⁻¹`,

with the integral on the left over the closed simplex, where `div u = tr (Du)` and
`Hⁿ⁻¹ = μHE[n - 1]` is the normalized `(n - 1)`-dimensional Euclidean Hausdorff measure
(`Affine.Simplex.setIntegral_trace_fderiv_eq_sum_setIntegral_inner`). This is the integration by
parts on a cell behind the degrees of freedom of Raviart–Thomas elements and the conformity of
finite element spaces in `H(div)`. Applied to `φ u` for a scalar `C¹` function `φ` it gives Green's
formula `∫_K (div u) φ = ∑ᵢ ∫_{Fᵢ} ⟪u, nᵢ⟫ φ dHⁿ⁻¹ - ∫_K Dφ u`
(`Affine.Simplex.setIntegral_trace_fderiv_mul_eq_sum_sub`).

In dimension one the facets are the endpoints and `μHE[0]` is counting measure, so the formula is
the fundamental theorem of calculus along the segment.

The proof applies the divergence theorem of a convex set
(`Convex.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal`) to the open cell, after
replacing `u` by a compactly supported field equal to it near the closed simplex. The frontier of
the open cell is the union of the closed facets (`Affine.Simplex.frontier_interior_closedInterior`),
and two distinct facets meet in a set of dimension `n - 2`, which is `Hⁿ⁻¹`-null
(`Affine.Simplex.euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero`). Near a point
of `Fᵢ` whose other barycentric coordinates are positive, the open cell is the half-space
`{z | ⟪z - x, nᵢ⟫ < 0}` (`Affine.Simplex.eventually_mem_interior_closedInterior_iff`), so the
outer normal there is `nᵢ`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, §14.2, Definition 14.10, p. 164 (the degrees of freedom of Raviart–Thomas elements).
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, Theorem 15.9 (De Giorgi's structure theorem, through which the formula is proved).
-/

public section

open MeasureTheory Metric Module Set Filter Function TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Affine.Simplex

section DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [NeZero n] (K : Simplex ℝ E n)

omit [MeasurableSpace E] [BorelSpace E] [NeZero n] in
/-- The open cell of a full-dimensional simplex has nonempty interior. -/
private theorem interior_interior_closedInterior_nonempty (hrank : finrank ℝ E = n) :
    (interior (interior K.closedInterior)).Nonempty := by
  rw [interior_interior]
  exact K.interior_closedInterior_nonempty hrank

/-- On the closed facet opposite `vᵢ`, `Hⁿ⁻¹`-almost every point lies in the reduced boundary of
the open cell, with outer normal the facet normal `nᵢ`. -/
private theorem ae_outerNormal_interior_closedInterior_eq (hrank : finrank ℝ E = n)
    (i : Fin (n + 1)) :
    ∀ᵐ x ∂μHE[n - 1], x ∈ (K.faceOpposite i).closedInterior →
      outerNormal volume ⊤ (interior K.closedInterior) x = K.facetNormal i := by
  have hK := K.affineSpan_eq_top hrank
  set b := K.affineBasis hK
  have hne := K.interior_interior_closedInterior_nonempty hrank
  have hred := (K.convex_closedInterior.interior.frontier_inter_ae_eq_reducedBoundary
    hne ⊤).mem_iff
  rw [hrank] at hred
  -- Off the codimension-two faces, the other barycentric coordinates are nonzero.
  have hcoord : ∀ᵐ x ∂μHE[n - 1], ∀ j, j ≠ i → ¬(b.coord i x = 0 ∧ b.coord j x = 0) := by
    refine ae_all_iff.2 fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · exact Eventually.of_forall fun _ h => absurd rfl h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (K.euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero hK hj.symm)]
        with x hx _ using hx
  filter_upwards [hred, hcoord] with x hxred hxc hx
  have hxC := K.closedInterior_faceOpposite_subset_closedInterior i hx
  have hxi : b.coord i x = 0 := K.coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite hK hx
  have hxF : x ∈ frontier (interior K.closedInterior) := by
    rw [K.frontier_interior_closedInterior hK]
    exact mem_iUnion.2 ⟨i, hx⟩
  refine outerNormal_eq_of_eventually_mem_iff_inner_sub_lt (K.norm_facetNormal i)
    (hxred.1 ⟨hxF, mem_univ x⟩) (K.eventually_mem_interior_closedInterior_iff hK hx fun j hj => ?_)
  rw [← K.convexHull_eq_closedInterior, ← K.coe_affineBasis hK, b.convexHull_eq_nonneg_coord]
    at hxC
  exact (hxC j).lt_of_ne fun h => hxc j hj ⟨hxi, h.symm⟩

/-- **The divergence theorem on a simplex.** Let `K` be an `n`-simplex in a real inner product
space of dimension `n`. For every vector field `u` that is `C¹` at every point of the closed
simplex, the integral of `div u = tr (Du)` over the closed simplex is the sum over the vertices
`vᵢ` of the flux of `u` through the closed facet opposite `vᵢ`, against its outward unit normal
`nᵢ` and the `(n - 1)`-dimensional Hausdorff measure:

`∫_K div u = ∑ᵢ ∫_{Fᵢ} ⟪u, nᵢ⟫ dHⁿ⁻¹`.

For `n = 1` the facets are the two endpoints, `H⁰` is counting measure, and this is the
fundamental theorem of calculus. -/
theorem setIntegral_trace_fderiv_eq_sum_setIntegral_inner (hrank : finrank ℝ E = n)
    {u : E → E} (hu : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x) :
    ∫ x in K.closedInterior, LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E) =
      ∑ i, ∫ x in (K.faceOpposite i).closedInterior, ⟪u x, K.facetNormal i⟫ ∂μHE[n - 1] := by
  have hK := K.affineSpan_eq_top hrank
  have hne := K.interior_interior_closedInterior_nonempty hrank
  -- Replace `u` by a compactly supported `C¹` field `φ` equal to it near the closed simplex, and
  -- apply the divergence theorem of the convex open cell.
  obtain ⟨φ, hφ, hφc, hφu⟩ := K.isCompact_closedInterior.exists_contDiff_eventuallyEq 1 hu
  have hGG :=
    K.convex_closedInterior.interior.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal
      hne ⊤ hφ hφc (subset_univ _)
  simp only [hrank, Opens.coe_top, inter_univ] at hGG
  have hL : ∫ x in K.closedInterior, LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E) =
      ∫ x in interior K.closedInterior, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) := by
    rw [setIntegral_congr_set (interior_ae_eq_of_null_frontier
      (K.convex_closedInterior.addHaar_frontier volume))]
    refine setIntegral_congr_fun K.isCompact_closedInterior.isClosed.measurableSet fun x hx => ?_
    rw [(hφu x hx).fderiv_eq]
  -- The frontier is the union of the facets, which overlap in `Hⁿ⁻¹`-null sets.
  have hdisj : Pairwise (AEDisjoint μHE[n - 1] on fun i => (K.faceOpposite i).closedInterior) :=
    fun i j hij => by
      refine measure_mono_null ?_
        (K.euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero hK hij)
      exact fun x hx => ⟨K.coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite hK hx.1,
        K.coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite hK hx.2⟩
  have hint :=
    K.convex_closedInterior.interior.integrableOn_frontier_inter_inner_outerNormal hne
      ⊤ hφ.continuous hφc
  simp only [hrank, Opens.coe_top, inter_univ, K.frontier_interior_closedInterior hK] at hint
  rw [hL, hGG, K.frontier_interior_closedInterior hK,
    integral_iUnion_ae (fun i => (K.faceOpposite i).isCompact_closedInterior.isClosed.measurableSet
      |>.nullMeasurableSet) hdisj hint, tsum_fintype]
  -- On each facet the outer normal is the facet normal and `φ = u`.
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_ae
    (K.faceOpposite i).isCompact_closedInterior.isClosed.measurableSet ?_
  filter_upwards [K.ae_outerNormal_interior_closedInterior_eq hrank i] with x hx hxF
  rw [hx hxF, (hφu x (K.closedInterior_faceOpposite_subset_closedInterior i hxF)).eq_of_nhds]

/-- **Green's formula on a simplex.** Let `K` be an `n`-simplex in a real inner product space of
dimension `n`, with outward unit facet normals `nᵢ = K.facetNormal i`. For a vector field `u`
and a scalar function `φ`, both `C¹` at every point of the closed simplex,

`∫_K (div u) φ = ∑ᵢ ∫_{Fᵢ} ⟪u, nᵢ⟫ φ dHⁿ⁻¹ - ∫_K Dφ u`. -/
theorem setIntegral_trace_fderiv_mul_eq_sum_sub (hrank : finrank ℝ E = n)
    {u : E → E} {φ : E → ℝ}
    (hu : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x)
    (hφ : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 φ x) :
    ∫ x in K.closedInterior, LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E) * φ x =
      ∑ i, (∫ x in (K.faceOpposite i).closedInterior, ⟪u x, K.facetNormal i⟫ * φ x ∂μHE[n - 1]) -
        ∫ x in K.closedInterior, fderiv ℝ φ x (u x) := by
  have hK := K.isCompact_closedInterior
  -- Both terms of the Leibniz rule are continuous on the closed simplex, hence integrable.
  have h₁ : IntegrableOn (fun x ↦ φ x * LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E))
      K.closedInterior := by
    exact ContinuousOn.integrableOn_compact hK
      (ContinuousOn.mul (fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt)
        (continuousOn_trace_fderiv hu))
  have h₂ : IntegrableOn (fun x ↦ fderiv ℝ φ x (u x)) K.closedInterior := by
    refine ContinuousOn.integrableOn_compact hK fun x hx ↦ ContinuousAt.continuousWithinAt ?_
    exact ((hφ x hx).fderiv_right (m := 0) le_rfl).continuousAt.clm_apply (hu x hx).continuousAt
  have hdiv := K.setIntegral_trace_fderiv_eq_sum_setIntegral_inner hrank
    (u := fun y ↦ φ y • u y) fun x hx ↦ (hφ x hx).smul (hu x hx)
  rw [setIntegral_congr_fun hK.measurableSet (g := fun x ↦
      φ x * LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E) + fderiv ℝ φ x (u x))
      fun x hx ↦ trace_fderiv_smul ((hφ x hx).differentiableAt one_ne_zero)
        ((hu x hx).differentiableAt one_ne_zero),
    integral_add h₁ h₂] at hdiv
  simp only [real_inner_smul_left, mul_comm (φ _)] at hdiv
  rw [← hdiv, add_sub_cancel_right]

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

end DivergenceTheorem

end Affine.Simplex
