/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.SurfaceArea
public import TauCeti.Geometry.Euclidean.Altitude
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Affine.Simplex
import TauCeti.Geometry.Euclidean.Volume.Simplex

/-!
# The divergence theorem on a simplex

Let `K` be an `n`-simplex spanning a real inner product space `E` of dimension `n ≥ 2`, with
closed facets `Fᵢ` (the closed faces opposite the vertices `vᵢ`) and outward unit facet normals
`nᵢ` (`Affine.Simplex.facetNormal`). For every vector field `u` that is `C¹` near the closed
simplex,

`∫_K div u = ∑ᵢ ∫_{Fᵢ} ⟪u, nᵢ⟫ dHⁿ⁻¹`,

with the integral on the left over the closed simplex, where `div u = tr (Du)` and
`Hⁿ⁻¹ = μHE[n - 1]` is the normalized `(n - 1)`-dimensional Euclidean Hausdorff measure
(`Affine.Simplex.setIntegral_trace_fderiv_eq_sum_setIntegral_inner`). This is the integration by
parts on a cell behind the degrees of freedom of Raviart–Thomas elements and the conformity of
finite element spaces in `H(div)`. For the field `r u` with a `C¹` function `r` it becomes Green's
formula `∫_K ⟪u, ∇r⟫ = -∫_K (div u) r + ∑ᵢ ∫_{Fᵢ} ⟪u, nᵢ⟫ r dHⁿ⁻¹`
(`Affine.Simplex.setIntegral_inner_gradient_eq`).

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
  2021, §14.2 (the degrees of freedom of Raviart–Thomas elements, which rest on this formula).
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, Theorem 15.9 (De Giorgi's structure theorem, through which the formula is proved).
-/

public section

open MeasureTheory Metric Module Set Filter Function TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology Gradient RealInnerProductSpace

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
private theorem ae_outerNormal_interior_closedInterior_eq (hrank : finrank ℝ E = n) (hn : 2 ≤ n)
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
  refine outerNormal_eq_of_eventually_mem_iff_inner_sub_lt (hrank ▸ hn) (K.norm_facetNormal i)
    (hxred.1 ⟨hxF, mem_univ x⟩) (K.eventually_mem_interior_closedInterior_iff hK hx fun j hj => ?_)
  rw [← K.convexHull_eq_closedInterior, ← K.coe_affineBasis hK, b.convexHull_eq_nonneg_coord]
    at hxC
  exact (hxC j).lt_of_ne fun h => hxc j hj ⟨hxi, h.symm⟩

/-- **The divergence theorem on a simplex.** Let `K` be an `n`-simplex in a real inner product
space of dimension `n ≥ 2`. For every vector field `u` that is `C¹` at every point of the closed
simplex, the integral of `div u = tr (Du)` over the closed simplex is the sum over the vertices
`vᵢ` of the flux of `u` through the closed facet opposite `vᵢ`, against its outward unit normal
`nᵢ` and the `(n - 1)`-dimensional Hausdorff measure:

`∫_K div u = ∑ᵢ ∫_{Fᵢ} ⟪u, nᵢ⟫ dHⁿ⁻¹`. -/
theorem setIntegral_trace_fderiv_eq_sum_setIntegral_inner (hrank : finrank ℝ E = n) (hn : 2 ≤ n)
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
      (hrank ▸ hn) hne ⊤ hφ hφc (subset_univ _)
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
    K.convex_closedInterior.interior.integrableOn_frontier_inter_inner_outerNormal (hrank ▸ hn) hne
      ⊤ hφ.continuous hφc
  simp only [hrank, Opens.coe_top, inter_univ, K.frontier_interior_closedInterior hK] at hint
  rw [hL, hGG, K.frontier_interior_closedInterior hK,
    integral_iUnion_ae (fun i => (K.faceOpposite i).isCompact_closedInterior.isClosed.measurableSet
      |>.nullMeasurableSet) hdisj hint, tsum_fintype]
  -- On each facet the outer normal is the facet normal and `φ = u`.
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_ae
    (K.faceOpposite i).isCompact_closedInterior.isClosed.measurableSet ?_
  filter_upwards [K.ae_outerNormal_interior_closedInterior_eq hrank hn i] with x hx hxF
  rw [hx hxF, (hφu x (K.closedInterior_faceOpposite_subset_closedInterior i hxF)).eq_of_nhds]

/-- **Green's formula on a simplex.** For a vector field `u` and a function `r` that are `C¹` at
every point of a closed `n`-simplex `K` in a real inner product space of dimension `n ≥ 2`, with
outward unit normals `nᵢ` of the closed facets `Fᵢ`,

`∫_K ⟪u, ∇r⟫ = -∫_K (div u) r + ∑ᵢ ∫_{Fᵢ} ⟪u, nᵢ⟫ r dHⁿ⁻¹`. -/
theorem setIntegral_inner_gradient_eq (hrank : finrank ℝ E = n) (hn : 2 ≤ n)
    {u : E → E} {r : E → ℝ} (hu : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x)
    (hr : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 r x) :
    ∫ x in K.closedInterior, ⟪u x, ∇ r x⟫ =
      -(∫ x in K.closedInterior, LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E) * r x) +
        ∑ i, ∫ x in (K.faceOpposite i).closedInterior,
          ⟪u x, K.facetNormal i⟫ * r x ∂μHE[n - 1] := by
  have hK := K.isClosed_closedInterior.measurableSet
  have h := K.setIntegral_trace_fderiv_eq_sum_setIntegral_inner hrank hn
    (u := fun y ↦ r y • u y) fun x hx ↦ (hr x hx).smul (hu x hx)
  have huc : ContinuousOn u K.closedInterior := fun x hx ↦
    (hu x hx).continuousAt.continuousWithinAt
  have hrc : ContinuousOn r K.closedInterior := fun x hx ↦
    (hr x hx).continuousAt.continuousWithinAt
  have hu' : ContinuousOn (fderiv ℝ u) K.closedInterior := fun x hx ↦
    ((hu x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hr' : ContinuousOn (fderiv ℝ r) K.closedInterior := fun x hx ↦
    ((hr x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have htr : Continuous fun L : E →L[ℝ] E ↦ LinearMap.trace ℝ E (L : E →ₗ[ℝ] E) :=
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
  have hdiv : IntegrableOn (fun x ↦ r x * LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E))
      K.closedInterior :=
    (hrc.mul (htr.comp_continuousOn hu')).integrableOn_compact K.isCompact_closedInterior
  have hgrad : IntegrableOn (fun x ↦ fderiv ℝ r x (u x)) K.closedInterior :=
    (hr'.clm_apply huc).integrableOn_compact K.isCompact_closedInterior
  rw [setIntegral_congr_fun hK fun x hx ↦ trace_fderiv_smul
    ((hr x hx).differentiableAt one_ne_zero) ((hu x hx).differentiableAt one_ne_zero),
    integral_add hdiv hgrad] at h
  simp only [real_inner_smul_left] at h
  simp only [inner_gradient_right, conj_trivial, mul_comm _ (r _)]
  linarith

end DivergenceTheorem

end Affine.Simplex
