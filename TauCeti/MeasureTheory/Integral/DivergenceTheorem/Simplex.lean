/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
public import TauCeti.Geometry.Euclidean.Altitude
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.InnerProductSpace.HausdorffDimension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Simplex
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.LinearAlgebra.Trace.Basic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The divergence theorem on a simplex

Let `K` be a simplex of dimension `d ≥ 1` in a real inner product space `F` of dimension `d`. For a
`C¹` vector field `u` on `F`, the integral of `div u = tr (Du)` over the closed simplex is the sum
over the facets of the flux of `u` through the facet against `(d - 1)`-dimensional Hausdorff
measure, with the outward unit normal `Affine.Simplex.facetNormal`.

## Main results

* `Affine.Simplex.eventually_mem_interior_closedInterior_iff_inner_facetNormal_lt`: for a
  simplex spanning the space, near a point of a closed facet lying on no other closed facet, the
  open simplex is the open half-space bounded by the facet's hyperplane on the side opposite the
  facet normal.
* `Affine.Simplex.euclideanHausdorffMeasure_inter_closedInterior_faceOpposite_eq_zero`: in a
  simplex of dimension at least two spanning the space, two distinct closed facets meet
  in a null set for the Hausdorff measure of the facet dimension.
* `Affine.Simplex.ae_outerNormal_interior_closedInterior_eq_facetNormal`: for a simplex of
  dimension at least two spanning the space, at almost every point of a closed facet, the
  measure-theoretic outer normal of the open simplex is the facet normal.
* `Affine.Simplex.setIntegral_closedInterior_eq_dist_smul_intervalIntegral`: integration over a
  segment in a one-dimensional space along its affine parametrization.
* `Affine.Simplex.setIntegral_closedInterior_faceOpposite_euclideanHausdorffMeasure_zero`: the
  integral over a facet of a segment against `μHE[0]` is the value at the endpoint.
* `Affine.Simplex.integral_div_eq_sum_facet`: the divergence theorem on a simplex.

In dimension at least two, the proof multiplies `u` by a smooth cutoff equal to one near the
simplex and applies the divergence theorem on a Lipschitz domain,
`Set.IsLipschitzDomain.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal`, to the open
simplex. Its frontier is the union of the closed facets, which overlap in null sets; almost every
point of a facet lies on no other facet and in the reduced boundary, where the outer normal is the
facet normal by `TauCeti.outerNormal_eq_of_eventually_mem_iff_inner_lt`. In dimension one the
facets are the endpoints, `μHE[0]` is counting measure, and the statement is the fundamental
theorem of calculus along the segment.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Texts in
  Applied Mathematics 72, Springer, 2021, Definition 14.10, p. 164 (the Raviart–Thomas degrees
  of freedom, which are facet fluxes).
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §5.8.
-/

public section

open MeasureTheory Module Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Affine.Simplex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- For a simplex spanning the space, near a point `x` of the closed facet opposite `vᵢ` that lies
on no other closed facet, the open simplex is the open half-space `{z | ⟪z - x, νᵢ⟫ < 0}`, where
`νᵢ` is the facet normal. -/
theorem eventually_mem_interior_closedInterior_iff_inner_facetNormal_lt {n : ℕ}
    (K : Simplex ℝ F (n + 1)) (hs : affineSpan ℝ (range K.points) = ⊤) {i : Fin (n + 2)}
    {x : F} (hx : x ∈ (K.faceOpposite i).closedInterior)
    (hxj : ∀ j ≠ i, x ∉ (K.faceOpposite j).closedInterior) :
    ∀ᶠ z in 𝓝 x, z ∈ interior K.closedInterior ↔ ⟪z - x, K.facetNormal i⟫ < 0 := by
  set b := K.affineBasis hs
  have : FiniteDimensional ℝ F := b.finiteDimensional
  have hΩ : interior K.closedInterior = {z | ∀ k, 0 < b.coord k z} := by
    rw [← convexHull_eq_closedInterior, ← K.coe_affineBasis hs]
    exact b.interior_convexHull
  obtain ⟨hnonneg, hxi⟩ := (K.mem_closedInterior_faceOpposite_iff hs i).1 hx
  -- The coordinates at the other vertices are positive at `x`, hence near `x`.
  have hpos : ∀ j ≠ i, 0 < b.coord j x := fun j hj ↦ (hnonneg j).lt_of_ne' fun h0 ↦
    hxj j hj ((K.mem_closedInterior_faceOpposite_iff hs j).2 ⟨hnonneg, h0⟩)
  have hev : ∀ᶠ z in 𝓝 x, ∀ j ≠ i, 0 < b.coord j z := eventually_all.2 fun j ↦ by
    by_cases hj : j = i
    · exact .of_forall fun _ h ↦ absurd hj h
    · exact ((b.coord j).continuous_of_finiteDimensional.continuousAt.eventually
        (lt_mem_nhds (hpos j hj))).mono fun _ h _ ↦ h
  filter_upwards [hev] with z hz
  rw [hΩ, mem_ofPred_eq, ← vsub_eq_sub, K.inner_vsub_facetNormal hs, hxi, zero_sub, mul_neg,
    neg_lt_zero, mul_pos_iff_of_pos_left (K.height_pos i)]
  refine ⟨fun h ↦ h i, fun h k ↦ ?_⟩
  rcases eq_or_ne k i with rfl | hk
  · exact h
  · exact hz k hk

variable [MeasurableSpace F] [BorelSpace F]

/-- In a simplex of dimension at least two spanning a space of the same dimension, two distinct
closed facets meet in a set that is null for the Hausdorff measure of the facet dimension. -/
theorem euclideanHausdorffMeasure_inter_closedInterior_faceOpposite_eq_zero {n : ℕ}
    (K : Simplex ℝ F (n + 2)) (hF : finrank ℝ F = n + 2) {i j : Fin (n + 3)} (hij : i ≠ j) :
    μHE[n + 1] ((K.faceOpposite i).closedInterior ∩ (K.faceOpposite j).closedInterior) = 0 := by
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  have hs := K.affineSpan_eq_top hF
  set S := (K.faceOpposite i).closedInterior ∩ (K.faceOpposite j).closedInterior
  rcases S.eq_empty_or_nonempty with hS | ⟨y, hyi, hyj⟩
  · rw [hS, measure_empty]
  -- The intersection lies in the codimension-two affine subspace through `y` orthogonal to the
  -- two facet normals.
  have hsub : S ⊆ {z | ∀ k, ⟪z - y, ![K.facetNormal i, K.facetNormal j] k⟫ = 0} := by
    intro z ⟨hzi, hzj⟩ k
    have hcoord {l : Fin (n + 3)} (hzl : z ∈ (K.faceOpposite l).closedInterior)
        (hyl : y ∈ (K.faceOpposite l).closedInterior) : ⟪z - y, K.facetNormal l⟫ = 0 := by
      rw [← vsub_eq_sub, K.inner_vsub_facetNormal hs,
        ((K.mem_closedInterior_faceOpposite_iff hs l).1 hzl).2,
        ((K.mem_closedInterior_faceOpposite_iff hs l).1 hyl).2, sub_zero, mul_zero]
    fin_cases k
    · exact hcoord hzi hyi
    · exact hcoord hzj hyj
  have hdim : dimH S < ((n + 1 : ℕ) : ℝ≥0) := by
    refine (dimH_mono hsub).trans_lt ?_
    rw [dimH_setOf_forall_inner_sub_eq_zero_of_linearIndependent
      (K.linearIndependent_facetNormal_pair hij), hF, Nat.card_eq_fintype_card,
      Fintype.card_fin, ENNReal.coe_natCast, Nat.cast_lt]
    omega
  apply Measure.euclideanHausdorffMeasure_eq_zero_iff.mpr
  simpa only [NNReal.coe_natCast] using hausdorffMeasure_of_dimH_lt hdim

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
        (K.euclideanHausdorffMeasure_inter_closedInterior_faceOpposite_eq_zero hF (Ne.symm hj))]
        with x hx _ hxi hxj using hx ⟨hxi, hxj⟩
  filter_upwards [h1, h2] with x hx1 hx2 hx hxU
  exact outerNormal_eq_of_eventually_mem_iff_inner_lt hn (hx1 hx hxU) (K.norm_facetNormal i)
    (K.eventually_mem_interior_closedInterior_iff_inner_facetNormal_lt hs hx
      fun j hj ↦ hx2 j hj hx)

/-- The divergence theorem on a simplex of dimension at least two, deduced from the divergence
theorem on a Lipschitz domain. -/
private theorem integral_div_eq_sum_facet_of_two_le [FiniteDimensional ℝ F] {n : ℕ}
    (K : Simplex ℝ F (n + 2)) (hF : finrank ℝ F = n + 2) {u : F → F} (hu : ContDiff ℝ 1 u) :
    ∫ x in K.closedInterior, LinearMap.trace ℝ F (fderiv ℝ u x : F →ₗ[ℝ] F) =
      ∑ i, ∫ x in (K.faceOpposite i).closedInterior, ⟪u x, K.facetNormal i⟫ ∂μHE[n + 1] := by
  have hs := K.affineSpan_eq_top hF
  set facet := fun i ↦ (K.faceOpposite i).closedInterior
  have hmeas (i : Fin (n + 3)) : MeasurableSet (facet i) :=
    (K.faceOpposite i).isCompact_closedInterior.isClosed.measurableSet
  -- Cut `u` off away from the simplex and apply the divergence theorem on a Lipschitz domain.
  obtain ⟨ψ, hψ, -, hψ1, hψc, -⟩ :=
    K.isCompact_closedInterior.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  have hdiv := (K.isLipschitzDomain_interior_closedInterior
    hF).setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal (by omega) ⊤
    ((hψ.of_le (by exact_mod_cast le_top)).smul hu) hψc.smul_right (subset_univ _)
  rw [Opens.coe_top, inter_univ, K.frontier_interior_closedInterior hs, hF] at hdiv
  simp only [show n + 2 - 1 = n + 1 from rfl] at hdiv
  set φ : F → F := ψ • u
  have hφu (x : F) (hx : x ∈ K.closedInterior) : φ =ᶠ[𝓝 x] u :=
    (hψ1 x hx).mono fun y hy ↦ by simp only [φ, Pi.smul_apply', hy, one_smul]
  -- The left-hand sides agree: `φ = u` near the simplex, whose frontier is Lebesgue-null.
  have hL : ∫ x in interior K.closedInterior, LinearMap.trace ℝ F (fderiv ℝ φ x : F →ₗ[ℝ] F) =
      ∫ x in K.closedInterior, LinearMap.trace ℝ F (fderiv ℝ u x : F →ₗ[ℝ] F) := by
    rw [K.convex_closedInterior.restrict_eq_restrict_interior volume]
    exact setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ by
      rw [(hφu x (interior_subset hx)).fderiv_eq]
  rw [← hL, hdiv]
  -- On almost every point of a facet, the integrand is the flux through that facet.
  have hae (i : Fin (n + 3)) : (fun x ↦ ⟪φ x, outerNormal volume ⊤ (interior K.closedInterior) x⟫)
      =ᵐ[(μHE[n + 1] : Measure F).restrict (facet i)] fun x ↦ ⟪u x, K.facetNormal i⟫ := by
    filter_upwards [ae_restrict_mem (hmeas i),
      K.ae_outerNormal_interior_closedInterior_eq_facetNormal (μ := volume) hF ⊤ i]
      with x hx hxν
    rw [(hφu x (K.closedInterior_faceOpposite_subset_closedInterior i hx)).eq_of_nhds,
      hxν (mem_univ x)]
  have hint (i : Fin (n + 3)) :
      IntegrableOn (fun x ↦ ⟪u x, K.facetNormal i⟫) (facet i) μHE[n + 1] := by
    have hcont : Continuous fun x ↦ ⟪u x, K.facetNormal i⟫ := by fun_prop
    obtain ⟨C, hC⟩ := (K.faceOpposite i).isCompact_closedInterior.exists_bound_of_continuousOn
      hcont.continuousOn
    exact Measure.integrableOn_of_bounded (Measure.euclideanHausdorffMeasure_lt_top_iff.2
      ((K.faceOpposite i).hausdorffMeasure_closedInterior_lt_top le_rfl)).ne
      hcont.aestronglyMeasurable ((ae_restrict_iff' (hmeas i)).2 (.of_forall hC))
  rw [integral_iUnion_ae (fun i ↦ (hmeas i).nullMeasurableSet)
      (fun i j hij ↦ K.euclideanHausdorffMeasure_inter_closedInterior_faceOpposite_eq_zero hF hij)
      (integrableOn_finite_iUnion.2 fun i ↦ (hint i).congr (hae i).symm), tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (hae i)

/-- On a one-dimensional simplex `[v₀, v₁]` spanning a one-dimensional space, the integral
against volume is the length `dist v₀ v₁` times the integral over `[0, 1]` along the affine
parametrization `t ↦ AffineMap.lineMap v₀ v₁ t`. -/
theorem setIntegral_closedInterior_eq_dist_smul_intervalIntegral [FiniteDimensional ℝ F]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Simplex ℝ F 1)
    (hF : finrank ℝ F = 1) (g : F → E) :
    ∫ x in K.closedInterior, g x =
      dist (K.points 0) (K.points 1) •
        ∫ t in (0 : ℝ)..1, g (AffineMap.lineMap (K.points 0) (K.points 1) t) := by
  set v := K.points 1 - K.points 0
  have hvd : ‖v‖ = dist (K.points 0) (K.points 1) := (dist_eq_norm' _ _).symm
  have hv : v ≠ 0 := norm_pos_iff.1 (hvd ▸ K.dist_points_pos zero_ne_one)
  set f : ℝ → F := ⇑(AffineMap.lineMap (k := ℝ) (K.points 0) (K.points 1))
  have hf_def : f = (· + K.points 0) ∘ (· • v) := by
    ext t
    simp only [f, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Function.comp_apply, v]
  have hf : Topology.IsClosedEmbedding f := hf_def ▸
    (Homeomorph.addRight (K.points 0)).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv)
  -- The segment is the image of `[0, 1]` under `f`, which carries `‖v‖` times Lebesgue measure to
  -- the volume of `F`.
  have hS : K.closedInterior = f '' Icc 0 1 := by
    have hr : range K.points = {K.points 0, K.points 1} := by
      ext
      simp [Fin.exists_fin_two, eq_comm]
    rw [← convexHull_eq_closedInterior, hr, convexHull_pair, segment_eq_image_lineMap]
  have hvol : (volume : Measure F) = ‖v‖ₑ • volume.map f := by
    rw [← (measurePreserving_add_right volume (K.points 0)).map_eq,
      volume_eq_of_finrank_eq_one hF hv, Measure.map_smul, Measure.map_map (measurable_add_const _)
      (by fun_prop : Measurable fun t : ℝ ↦ t • v), ← hf_def]
    exact (measurable_add_const _).aemeasurable
  rw [hS, hvol, Measure.restrict_smul, integral_smul_measure,
    hf.measurableEmbedding.setIntegral_map, hf.injective.preimage_image,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, toReal_eNorm, hvd]

/-- The facet of a segment opposite `vᵢ` is the other endpoint, and the integral over it against the
zero-dimensional Hausdorff measure, which is counting measure, is the value there. -/
theorem setIntegral_closedInterior_faceOpposite_euclideanHausdorffMeasure_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : Simplex ℝ F 1) (i : Fin 2) (g : F → E) :
    ∫ x in (K.faceOpposite i).closedInterior, g x ∂μHE[0] = g (K.points i.rev) := by
  rw [closedInterior_eq_singleton, faceOpposite_point_eq_point_rev,
    Measure.euclideanHausdorffMeasure_zero, hausdorffMeasure_zero_eq_count, integral_singleton,
    measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]

/-- The divergence theorem on a segment, from the fundamental theorem of calculus. -/
private theorem integral_div_eq_sum_facet_of_eq_one [FiniteDimensional ℝ F] (K : Simplex ℝ F 1)
    (hF : finrank ℝ F = 1) {u : F → F} (hu : ContDiff ℝ 1 u) :
    ∫ x in K.closedInterior, LinearMap.trace ℝ F (fderiv ℝ u x : F →ₗ[ℝ] F) =
      ∑ i, ∫ x in (K.faceOpposite i).closedInterior, ⟪u x, K.facetNormal i⟫ ∂μHE[0] := by
  set d := dist (K.points 0) (K.points 1) with hd_def
  have hd : d ≠ 0 := (K.dist_points_pos zero_ne_one).ne'
  set v := K.points 1 - K.points 0
  have hvd : ‖v‖ = d := (dist_eq_norm' _ _).symm
  -- In dimension one, `A v = (tr A) v`, so `tr A = ⟪v, A v⟫ / d ^ 2`.
  have htr (A : F →ₗ[ℝ] F) : LinearMap.trace ℝ F A = (d ^ 2)⁻¹ * ⟪v, A v⟫ := by
    have hA : A v = LinearMap.trace ℝ F A • v :=
      LinearMap.congr_fun (LinearMap.eq_trace_smul_one_of_finrank_eq_one hF A) v
    rw [hA, real_inner_smul_right, real_inner_self_eq_norm_sq, hvd]
    field_simp
  -- The fundamental theorem of calculus along the segment.
  set f : ℝ → F := ⇑(AffineMap.lineMap (k := ℝ) (K.points 0) (K.points 1))
  have hderiv (t : ℝ) : HasDerivAt (fun t ↦ ⟪v, u (f t)⟫) ⟪v, fderiv ℝ u (f t) v⟫ t := by
    simpa only [inner_zero_left, add_zero, Function.comp_apply] using
      (hasDerivAt_const t v).inner ℝ ((hu.differentiable one_ne_zero
        (f t)).hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap)
  have hcont : Continuous fun t ↦ ⟪v, fderiv ℝ u (f t) v⟫ := by
    have := hu.continuous_fderiv one_ne_zero
    fun_prop
  have hftc : ∫ t in (0 : ℝ)..1, ⟪v, fderiv ℝ u (f t) v⟫ =
      ⟪v, u (K.points 1)⟫ - ⟪v, u (K.points 0)⟫ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable 0 1)]
    simp only [f, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero]
  -- The facet normals are `v / d` at `v₁` and `-v / d` at `v₀`.
  have h0 : K.facetNormal 0 = d⁻¹ • v := K.facetNormal_zero
  have h1 : K.facetNormal 1 = -(d⁻¹ • v) := by
    rw [facetNormal_one, vsub_eq_sub, ← neg_sub, smul_neg]
  rw [K.setIntegral_closedInterior_eq_dist_smul_intervalIntegral hF, ← hd_def,
    Fin.sum_univ_two, setIntegral_closedInterior_faceOpposite_euclideanHausdorffMeasure_zero,
    setIntegral_closedInterior_faceOpposite_euclideanHausdorffMeasure_zero, h0, h1]
  simp_rw [htr, ContinuousLinearMap.coe_coe]
  rw [intervalIntegral.integral_const_mul, hftc, inner_neg_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm v, real_inner_comm v, smul_eq_mul]
  simp only [Fin.reduceRev]
  field_simp
  ring

/-- **The divergence theorem on a simplex.** Let `K` be a simplex of dimension `d ≥ 1` in a real
inner product space `F` of dimension `d`. For a `C¹` vector field `u` on `F`, the integral of
`div u = tr (Du)` over the closed simplex is the sum over the vertices `vᵢ` of the flux of `u`
through the closed facet opposite `vᵢ`, against `(d - 1)`-dimensional Hausdorff measure, with the
outward unit normal `νᵢ = K.facetNormal i`:

`∫_K div u = ∑ᵢ ∫_{Fᵢ} ⟪u, νᵢ⟫ dHᵈ⁻¹`.

For `d = 1` the facets are the two endpoints, `H⁰` is counting measure, and this is the
fundamental theorem of calculus. -/
theorem integral_div_eq_sum_facet [FiniteDimensional ℝ F] {d : ℕ} [NeZero d]
    (K : Simplex ℝ F d) (hF : finrank ℝ F = d) {u : F → F} (hu : ContDiff ℝ 1 u) :
    ∫ x in K.closedInterior, LinearMap.trace ℝ F (fderiv ℝ u x : F →ₗ[ℝ] F) =
      ∑ i, ∫ x in (K.faceOpposite i).closedInterior, ⟪u x, K.facetNormal i⟫ ∂μHE[d - 1] := by
  obtain _ | _ | n := d
  · exact absurd rfl (NeZero.ne 0)
  · exact K.integral_div_eq_sum_facet_of_eq_one hF hu
  · exact K.integral_div_eq_sum_facet_of_two_le hF hu

end Affine.Simplex
