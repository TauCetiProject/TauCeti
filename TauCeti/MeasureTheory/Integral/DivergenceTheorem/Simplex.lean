/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Simplex
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Calculus.ParametricIntegral.Segment
import TauCeti.Analysis.Sobolev.LipschitzDomain.Simplex
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.MeasureTheory.Integral.Simplex
import TauCeti.MeasureTheory.Measure.Simplex

/-!
# The divergence theorem on a simplex

Let `K` be a simplex of dimension `d ≥ 1` in a real inner product space `F` of dimension `d`. For a
`C¹` vector field `u` on `F`, the integral of `div u = tr (Du)` over the closed simplex is the sum
over the facets of the flux of `u` through the facet against `(d - 1)`-dimensional Hausdorff
measure, with the outward unit normal `Affine.Simplex.facetNormal`.

## Main results

* `Affine.Simplex.integral_div_eq_sum_facet`: the divergence theorem on a simplex.

In dimension at least two, the proof multiplies `u` by a smooth cutoff equal to one near the
simplex and applies the divergence theorem on a Lipschitz domain,
`Set.IsLipschitzDomain.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal`, to the open
simplex. Its frontier is the union of the closed facets, which overlap in null sets
(`Affine.Simplex.euclideanHausdorffMeasure_inter_closedInterior_faceOpposite_eq_zero`);
the outer normal agrees almost everywhere on each facet with the facet normal by
`Affine.Simplex.ae_outerNormal_interior_closedInterior_eq_facetNormal`. In
dimension one the facets are the endpoints, `μHE[0]` is counting measure, and the statement is the
fundamental theorem of calculus along the segment.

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

variable [MeasurableSpace F] [BorelSpace F]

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
      (fun i j hij ↦ K.euclideanHausdorffMeasure_inter_closedInterior_faceOpposite_eq_zero hij)
      (integrableOn_finite_iUnion.2 fun i ↦ (hint i).congr (hae i).symm), tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (hae i)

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
  have hftc : ∫ t in (0 : ℝ)..1, ⟪v, fderiv ℝ u (f t) v⟫ =
      ⟪v, u (K.points 1)⟫ - ⟪v, u (K.points 0)⟫ := by
    have h := sub_eq_intervalIntegral_fderiv_apply (𝕜 := ℝ) (f := u)
      (a := K.points 0) (b := K.points 1) fun _ _ ↦ hu.contDiffAt
    have hcont : Continuous fun t : ℝ ↦ fderiv ℝ u (f t) v := by
      have := hu.continuous_fderiv one_ne_zero
      fun_prop
    rw [← inner_sub_right, h]
    simpa only [f, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm _ (K.points 0),
      v, RCLike.ofReal_real_eq_id, id_eq, innerSL_apply_apply] using
      (innerSL ℝ v).intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 1)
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
