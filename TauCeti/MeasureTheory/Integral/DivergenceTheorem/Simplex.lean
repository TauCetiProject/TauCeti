/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Simplex
import TauCeti.Analysis.Calculus.ParametricIntegral.Segment
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.MeasureTheory.Integral.Simplex

/-!
# The divergence theorem on a simplex in every positive dimension

Let `K` be a simplex of dimension `d ≥ 1` in a real inner product space `F` of dimension `d`. For a
vector field `u` that is `C¹` at every point of the closed simplex, the integral of
`div u = tr (Du)` over the closed simplex is the sum over the facets of the flux of `u` through
the facet against `(d - 1)`-dimensional Hausdorff measure, with the outward unit normal
`Affine.Simplex.facetNormal`.

## Main results

* `Affine.Simplex.integral_div_eq_sum_facet`: the divergence theorem on a simplex of any positive
  dimension.

In dimension at least two this is
`Affine.Simplex.setIntegral_trace_fderiv_eq_sum_setIntegral_inner`. In dimension one the facets are
the endpoints, `μHE[0]` is counting measure, and the statement is the fundamental theorem of
calculus along the segment.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Texts in
  Applied Mathematics 72, Springer, 2021, Definition 14.10, p. 164 (the Raviart–Thomas degrees
  of freedom, which are facet fluxes).
-/

public section

open MeasureTheory Module Set TauCeti
open scoped RealInnerProductSpace

namespace Affine.Simplex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable [MeasurableSpace F] [BorelSpace F]

/-- The divergence theorem on a segment, from the fundamental theorem of calculus. -/
private theorem integral_div_eq_sum_facet_of_eq_one [FiniteDimensional ℝ F] (K : Simplex ℝ F 1)
    (hF : finrank ℝ F = 1) {u : F → F} (hu : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x) :
    ∫ x in K.closedInterior, LinearMap.trace ℝ F (fderiv ℝ u x : F →ₗ[ℝ] F) =
      ∑ i, ∫ x in (K.faceOpposite i).closedInterior, ⟪u x, K.facetNormal i⟫ ∂μHE[0] := by
  set d := dist (K.points 0) (K.points 1) with hd_def
  have hd : d ≠ 0 := (dist_pos.2 (K.independent.injective.ne zero_ne_one)).ne'
  set v := K.points 1 - K.points 0
  have hvd : ‖v‖ = d := (dist_eq_norm' _ _).symm
  -- In dimension one, `A v = (tr A) v`, so `tr A = ⟪v, A v⟫ / d ^ 2`.
  have htr (A : F →ₗ[ℝ] F) : LinearMap.trace ℝ F A = (d ^ 2)⁻¹ * ⟪v, A v⟫ := by
    have hA : A v = LinearMap.trace ℝ F A • v :=
      LinearMap.congr_fun (LinearMap.eq_trace_smul_one_of_finrank_eq_one hF A) v
    rw [hA, real_inner_smul_right, real_inner_self_eq_norm_sq, hvd]
    field_simp
  -- The segment is `t ↦ v₀ + t • v` on `[0, 1]`, and `u` is `C¹` along it.
  set f : ℝ → F := ⇑(AffineMap.lineMap (k := ℝ) (K.points 0) (K.points 1))
  have hf (t : ℝ) : f t = K.points 0 + t • v := by
    simp only [f, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, v, add_comm (t • _)]
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 1 u (K.points 0 + t • v) :=
    hf t ▸ hu _ (K.closedInterior_eq_affineSegment ▸ mem_image_of_mem f ht)
  have hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ u (K.points 0 + t • v) v) (Icc 0 1) :=
    fun t ht ↦ (ContinuousAt.comp (f := fun t : ℝ ↦ K.points 0 + t • v)
      ((hseg t ht).fderiv_right (m := 0) le_rfl).continuousAt (by fun_prop)).clm_apply
      continuousAt_const |>.continuousWithinAt
  -- The fundamental theorem of calculus along the segment, paired with `v`.
  have hftc : ∫ t in (0 : ℝ)..1, ⟪v, fderiv ℝ u (f t) v⟫ =
      ⟪v, u (K.points 1)⟫ - ⟪v, u (K.points 0)⟫ := by
    have h := sub_eq_intervalIntegral_fderiv_apply (𝕜 := ℝ) (f := u) hseg
    simp_rw [hf]
    rw [← inner_sub_right, h]
    exact (innerSL ℝ v).intervalIntegral_comp_comm (hcont.intervalIntegrable_of_Icc zero_le_one)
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
inner product space `F` of dimension `d`. For a vector field `u` that is `C¹` at every point of the
closed simplex, the integral of `div u = tr (Du)` over the closed simplex is the sum over the
vertices `vᵢ` of the flux of `u` through the closed facet opposite `vᵢ`, against
`(d - 1)`-dimensional Hausdorff measure, with the outward unit normal `νᵢ = K.facetNormal i`:

`∫_K div u = ∑ᵢ ∫_{Fᵢ} ⟪u, νᵢ⟫ dHᵈ⁻¹`.

For `d = 1` the facets are the two endpoints, `H⁰` is counting measure, and this is the
fundamental theorem of calculus. -/
theorem integral_div_eq_sum_facet [FiniteDimensional ℝ F] {d : ℕ} [NeZero d]
    (K : Simplex ℝ F d) (hF : finrank ℝ F = d) {u : F → F}
    (hu : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x) :
    ∫ x in K.closedInterior, LinearMap.trace ℝ F (fderiv ℝ u x : F →ₗ[ℝ] F) =
      ∑ i, ∫ x in (K.faceOpposite i).closedInterior, ⟪u x, K.facetNormal i⟫ ∂μHE[d - 1] := by
  obtain _ | _ | n := d
  · exact absurd rfl (NeZero.ne 0)
  · exact K.integral_div_eq_sum_facet_of_eq_one hF hu
  · exact K.setIntegral_trace_fderiv_eq_sum_setIntegral_inner hF (by omega) hu

end Affine.Simplex
