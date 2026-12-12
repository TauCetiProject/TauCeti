/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.InnerProductSpace.Projection.LipschitzGraph
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Regular level sets have locally finite surface measure

Let `u` be a real function on a finite-dimensional real inner product space `E` of dimension `n`.
Near a point `x₀` at which `u` is strictly differentiable with nonzero gradient (for instance,
`C¹` with nonzero gradient), the level set `{x | u x = u x₀}` is a Lipschitz graph over the
hyperplane `(ℝ ∙ ∇u(x₀))ᗮ` orthogonal to the gradient, with slope as small as we like
(`HasStrictFDerivAt.exists_isOrthogonalLipschitzGraph_setOf_eq_inter_ball`).
Indeed, by strict differentiability, for two points `x, y` of the level set close to `x₀`,
`|⟪∇u(x₀), y - x⟫| = |u y - u x - Du(x₀) (y - x)|` is small compared with `‖∇u(x₀)‖ ‖y - x‖`, so
every chord of the level set is almost orthogonal to `∇u(x₀)`.

Orthogonal projection onto the hyperplane is then injective on the level set with Lipschitz
inverse, so the `(n - 1)`-dimensional Hausdorff measure `Hⁿ⁻¹ = μHE[n - 1]` of the level set
near `x₀` is at most a constant times the volume of a ball in the hyperplane. By compactness,
if `u` is `C¹` on an open set `U` and `t` is a regular level of `u` on `U`, then the level set
`{x | u x = t}` has finite `Hⁿ⁻¹` measure in every compact subset of `U`
(`ContDiffOn.euclideanHausdorffMeasure_setOf_eq_inter_ne_top`). This is the finiteness that
makes regular superlevel sets have locally finite perimeter.

## Main results

* `HasStrictFDerivAt.exists_isOrthogonalLipschitzGraph_setOf_eq_inter_ball`: near a regular
  point, a level set is an orthogonal `K`-Lipschitz graph over the hyperplane orthogonal to the
  gradient, for every slope `K > 0`.
* `ContDiffOn.euclideanHausdorffMeasure_setOf_eq_inter_ne_top`: a regular level set of a `C¹`
  function has finite `Hⁿ⁻¹` measure in each compact subset of the domain.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §3.3 (the area formula, which computes the surface measure of Lipschitz graphs).
-/

public section

open Filter Metric MeasureTheory Module Set TauCeti
open scoped NNReal ENNReal Topology RealInnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E → ℝ} {x₀ : E}

namespace HasStrictFDerivAt

/-- **Regular level sets are locally flat Lipschitz graphs.** If `u` is strictly differentiable at
`x₀` with nonzero derivative, then for every slope `K > 0` there is `r > 0` such that the part of
the level set `{x | u x = u x₀}` in `ball x₀ r` is an orthogonal `K`-Lipschitz graph over the
hyperplane orthogonal to the gradient `∇u(x₀)`. -/
theorem exists_isOrthogonalLipschitzGraph_setOf_eq_inter_ball [CompleteSpace E]
    {L : E →L[ℝ] ℝ} (hu : HasStrictFDerivAt u L x₀) (hL : L ≠ 0) {K : ℝ≥0} (hK : 0 < K) :
    ∃ r > 0, IsOrthogonalLipschitzGraph (ℝ ∙ ∇ u x₀)ᗮ ({x | u x = u x₀} ∩ ball x₀ r) K := by
  set θ : ℝ := K / (1 + K)
  have hL' : 0 < ‖L‖ := norm_pos_iff.2 hL
  have hθ : 0 < θ := div_pos (NNReal.coe_pos.2 hK) (by positivity)
  -- Near `(x₀, x₀)`, strict differentiability bounds `u x - u y - L (x - y)` by `θ ‖L‖ ‖x - y‖`.
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (hu.isLittleO.def (mul_pos hθ hL'))
  refine ⟨r, hr, isOrthogonalLipschitzGraph_of_normalChord_le_mul_dist fun x hx y hy ↦ ?_⟩
  -- On the level set this bounds the normal part of the chord `x - y`.
  have hchord := hr' (x, y) (by rw [← ball_prod_same]; exact ⟨hx.2, hy.2⟩)
  have hux : u x = u y := hx.1.trans hy.1.symm
  simp only [hux, sub_self, zero_sub, norm_neg] at hchord
  have hΛ : fderiv ℝ u x₀ = L := hu.hasFDerivAt.fderiv
  have hproj : ‖(ℝ ∙ ∇ u x₀)ᗮᗮ.starProjection (x - y)‖ = ‖L (x - y)‖ / ‖L‖ := by
    simp only [Submodule.orthogonal_orthogonal]
    rw [Submodule.starProjection_singleton, norm_smul, norm_div, RCLike.norm_ofReal,
      inner_gradient_left, norm_gradient_eq_norm_fderiv, hΛ, abs_of_pos (pow_pos hL' 2)]
    field_simp
  rw [hproj, div_le_iff₀ hL', dist_eq_norm]
  calc ‖L (x - y)‖ ≤ θ * ‖L‖ * ‖x - y‖ := hchord
    _ = θ * ‖x - y‖ * ‖L‖ := by ring

end HasStrictFDerivAt

namespace ContDiffOn

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Near a regular point, the level set through it has finite `Hⁿ⁻¹` measure in a small ball. -/
private theorem exists_euclideanHausdorffMeasure_setOf_eq_inter_ball_ne_top {L : E →L[ℝ] ℝ}
    (hu : HasStrictFDerivAt u L x₀) (hL : L ≠ 0) :
    ∃ r > 0, μHE[finrank ℝ E - 1] ({x | u x = u x₀} ∩ ball x₀ r) ≠ ∞ := by
  obtain ⟨r, hr, hgraph⟩ := hu.exists_isOrthogonalLipschitzGraph_setOf_eq_inter_ball hL one_pos
  refine ⟨r, hr, ne_top_of_le_ne_top ?_
    (hgraph.antilipschitzWith_domRestrict_orthogonalProjectionOnto
      |>.le_euclideanHausdorffMeasure_image_of_domRestrict _)⟩
  set S := (ℝ ∙ ∇ u x₀)ᗮ
  have hg : ∇ u x₀ ≠ 0 := mt gradient_eq_zero_iff.1 (hu.hasFDerivAt.fderiv.symm ▸ hL)
  -- The projected level set lies in a ball of the hyperplane `S`, of dimension `n - 1`.
  have hsub : S.orthogonalProjectionOnto '' ({x | u x = u x₀} ∩ ball x₀ r) ⊆
      ball (S.orthogonalProjectionOnto x₀) r := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball, S.dist_orthogonalProjectionOnto]
    exact (S.norm_starProjection_apply_le _).trans_lt (mem_ball_iff_norm.1 hx.2)
  have hdim : finrank ℝ E - 1 = finrank ℝ S :=
    (Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hg).symm
  refine ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ?_ (measure_mono hsub))
  rw [hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  exact measure_ball_lt_top.ne

/-- **Regular level sets have locally finite surface measure.** If `u` is `C¹` on an open set
`U` and `t` is a regular level of `u` on `U`, so that `u` has nonzero derivative at every point of
`U` where `u = t`, then for every compact `K ⊆ U` the level set `{x | u x = t}` has finite
`(n - 1)`-dimensional Hausdorff measure in `K`. -/
theorem euclideanHausdorffMeasure_setOf_eq_inter_ne_top {U : Set E} (hu : ContDiffOn ℝ 1 u U)
    (hU : IsOpen U) {t : ℝ} (hreg : ∀ x ∈ U, u x = t → fderiv ℝ u x ≠ 0) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    μHE[finrank ℝ E - 1] ({x | u x = t} ∩ K) ≠ ∞ := by
  set ν := (μHE[finrank ℝ E - 1] : Measure E).restrict {x | u x = t}
  -- Every point of `K` has a ball meeting the level set in a set of finite measure.
  have hloc : ∀ x ∈ K, ν.FiniteAtFilter (𝓝[K] x) := by
    intro x hx
    have hxU := hKU hx
    have hux : ContDiffAt ℝ 1 u x := hu.contDiffAt (hU.mem_nhds hxU)
    obtain ⟨r, hr, hfin⟩ : ∃ r > 0, ν (ball x r) ≠ ∞ := by
      by_cases hxt : u x = t
      · obtain ⟨r, hr, hfin⟩ := exists_euclideanHausdorffMeasure_setOf_eq_inter_ball_ne_top
          (hux.hasStrictFDerivAt_fderiv one_ne_zero) (hreg x hxU hxt)
        refine ⟨r, hr, ?_⟩
        rwa [Measure.restrict_apply measurableSet_ball, inter_comm, ← hxt]
      · -- Off the level, a small ball misses the level set.
        obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1
          (hux.continuousAt.eventually (isOpen_ne.mem_nhds hxt))
        refine ⟨r, hr, ?_⟩
        rw [Measure.restrict_apply measurableSet_ball,
          (disjoint_left.2 fun y hy hyt ↦ hr' y hy hyt).inter_eq]
        simp
    exact ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), hfin.lt_top⟩
  have hνK := hK.measure_lt_top_of_nhdsWithin hloc
  rw [Measure.restrict_apply hK.isClosed.measurableSet, inter_comm] at hνK
  exact hνK.ne

end ContDiffOn
