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
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Regular level sets have locally finite surface measure

Let `u` be a real function on a finite-dimensional real inner product space `E` of dimension `n`.
Near a point `x₀` at which `u` is `C¹` with nonzero gradient, the level set `{x | u x = u x₀}`
is a Lipschitz graph over the hyperplane `(ℝ ∙ ∇u(x₀))ᗮ` orthogonal to the gradient, with
slope as small as we like (`ContDiffAt.exists_isOrthogonalLipschitzGraph_setOf_eq_inter_ball`).
Indeed, by the mean value inequality, for two points `x, y` of the level set close to `x₀`,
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

* `ContDiffAt.exists_isOrthogonalLipschitzGraph_setOf_eq_inter_ball`: near a regular point, a
  level set is an orthogonal `L`-Lipschitz graph over the hyperplane orthogonal to the gradient,
  for every slope `L > 0`.
* `ContDiffOn.euclideanHausdorffMeasure_setOf_eq_inter_ne_top`: a regular level set of a `C¹`
  function has finite `Hⁿ⁻¹` measure in each compact subset of the domain.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §3.3 (the implicit function theorem for Lipschitz graphs).
-/

public section

open Filter Metric MeasureTheory Module Set TauCeti
open scoped NNReal ENNReal Topology RealInnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E → ℝ} {x₀ : E}

namespace ContDiffAt

/-- **Regular level sets are locally flat Lipschitz graphs.** If `u` is `C¹` near `x₀` with
nonzero derivative at `x₀`, then for every slope `L > 0` there is `r > 0` such that the part of
the level set `{x | u x = u x₀}` in `ball x₀ r` is an orthogonal `L`-Lipschitz graph over the
hyperplane orthogonal to the gradient `∇u(x₀)`. -/
theorem exists_isOrthogonalLipschitzGraph_setOf_eq_inter_ball [CompleteSpace E]
    (hu : ContDiffAt ℝ 1 u x₀) (hx₀ : fderiv ℝ u x₀ ≠ 0) {L : ℝ≥0} (hL : 0 < L) :
    ∃ r > 0, IsOrthogonalLipschitzGraph (ℝ ∙ ∇ u x₀)ᗮ ({x | u x = u x₀} ∩ ball x₀ r) L := by
  set Λ := fderiv ℝ u x₀
  set θ : ℝ := L / (1 + L)
  have hΛ : 0 < ‖Λ‖ := norm_pos_iff.2 hx₀
  have hθ : 0 < θ := div_pos (NNReal.coe_pos.2 hL) (by positivity)
  -- Near `x₀`, `u` is differentiable with derivative within `θ ‖Λ‖` of `Λ`.
  have hdiff : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt one_ne_zero
  have hclose : ∀ᶠ y in 𝓝 x₀, ‖fderiv ℝ u y - Λ‖ < θ * ‖Λ‖ := by
    have hcont := hu.continuousAt_fderiv one_ne_zero
    exact (hcont.eventually (ball_mem_nhds Λ (mul_pos hθ hΛ))).mono fun y hy ↦ by
      rwa [dist_eq_norm] at hy
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (hdiff.and hclose)
  refine ⟨r, hr, isOrthogonalLipschitzGraph_of_normalChord_le_mul_dist fun x hx y hy ↦ ?_⟩
  -- The mean value inequality bounds the normal part of the chord `x - y`.
  have hmv := (convex_ball x₀ r).norm_image_sub_le_of_norm_fderiv_le' (fun z hz ↦ (hr' z hz).1)
    (fun z hz ↦ (hr' z hz).2.le) hy.2 hx.2
  have hux : u x = u y := hx.1.trans hy.1.symm
  rw [hux, sub_self, zero_sub, norm_neg] at hmv
  have hg : ∇ u x₀ ≠ 0 := by
    rwa [Ne, ← (InnerProductSpace.toDual ℝ E).map_eq_zero_iff, toDual_gradient]
  have hnorm : ‖∇ u x₀‖ = ‖Λ‖ := by
    rw [← (InnerProductSpace.toDual ℝ E).norm_map, toDual_gradient]
  have hinner : ⟪∇ u x₀, x - y⟫ = Λ (x - y) := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  have hproj : ‖(ℝ ∙ ∇ u x₀)ᗮᗮ.starProjection (x - y)‖ = ‖Λ (x - y)‖ / ‖Λ‖ := by
    simp only [Submodule.orthogonal_orthogonal]
    rw [Submodule.starProjection_singleton, norm_smul, norm_div, RCLike.norm_ofReal,
      hinner, ← hnorm, abs_of_pos (pow_pos (norm_pos_iff.2 hg) 2)]
    field_simp
  rw [hproj, div_le_iff₀ hΛ, dist_eq_norm]
  calc ‖Λ (x - y)‖ ≤ θ * ‖Λ‖ * ‖x - y‖ := hmv
    _ = θ * ‖x - y‖ * ‖Λ‖ := by ring

end ContDiffAt

namespace ContDiffOn

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Near a regular point, the level set through it has finite `Hⁿ⁻¹` measure in a small ball. -/
private theorem exists_euclideanHausdorffMeasure_setOf_eq_inter_ball_ne_top
    (hu : ContDiffAt ℝ 1 u x₀) (hx₀ : fderiv ℝ u x₀ ≠ 0) :
    ∃ r > 0, μHE[finrank ℝ E - 1] ({x | u x = u x₀} ∩ ball x₀ r) ≠ ∞ := by
  obtain ⟨r, hr, hgraph⟩ := hu.exists_isOrthogonalLipschitzGraph_setOf_eq_inter_ball hx₀ one_pos
  refine ⟨r, hr, ne_top_of_le_ne_top ?_
    (hgraph.antilipschitzWith_domRestrict_orthogonalProjectionOnto
      |>.le_euclideanHausdorffMeasure_image_of_domRestrict _)⟩
  set S := (ℝ ∙ ∇ u x₀)ᗮ
  have hg : ∇ u x₀ ≠ 0 := by
    rwa [Ne, ← (InnerProductSpace.toDual ℝ E).map_eq_zero_iff, toDual_gradient]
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
      · obtain ⟨r, hr, hfin⟩ := exists_euclideanHausdorffMeasure_setOf_eq_inter_ball_ne_top hux
          (hreg x hxU hxt)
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
