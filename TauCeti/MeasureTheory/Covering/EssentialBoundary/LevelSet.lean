/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.MeasureTheory.Measure.Haar.Slab

/-!
# The essential boundary of a superlevel set at regular points

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E`. If a real
function `u` is differentiable at `x` with nonzero derivative, then near `x` the superlevel set
`{y | u x < u y}` and the sublevel set `{y | u y < u x}` each contain, inside every small ball
`ball x ρ`, a ball of radius proportional to `ρ`. Hence the superlevel set has neither density
zero nor density one at `x`, so `x` lies in its essential boundary
(`HasFDerivAt.mem_essentialBoundary_setOf_lt`).

For `u` continuous on an open set `U` whose level `t` is regular on `U`, the points of `U` where
`u > t` lie in the interior of the superlevel set and those where `u < t` lie in the interior of
its complement. So inside `U` the essential boundary of `{x | t < u x}` is exactly the level set
(`ContinuousOn.essentialBoundary_setOf_lt_inter_eq_of_fderiv_ne_zero`). This is the
measure-theoretic counterpart of `Continuous.frontier_setOf_lt_eq_of_fderiv_ne_zero`; it is the
boundary that the perimeter of a regular superlevel set measures.

At a point `x` where `u` has a nonzero derivative `L`, the blow-ups
`(fun y => x + r • y) ⁻¹' {y | u x < u y}` of the superlevel set converge locally in measure, as
`r → 0⁺`, to the half-space `{y | 0 < L y}`
(`HasFDerivAt.tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_inter`): on a compact set the
symmetric difference lies, for small `r`, in a thin slab around the kernel of `L`, whose measure
is small (`TauCeti.tendsto_addHaar_closedBall_inter_abs_le`).

## Main results

* `HasFDerivAt.not_hasDensityAt_zero_interior_setOf_lt`: at a point with nonzero derivative, the
  interior of the superlevel set does not have density zero.
* `HasFDerivAt.mem_essentialBoundary_setOf_lt`: a point with nonzero derivative is an essential
  boundary point of the superlevel set through it.
* `HasFDerivAt.tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_inter`: blow-ups of the
  superlevel set at a point of nonzero derivative converge to a half-space.
* `ContinuousOn.essentialBoundary_setOf_lt_inter_eq_of_fderiv_ne_zero`: inside an open set on
  which `u` is continuous and `t` is a regular level, the essential boundary of `{x | t < u x}`
  is `{x | u x = t}`.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §5.8 and §5.11.
-/

public section

open Filter Metric MeasureTheory Set TauCeti
open scoped Topology symmDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ}
  {L : E →L[ℝ] ℝ} {x : E}

namespace HasFDerivAt

/-- At a point where `u` has a nonzero derivative, the interior of the superlevel set
`{y | u x < u y}` does not have density zero: every small ball `ball x ρ` contains a ball of
radius proportional to `ρ` on which `u > u x`. -/
theorem not_hasDensityAt_zero_interior_setOf_lt (hu : HasFDerivAt u L x) (hL : L ≠ 0) :
    ¬HasDensityAt μ (interior {y | u x < u y}) x 0 := by
  -- A unit vector `e` along which `u` increases at the rate `c = L e > 0`.
  obtain ⟨e, he, hc⟩ : ∃ e : E, ‖e‖ = 1 ∧ 0 < L e := by
    obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
      by_contra! h
      exact hL (ContinuousLinearMap.ext h)
    have hw0 : w ≠ 0 := fun h ↦ hw (by simp [h])
    rcases hw.lt_or_gt with hneg | hpos
    · exact ⟨-‖w‖⁻¹ • w, by simp [norm_smul, hw0],
        by simpa using mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 hw0)) hneg⟩
    · exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw0], by simp [hpos, hw0]⟩
  set c := L e
  have hLn : 0 < ‖L‖ := norm_pos_iff.2 hL
  have hcL : c ≤ ‖L‖ := by simpa [he] using (le_abs_self c).trans (L.le_opNorm e)
  -- The ball of radius `δ ρ` about `x + (ρ / 2) • e` lies in `ball x ρ`, where `u > u x`.
  set δ := c / (8 * ‖L‖)
  have hδ : 0 < δ := by positivity
  have hδL : ‖L‖ * δ = c / 8 := by simp only [δ]; field_simp
  have hδ2 : δ ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨ρ₀, hρ₀, hρ₀u⟩ := Metric.eventually_nhds_iff_ball.1
    (hu.isLittleO.def (show 0 < c / 4 by positivity))
  refine not_hasDensityAt_zero_of_eventually_exists_ball_subset hδ ?_
  filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ ⟨hρ, hρρ₀⟩
  have hball : ∀ z ∈ ball (x + (ρ / 2) • e) (δ * ρ), ‖z - x‖ < ρ ∧ u x < u z := by
    intro z hz
    set h := z - (x + (ρ / 2) • e)
    have hh : ‖h‖ < δ * ρ := by rwa [← dist_eq_norm]
    have hzx : z - x = h + (ρ / 2) • e := by simp only [h]; abel
    have hnorm : ‖z - x‖ < ρ := by
      rw [hzx]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
      nlinarith [hδ2]
    have hLh : |L h| ≤ c / 8 * ρ := by
      rw [← Real.norm_eq_abs, ← hδL, mul_assoc]
      exact (L.le_opNorm h).trans (by gcongr)
    have herr := hρ₀u z (mem_ball_iff_norm.2 (hnorm.trans hρρ₀))
    rw [Real.norm_eq_abs, hzx, map_add, map_smul, smul_eq_mul] at herr
    have hzx' : c / 4 * ‖z - x‖ ≤ c / 4 * ρ := by gcongr
    rw [hzx] at hzx'
    refine ⟨hnorm, ?_⟩
    nlinarith [neg_abs_le (u z - u x - (L h + ρ / 2 * c)), neg_abs_le (L h)]
  exact ⟨x + (ρ / 2) • e, subset_inter (interior_maximal (fun z hz ↦ by
    rw [mem_ofPred_eq]; exact (hball z hz).2) isOpen_ball)
    fun z hz ↦ mem_ball_iff_norm.2 (hball z hz).1⟩

/-- **A point with nonzero derivative is an essential boundary point of the superlevel set
through it.** Against an additive Haar measure, if `u` has a nonzero derivative at `x`, then
`{y | u x < u y}` has neither density zero nor density one at `x`. No continuity of `u` away
from `x` is needed. -/
theorem mem_essentialBoundary_setOf_lt (hu : HasFDerivAt u L x) (hL : L ≠ 0) :
    x ∈ essentialBoundary μ {y | u x < u y} := by
  refine mem_essentialBoundary.2 ⟨fun h1 ↦ ?_, fun h0 ↦ hu.not_hasDensityAt_zero_interior_setOf_lt
    hL (mem_essentialExterior.1 (essentialExterior_anti interior_subset h0))⟩
  -- The open set `T = interior {y | u y < u x}` is disjoint from the superlevel set, so the latter
  -- having density one would give `T` density zero, which the same argument for `-u` excludes.
  set T := interior {y | u y < u x}
  have hsub : {y | u x < u y} ⊆ Tᶜ := fun y hy hyT ↦ by
    have hyx : y ∈ {y | u y < u x} := interior_subset hyT
    rw [mem_ofPred_eq] at hy hyx
    exact lt_asymm hy hyx
  have hT : x ∈ essentialExterior μ T := by
    rw [← essentialInterior_compl isOpen_interior.measurableSet.nullMeasurableSet]
    exact essentialInterior_mono hsub h1
  have hneg := hu.neg.not_hasDensityAt_zero_interior_setOf_lt (μ := μ) (neg_ne_zero.2 hL)
  simp only [Pi.neg_apply, neg_lt_neg_iff] at hneg
  exact hneg (mem_essentialExterior.1 hT)


/-- **Blow-ups of a superlevel set at a regular point.** Against an additive Haar measure, if `u`
has a nonzero derivative `L` at `x`, the blow-ups `(fun y => x + r • y) ⁻¹' {y | u x < u y}`
converge locally in measure, as `r → 0⁺`, to the half-space `{y | 0 < L y}`: for every compact
set `K`, the measure of their symmetric difference inside `K` tends to zero. -/
theorem tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_inter
    (hu : HasFDerivAt u L x) (hL : L ≠ 0) {K : Set E} (hK : IsCompact K) :
    Tendsto (fun r : ℝ =>
      μ ((((fun y => x + r • y) ⁻¹' {y | u x < u y}) ∆ {y | 0 < L y}) ∩ K)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- A slab of measure at most `ε`.
  obtain ⟨δ, hδε, hδ⟩ := ((ENNReal.tendsto_nhds_zero.1
    (tendsto_addHaar_closedBall_inter_abs_le (μ := μ) hL R) ε hε).and
    self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  -- Near `x`, `u` agrees with its linearization up to an error `δ / (|R| + 1) • ‖h‖`.
  have hR : 0 < |R| + 1 := by positivity
  obtain ⟨η, hη, hηu⟩ := Metric.eventually_nhds_iff.1
    ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hu).def (div_pos hδ hR))
  filter_upwards [Ioo_mem_nhdsGT (div_pos hη hR)] with r hr
  refine (measure_mono fun y hy => ?_).trans hδε
  have hyR : ‖y‖ ≤ |R| := (mem_closedBall_zero_iff.1 (hKR hy.2)).trans (le_abs_self R)
  have hry : ‖r • y‖ < η := by
    rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    calc r * ‖y‖ ≤ r * |R| := by gcongr; exact hr.1.le
      _ < η / (|R| + 1) * (|R| + 1) := by
        nlinarith [hr.1, hr.2, abs_nonneg R]
      _ = η := div_mul_cancel₀ η hR.ne'
  have hlin := hηu (by simpa using hry)
  rw [Real.norm_eq_abs, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.1.le] at hlin
  -- The linearization error at `r • y` is less than `r δ`.
  have herr : |u (x + r • y) - u x - r * L y| < r * δ := by
    calc |u (x + r • y) - u x - r * L y| ≤ δ / (|R| + 1) * (r * ‖y‖) := hlin
      _ ≤ δ / (|R| + 1) * (r * |R|) := by gcongr; exact hr.1.le
      _ < r * δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hR]
        nlinarith [hr.1, hδ, abs_nonneg R]
  rw [abs_lt] at herr
  refine ⟨hKR hy.2, ?_⟩
  simp only [mem_ofPred_eq]
  rw [abs_le]
  rcases hy.1 with ⟨hys, hyH⟩ | ⟨hyH, hys⟩
  · simp only [mem_preimage, mem_ofPred_eq, not_lt] at hys hyH
    exact ⟨by nlinarith [hr.1], by linarith⟩
  · simp only [mem_preimage, mem_ofPred_eq, not_lt] at hys hyH
    exact ⟨by linarith, by nlinarith [hr.1]⟩

end HasFDerivAt

namespace ContinuousOn

/-- **The essential boundary of a regular superlevel set is the level set.** Against an
additive Haar measure, if `u` is continuous on an open set `U` and has nonzero derivative at
every point of `U` on the level `t`, then inside `U` the essential boundary of `{x | t < u x}`
is the level set `{x | u x = t}`. -/
theorem essentialBoundary_setOf_lt_inter_eq_of_fderiv_ne_zero {U : Set E} (hu : ContinuousOn u U)
    (hU : IsOpen U) {t : ℝ} (hreg : ∀ x ∈ U, u x = t → fderiv ℝ u x ≠ 0) :
    essentialBoundary μ {x | t < u x} ∩ U = {x | u x = t} ∩ U := by
  ext x
  refine ⟨fun ⟨hx, hxU⟩ ↦ ⟨?_, hxU⟩, fun ⟨hxt, hxU⟩ ↦ ⟨?_, hxU⟩⟩
  · have hcont := hu.continuousAt (hU.mem_nhds hxU)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- Below the level, a neighbourhood of `x` misses the superlevel set.
      refine (mem_essentialBoundary.1 hx).2 (compl_closure_subset_essentialExterior ?_)
      rw [mem_compl_iff, mem_closure_iff_frequently, not_frequently]
      filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with y hy using not_lt.2 hy.le
    · -- Above the level, a neighbourhood of `x` lies in the superlevel set.
      refine (mem_essentialBoundary.1 hx).1 (interior_subset_essentialInterior ?_)
      exact mem_interior_iff_mem_nhds.2 (hcont.eventually (lt_mem_nhds hgt))
  · have hd := hreg x hxU hxt
    have hmem := (differentiableAt_of_fderiv_ne_zero hd).hasFDerivAt.mem_essentialBoundary_setOf_lt
      (μ := μ) hd
    rwa [hxt] at hmem

end ContinuousOn
