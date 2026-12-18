/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# Mollifying functions with the sub-mean-value property

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, and
let `U ⊆ E` be open. Consider a function `u`, locally integrable on `U`, with the
**sub-mean-value property** at almost every point of `U`:

`u x ≤ ⨍ z in ball x r, u z ∂μ` whenever `closedBall x r ⊆ U`.

Subharmonic functions with values in `[-∞, ∞)` have it once they are known to be locally
integrable, after replacing them by their real parts; no semicontinuity is assumed here. This file
proves that such a function has **nondecreasing ball means**: for every centre `y` and radii
`0 < r ≤ R` with `closedBall y R ⊆ U`,

`⨍ z in ball y r, u z ∂μ ≤ ⨍ z in ball y R, u z ∂μ`.

The centre `y` is arbitrary, not only one of the points where the sub-mean-value inequality holds.

## The argument

Mollify: `ρ ⋆ u`, with `ρ` a normalized smooth bump of outer radius `ε`, is smooth on the points
whose closed `ε`-ball lies in `U` (`ContDiffBump.contDiffAt_normed_convolution`). It inherits the
sub-mean-value property on small balls (`ContDiffBump.normed_convolution_le_setAverage_ball`): by
Fubini and translation invariance, the average of `ρ ⋆ u` over `ball y r` is the `ρ`-weighted
average over `t` of the averages of `u` over `ball (y - t) r`, and each of these is at least
`u (y - t)` for almost every `t`.

A `C²` function with the sub-mean-value property at `x` has `Δ f x ≥ 0`
(`TauCeti.laplacian_nonneg_of_frequently_le_setAverage`): if `Δ f < 0` near `x`, the quantitative
mean-value inequality `TauCeti.mul_le_setIntegral_ball_add_of_neg_le_laplacian`, applied to `-f`,
puts `f x` strictly above its averages over small balls. So the mollifications have nonnegative
Laplacian (`ContDiffBump.laplacian_normed_convolution_nonneg`), and their ball averages increase
with the radius (`TauCeti.setAverage_ball_le_setAverage_ball_of_laplacian_nonneg`). Letting the
radius of the bump tend to `0`, the mollifications converge to `u` in `L¹` near `closedBall y R`,
so their ball averages converge to those of `u`, and the inequality passes to the limit.

## Main declarations

* `TauCeti.laplacian_nonneg_of_frequently_le_setAverage`: a `C²` function with the sub-mean-value
  inequality on arbitrarily small balls about `x` has nonnegative Laplacian at `x`.
* `ContDiffBump.normed_convolution_le_setAverage_ball`: mollification preserves the
  sub-mean-value property.
* `ContDiffBump.laplacian_normed_convolution_nonneg`: the mollification of a function with the
  sub-mean-value property has nonnegative Laplacian.
* `TauCeti.setAverage_ball_le_setAverage_ball_of_ae_le_setAverage_ball`: **monotonicity of the
  ball means** of a function with the sub-mean-value property.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Theorem 4.18
  (monotone means and regularisation of subharmonic functions).
-/

public section

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ}
  {U : Set E}

namespace TauCeti

/-- **The Laplacian of a function with the sub-mean-value property is nonnegative.** If `f` is
`C²` on a neighbourhood of `x` and `f x` is at most the average of `f` over `ball x r` for
arbitrarily small radii `r > 0`, then `Δ f x ≥ 0`. -/
theorem laplacian_nonneg_of_frequently_le_setAverage {f : E → ℝ} {x : E} {s : Set E}
    (hs : s ∈ 𝓝 x) (hf : ContDiffOn ℝ 2 f s)
    (h : ∃ᶠ r in 𝓝[>] 0, f x ≤ ⨍ y in ball x r, f y ∂μ) : 0 ≤ Δ f x := by
  by_contra! hneg
  -- Near `x`, `Δ f` stays below `Δ f x / 2 < 0`.
  have hΔ : ∀ᶠ y in 𝓝 x, Δ f y < Δ f x / 2 :=
    (hf.contDiffAt hs).continuousAt_laplacian.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 (inter_mem hs hΔ)
  obtain ⟨r, hr, hrδ⟩ := (h.and_eventually (Ioo_mem_nhdsGT hδ)).exists
  have hrs : closedBall x r ⊆ ball x δ := closedBall_subset_ball hrδ.2
  -- The mean-value inequality for `-f`, whose Laplacian is at least `-Δ f x / 2 > 0`.
  have hmv := mul_le_setIntegral_ball_add_of_neg_le_laplacian (μ := μ) (w := -f)
    (K := Δ f x / 2) ((hf.mono fun y hy ↦ (hδs (ball_subset_ball hrδ.2.le hy)).1).neg)
    (hf.continuousOn.neg.mono fun y hy ↦ (hδs (hrs hy)).1) fun y hy ↦ by
      have hy' : Δ f y < Δ f x / 2 := (hδs (ball_subset_ball hrδ.2.le hy)).2
      rw [laplacian_neg, Pi.neg_apply]
      linarith
  have hpos : 0 < μ.real (ball x r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos μ x hrδ.1).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos] at hr
  simp only [Pi.neg_apply, integral_neg] at hmv
  have hn : 0 < 2 * ((Module.finrank ℝ E : ℝ) + 2) := by positivity
  have hcorr : Δ f x / 2 * r ^ 2 / (2 * ((Module.finrank ℝ E : ℝ) + 2)) * μ.real (ball x r) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith)
      (pow_pos hrδ.1 2)) hn) hpos
  linarith

end TauCeti

namespace ContDiffBump

/-- **Mollification preserves the sub-mean-value property.** Let `φ` be a smooth bump about the
origin and `r > 0`. If `u` is integrable on `ball y (φ.rOut + r)` and has the sub-mean-value
property on balls of radius `r` at almost every point of `ball y φ.rOut`, then the mollification
`φ.normed μ ⋆ u` has it at `y`, on the ball of radius `r`. -/
theorem normed_convolution_le_setAverage_ball (φ : ContDiffBump (0 : E)) {y : E} {r : ℝ}
    (hr : 0 < r) (hu : IntegrableOn u (ball y (φ.rOut + r)) μ)
    (hsub : ∀ᵐ x ∂μ, x ∈ ball y φ.rOut → u x ≤ ⨍ z in ball x r, u z ∂μ) :
    (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) y ≤
      ⨍ z in ball y r, (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) z ∂μ := by
  set K := ball y (φ.rOut + r)
  set f := K.indicator u
  have hf : Integrable f μ := hu.integrable_indicator measurableSet_ball
  have hfK {w : E} (hw : w ∈ K) : f w = u w := indicator_of_mem hw u
  -- Both sides only read `u` on `K`, where it agrees with `f`.
  have hfu {x : E} (hx : ball x φ.rOut ⊆ K) :
      (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x = (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x :=
    φ.normed_convolution_eq_of_eqOn fun w hw ↦ (hfK (hx hw)).symm
  have hKz : ∀ z ∈ ball y r, ball z φ.rOut ⊆ K := fun z hz w hw ↦ by
    rw [mem_ball] at hz hw ⊢
    linarith [dist_triangle w z y]
  rw [hfu (ball_subset_ball (le_add_of_nonneg_right hr.le)),
    setAverage_congr_fun measurableSet_ball (ae_of_all _ fun z hz ↦ hfu (hKz z hz))]
  -- Fubini: the average of `φ.normed μ ⋆ f` over `ball y r` is the `φ.normed μ`-weighted
  -- integral of the averages of `f` over the balls `ball (y - t) r`, all of the same measure.
  have hball (x : E) : μ.real (ball x r) = μ.real (ball (0 : E) r) :=
    Measure.addHaar_real_ball_center μ x r
  have havg (t : E) : φ.normed μ t * ⨍ z in ball (y - t) r, f z ∂μ =
      (μ.real (ball (0 : E) r))⁻¹ * (φ.normed μ t * ∫ z in ball (y - t) r, f z ∂μ) := by
    rw [setAverage_eq, hball, smul_eq_mul]
    ring
  -- Integrability of both sides, and the pointwise comparison.
  have hA : Integrable (fun t ↦ φ.normed μ t * f (y - t)) μ := by
    have : μ.IsNegInvariant := Measure.isNegInvariant_of_isAddRightInvariant μ
    have h := ((φ.hasCompactSupport_normed (μ := μ)).convolutionExists_left (lsmul ℝ ℝ)
      φ.continuous_normed hf.locallyIntegrable) y
    simpa only [ConvolutionExistsAt, lsmul_apply, smul_eq_mul] using h
  have hB : Integrable (fun t ↦ φ.normed μ t * ⨍ z in ball (y - t) r, f z ∂μ) μ := by
    simp only [havg]
    exact (integrable_mul_setIntegral_ball_sub φ.integrable_normed hf y r).const_mul _
  have hae : ∀ᵐ t ∂μ, φ.normed μ t * f (y - t) ≤
      φ.normed μ t * ⨍ z in ball (y - t) r, f z ∂μ := by
    filter_upwards [(quasiMeasurePreserving_sub_left μ y).ae hsub] with t ht
    by_cases h0 : φ.normed μ t = 0
    · simp [h0]
    have hyt : y - t ∈ ball y φ.rOut := by
      have htb : t ∈ ball (0 : E) φ.rOut := φ.support_normed_eq (μ := μ) ▸ h0
      simpa [mem_ball, dist_eq_norm] using htb
    have hsubK : ball (y - t) r ⊆ K := fun w hw ↦ by
      rw [mem_ball] at hw hyt ⊢
      linarith [dist_triangle w (y - t) y]
    refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
    rw [hfK (ball_subset_ball (le_add_of_nonneg_right hr.le) hyt),
      setAverage_congr_fun measurableSet_ball (ae_of_all _ fun z hz ↦ hfK (hsubK hz))]
    exact ht hyt
  rw [setAverage_eq, hball, smul_eq_mul,
    setIntegral_ball_convolution_eq_integral_mul_setIntegral_ball φ.integrable_normed hf,
    ← integral_const_mul, convolution_lsmul]
  simp only [smul_eq_mul, ← havg]
  exact integral_mono_ae hA hB hae

/-- **The mollification of a function with the sub-mean-value property has nonnegative
Laplacian.** Let `u` be locally integrable on the open set `U`, with the sub-mean-value property at
almost every point of `U` on every ball whose closure lies in `U`. Then the Laplacian of
`φ.normed μ ⋆ u` is nonnegative at every point `y` with `closedBall y φ.rOut ⊆ U`, where the
mollification is smooth by `ContDiffBump.contDiffAt_normed_convolution`. -/
theorem laplacian_normed_convolution_nonneg (φ : ContDiffBump (0 : E)) (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U μ)
    (hsub : ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U → u x ≤ ⨍ z in ball x r, u z ∂μ)
    {y : E} (hy : closedBall y φ.rOut ⊆ U) :
    0 ≤ Δ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) y := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall y φ.rOut).exists_cthickening_subset_open hU hy
  rw [cthickening_closedBall hδ.le φ.rOut_pos.le] at hδU
  refine TauCeti.laplacian_nonneg_of_frequently_le_setAverage (μ := μ) (ball_mem_nhds y hδ)
    (fun z hz ↦ (φ.contDiffAt_normed_convolution hU hu fun w hw ↦ hδU ?_).contDiffWithinAt) ?_
  · rw [mem_ball] at hz
    rw [mem_closedBall] at hw ⊢
    linarith [dist_triangle w z y]
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  -- Every ball of radius `r` about a point of `ball y φ.rOut` has its closure in `U`.
  have hrU {x : E} (hx : x ∈ ball y φ.rOut) : closedBall x r ⊆ U := fun w hw ↦ hδU <| by
    rw [mem_ball] at hx
    rw [mem_closedBall] at hw ⊢
    linarith [dist_triangle w x y, hr.2]
  refine φ.normed_convolution_le_setAverage_ball hr.1
    ((hu.integrableOn_compact_subset (fun w hw ↦ hδU ?_) (isCompact_closedBall y
      (φ.rOut + r))).mono_set ball_subset_closedBall) ?_
  · rw [mem_closedBall] at hw ⊢
    linarith [hr.2]
  filter_upwards [hsub] with x hx hxy
  exact hx (hrU hxy (mem_closedBall_self hr.1.le)) r hr.1 (hrU hxy)

end ContDiffBump

namespace TauCeti

/-- **The ball means of a function with the sub-mean-value property increase with the radius.**
Let `u` be locally integrable on the open set `U`, with `u x ≤ ⨍ z in ball x r, u z ∂μ` at almost
every `x ∈ U` for every ball with `closedBall x r ⊆ U`. Then for every centre `y` and radii
`0 < r ≤ R` with `closedBall y R ⊆ U`, the average of `u` over `ball y r` is at most its average
over `ball y R`. -/
theorem setAverage_ball_le_setAverage_ball_of_ae_le_setAverage_ball (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U μ)
    (hsub : ∀ᵐ x ∂μ, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U → u x ≤ ⨍ z in ball x r, u z ∂μ)
    {y : E} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : closedBall y R ⊆ U) :
    ⨍ z in ball y r, u z ∂μ ≤ ⨍ z in ball y R, u z ∂μ := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall y R).exists_cthickening_subset_open hU hR
  rw [cthickening_closedBall hδ.le (hr.le.trans hrR)] at hδU
  set f := (closedBall y (δ + R)).indicator u
  have hf : Integrable f μ :=
    (hu.integrableOn_compact_subset hδU (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  -- Bumps of outer radius at most `δ`, shrinking to `0`.
  set φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hδ
  -- On `closedBall y R` the mollifications of `u` only read `u` on `closedBall y (δ + R) ⊆ U`,
  -- where it agrees with `f`; there they are smooth with nonnegative Laplacian.
  have hK {n : ℕ} {z : E} (hz : z ∈ closedBall y R) :
      closedBall z (φ n).rOut ⊆ closedBall y (δ + R) := fun w hw ↦ by
    rw [mem_closedBall] at hz hw ⊢
    linarith [dist_triangle w z y, ContDiffBump.rOut_shrinking_le (c := (0 : E)) hδ n]
  have hfu {n : ℕ} {z : E} (hz : z ∈ closedBall y R) :
      ((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] u) z = ((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] f) z :=
    (φ n).normed_convolution_eq_of_eqOn fun w hw ↦
      (indicator_of_mem (hK hz (ball_subset_closedBall hw)) u).symm
  have hmono (n : ℕ) : ⨍ z in ball y r, ((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] u) z ∂μ ≤
      ⨍ z in ball y R, ((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] u) z ∂μ := by
    have hC (z : E) (hz : z ∈ closedBall y R) :
        ContDiffAt ℝ 2 ((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] u) z :=
      (φ n).contDiffAt_normed_convolution hU hu ((hK hz).trans hδU)
    exact setAverage_ball_le_setAverage_ball_of_laplacian_nonneg
      (fun z hz ↦ (hC z (ball_subset_closedBall hz)).contDiffWithinAt)
      (fun z hz ↦ (hC z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (φ n).laplacian_normed_convolution_nonneg hU hu hsub
        ((hK (ball_subset_closedBall hz)).trans hδU)) hr hrR
  -- The mollifications converge to `f` in `L¹`, so their ball averages converge to those of `u`.
  have hlim {t : ℝ} (htR : t ≤ R) : Tendsto (fun n ↦ ⨍ z in ball y t,
      ((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] u) z ∂μ) atTop (𝓝 (⨍ z in ball y t, u z ∂μ)) := by
    have hL1 := tendsto_setIntegral_of_L1' f
      (Eventually.of_forall fun n ↦ (φ n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hf)
      (tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top
        (ContDiffBump.tendsto_rOut_shrinking hδ) (memLp_one_iff_integrable.2 hf)) (ball y t)
    have hyt : ball y t ⊆ closedBall y R := ball_subset_closedBall.trans
      (closedBall_subset_closedBall htR)
    rw [setIntegral_congr_fun measurableSet_ball fun z hz ↦ indicator_of_mem
      (closedBall_subset_closedBall (by linarith) (hyt hz)) u] at hL1
    simp only [setAverage_eq, smul_eq_mul]
    refine (hL1.const_mul (μ.real (ball y t))⁻¹).congr fun n ↦ ?_
    rw [setIntegral_congr_fun measurableSet_ball fun z hz ↦ hfu (hyt hz)]
  exact le_of_tendsto_of_tendsto' (hlim hrR) (hlim le_rfl) hmono

end TauCeti
