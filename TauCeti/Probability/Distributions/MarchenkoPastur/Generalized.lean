/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MarchenkoPastur.FreeMulConv
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import TauCeti.Analysis.Complex.OneAddOfRealMul.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.MeasureTheory.Integral.OneAddOfRealMul
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# The generalized Marchenko–Pastur law

For a probability measure `ν` on `[0, ∞)` and `y > 0`, the *generalized Marchenko–Pastur law* is the
probability measure `μ` whose companion transform `s(z) = y m_μ(z) - (1 - y) z⁻¹` solves
Silverstein's equation

`z = -s⁻¹ + y ∫ t / (1 + t s) dν(t)`

at every `z` in the upper half-plane. It is the limiting spectral law of the sample covariance
matrices `T^{1/2} X Xᴴ T^{1/2} / n` when the population covariances `T` have limiting spectral law
`ν` and the dimension ratio tends to `y`. This file constructs it for every `ν` on `[0, ∞)`, without
moment assumptions, and proves that it depends continuously on `ν` and `y`.

The equation is used in the form `y ∫ (1 + t s)⁻¹ dν(t) = y - 1 - z s`. For `Im s ≥ 0` the two forms
are equivalent, and a point `s` of the closed half-plane which satisfies the second one is
automatically in the open half-plane. For `t ≥ 0` the kernel `(1 + t s)⁻¹` is bounded by
`|z| / Im z` on the closed region `0 ≤ Im (z s)`, which contains all solutions, and there its
integral is jointly continuous in `s` and `ν`. So cluster points of approximate solutions are
solutions, and uniqueness gives convergence. This compactness argument proves

* existence of a solution for every `ν` on `[0, ∞)`, by approximation with laws supported on
  `[1 / k, k]`, which have finite second moment;
* stability: approximate solutions for `νₙ → ν` and `yₙ → y` converge to the solution for `ν`, `y`.

For the approximating laws the generalized Marchenko–Pastur law is the free multiplicative
convolution `MP_y ⊠ ν`. The solutions satisfy `z s(z) → -1` along the imaginary axis, so these laws
are tight, and their limit is the law of `ν`.

## Main definitions

* `TauCeti.Probability.generalizedMarchenkoPastur y ν`: the generalized Marchenko–Pastur law.

## Main results

* `TauCeti.Probability.isSilversteinSolution_iff_mul_integral_inv_one_add`: the equivalent form
  of Silverstein's equation, for `Im s ≥ 0`.
* `TauCeti.Probability.IsSilversteinSolution.tendsto_of_tendsto_zero`: stability of the solution
  under weak convergence of `ν`, convergence of `y` and vanishing errors.
* `TauCeti.Probability.existsUnique_isSilversteinSolution_of_ae_nonneg`: existence and uniqueness
  of the solution for every probability measure on `[0, ∞)`.
* `TauCeti.Probability.isSilversteinSolution_generalizedMarchenkoPastur`: the companion transform
  of the generalized Marchenko–Pastur law solves Silverstein's equation, and
  `TauCeti.Probability.eq_generalizedMarchenkoPastur` characterizes the law by this property.
* `TauCeti.Probability.tendsto_generalizedMarchenkoPastur`: weak continuity in `y > 0` and `ν`.
* `TauCeti.Probability.generalizedMarchenkoPastur_eq_freeMulConv`: for compactly supported `ν` of
  nonzero mean, the law is `MP_y ⊠ ν`; for `ν = δ₁` it is `MP_y`.
* `TauCeti.Probability.measureReal_singleton_zero_generalizedMarchenkoPastur`: the mass of the law
  at zero is `max (ν {0}) (1 - y⁻¹)`.

## References

* J. W. Silverstein, Z. D. Bai, *On the empirical distribution of eigenvalues of a class of large
  dimensional random matrices*, J. Multivariate Anal. 54 (1995), 175–192.
* Z. D. Bai, *Methodologies in spectral analysis of large dimensional random matrices, a review*,
  Statistica Sinica 9 (1999), 611–677, §3.1.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace TauCeti.Probability

variable {ν : Measure ℝ} {y : ℝ≥0} {z s : ℂ}

/-! ### An equivalent form of the equation -/

/-- For `Im s > 0`, `(1 + t s)⁻¹` integrates to `1 - s ∫ t / (1 + t s) dν` against a probability
measure `ν`. -/
private lemma integral_inv_one_add_eq [IsProbabilityMeasure ν] (hs : 0 < s.im) :
    ∫ t, (1 + (t : ℂ) * s)⁻¹ ∂ν = 1 - s * ∫ t, (t : ℂ) / (1 + t * s) ∂ν := by
  have h (t : ℝ) : (1 + (t : ℂ) * s)⁻¹ = 1 - s * ((t : ℂ) / (1 + t * s)) := by
    have := slitPlane_ne_zero (TauCeti.one_add_ofReal_mul_mem_slitPlane hs.ne' t)
    field_simp
    ring
  simp_rw [h]
  rw [integral_sub (integrable_const _)
    ((integrable_ofReal_div_one_add_ofReal_mul hs.ne').const_mul _), integral_const_mul]
  simp

/-- On the closed upper half-plane, Silverstein's equation is equivalent to
`y ∫ (1 + t s)⁻¹ dν(t) = y - 1 - z s`. In particular this equation has no real solutions `s` when
`Im z ≠ 0`. -/
theorem isSilversteinSolution_iff_mul_integral_inv_one_add [IsProbabilityMeasure ν]
    (hz : 0 < z.im) (hs : 0 ≤ s.im) :
    IsSilversteinSolution ν y z s ↔ (y : ℂ) * ∫ t, (1 + (t : ℂ) * s)⁻¹ ∂ν = y - 1 - z * s := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [integral_inv_one_add_eq h.im_pos]
    linear_combination s * h.eq_neg_inv_add_mul_integral - mul_inv_cancel₀ h.ne_zero
  · have hs' : 0 < s.im := by
      refine hs.lt_of_ne' fun hs0 ↦ ?_
      -- For real `s` the left side is real, so `Im (z s) = 0`, hence `s = 0` and `y = y - 1`.
      obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = s := ⟨s.re, Complex.ext rfl (by simp [hs0])⟩
      have hreal : ∫ t, (1 + (t : ℂ) * r)⁻¹ ∂ν = ((∫ t, (1 + t * r)⁻¹ ∂ν : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        simp
      rw [hreal] at h
      have him := congrArg Complex.im h
      have hr : r = 0 := by simpa [hz.ne'] using him
      simp [hr, eq_sub_iff_add_eq] at h
    refine ⟨hs', ?_⟩
    have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs'
    rw [integral_inv_one_add_eq hs'] at h
    apply mul_left_cancel₀ hs0
    linear_combination h + mul_inv_cancel₀ hs0

/-- If `ν` lives on `[0, ∞)`, then every solution `s` of Silverstein's equation at `z` satisfies
`0 ≤ Im (z s)`. -/
theorem IsSilversteinSolution.im_mul_nonneg [IsProbabilityMeasure ν]
    (h : IsSilversteinSolution ν y z s) (hν : ∀ᵐ t ∂ν, 0 ≤ t) : 0 ≤ (z * s).im := by
  have hint := integrable_ofReal_div_one_add_ofReal_mul (ν := ν) h.im_pos.ne'
  have hzs : z * s = -1 + y * ∫ t, s * ((t : ℂ) / (1 + t * s)) ∂ν := by
    rw [integral_const_mul]
    linear_combination s * h.eq_neg_inv_add_mul_integral - mul_inv_cancel₀ h.ne_zero
  have him := integral_im (hint.const_mul s)
  simp only [RCLike.im_eq_complex_im] at him
  rw [hzs, add_im, neg_im, one_im, neg_zero, zero_add, im_ofReal_mul, ← him]
  refine mul_nonneg y.coe_nonneg (integral_nonneg_of_ae ?_)
  filter_upwards [hν] with t ht
  -- `s t / (1 + t s) = 1 - (1 + t s)⁻¹` has imaginary part `t Im s / |1 + t s|²`.
  have hne := slitPlane_ne_zero (TauCeti.one_add_ofReal_mul_mem_slitPlane h.im_pos.ne' t)
  have he : s * ((t : ℂ) / (1 + t * s)) = 1 - (1 + (t : ℂ) * s)⁻¹ := by
    rw [mul_div_assoc', div_eq_iff hne, sub_mul, inv_mul_cancel₀ hne]
    ring
  rw [he]
  simp only [Pi.zero_apply, sub_im, one_im, inv_im, zero_sub, add_im, im_ofReal_mul, zero_add,
    neg_div, neg_neg]
  exact div_nonneg (mul_nonneg ht h.im_pos.le) (normSq_nonneg _)

/-! ### Joint continuity of the kernel integral -/

section Kernel

variable {ι : Type*} {l : Filter ι}

/-- A weak limit of probability measures on `[0, ∞)` lives on `[0, ∞)`. -/
private lemma ae_nonneg_of_tendsto [l.NeBot] {νs : ι → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (hν : Tendsto νs l (𝓝 ν))
    (hνs₀ : ∀ᶠ i in l, ∀ᵐ t ∂(νs i : Measure ℝ), 0 ≤ t) : ∀ᵐ t ∂(ν : Measure ℝ), 0 ≤ t :=
  ProbabilityMeasure.measure_compl_eq_zero_of_tendsto (K := Ici 0) isClosed_Ici hνs₀ hν

/-- For `0 ≤ Im (z s)` with `Im z > 0`, the integral of `(1 + t s)⁻¹` is weakly continuous on the
probability measures supported on `[0, ∞)`. -/
theorem tendsto_integral_inv_one_add_ofReal_mul_const {νs : ι → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (hν : Tendsto νs l (𝓝 ν)) (hz : 0 < z.im)
    (hs : 0 ≤ (z * s).im) (hνs₀ : ∀ᶠ i in l, ∀ᵐ t ∂(νs i : Measure ℝ), 0 ≤ t) :
    Tendsto (fun i ↦ ∫ t, (1 + (t : ℂ) * s)⁻¹ ∂(νs i : Measure ℝ)) l
      (𝓝 (∫ t, (1 + (t : ℂ) * s)⁻¹ ∂(ν : Measure ℝ))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hν₀ := ae_nonneg_of_tendsto hν hνs₀
  -- The kernel agrees on `[0, ∞)` with a bounded continuous function on `ℝ`.
  let f : ℝ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ (1 + ((max t 0 : ℝ) : ℂ) * s)⁻¹)
    (Continuous.inv₀ (by fun_prop) fun t ↦
      one_add_ofReal_mul_ne_zero hz hs (le_max_right t 0)) (‖z‖ / z.im)
    fun t ↦ norm_inv_one_add_ofReal_mul_le hz hs (le_max_right t 0)
  have hf {ρ : ProbabilityMeasure ℝ} (hρ : ∀ᵐ t ∂(ρ : Measure ℝ), 0 ≤ t) :
      ∫ t, f t ∂(ρ : Measure ℝ) = ∫ t, (1 + (t : ℂ) * s)⁻¹ ∂(ρ : Measure ℝ) :=
    integral_congr_ae (hρ.mono fun t ht ↦ by simp [f, max_eq_left ht])
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hν f
  rw [hf hν₀] at h
  exact h.congr' (hνs₀.mono fun i hi ↦ hf hi)

/-- The function `min 1 (δ t⁺)` as a bounded continuous function. -/
private def cutoff (δ : ℝ≥0) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ min 1 (δ * max t 0)) (by fun_prop) 1
    fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact min_le_left _ _

private lemma cutoff_apply (δ : ℝ≥0) (t : ℝ) : cutoff δ t = min 1 (δ * max t 0) := (rfl)

/-- The integral of `min 1 (δ t⁺)` against a probability measure tends to zero as `δ → 0`. -/
private lemma tendsto_integral_cutoff (ν : ProbabilityMeasure ℝ) :
    Tendsto (fun k : ℕ ↦ ∫ t, cutoff (k + 1 : ℝ≥0)⁻¹ t ∂(ν : Measure ℝ)) atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := (ν : Measure ℝ))]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun k ↦ (cutoff _).continuous.aestronglyMeasurable) (integrable_const _)
    (fun k ↦ .of_forall fun t ↦ ?_) (.of_forall fun t ↦ ?_)
  · rw [cutoff_apply, Real.norm_of_nonneg (by positivity)]
    exact min_le_left _ _
  · simp only [cutoff_apply]
    have h : Tendsto (fun k : ℕ ↦ min 1 (((k + 1 : ℝ≥0)⁻¹ : ℝ≥0) * max t 0)) atTop
        (𝓝 (min 1 (0 * max t 0))) := by
      refine tendsto_const_nhds.min (Tendsto.mul_const _ ?_)
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using h

/-- **Joint continuity of the kernel integral.** Let `Im z > 0`. If `νᵢ → ν` weakly, all measures
being supported on `[0, ∞)`, and `sᵢ → s` within the region `0 ≤ Im (z s)`, then
`∫ (1 + t sᵢ)⁻¹ dνᵢ → ∫ (1 + t s)⁻¹ dν`. -/
theorem tendsto_integral_inv_one_add_ofReal_mul {νs : ι → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} {ss : ι → ℂ} (hν : Tendsto νs l (𝓝 ν)) (hs : Tendsto ss l (𝓝 s))
    (hz : 0 < z.im) (hss₀ : ∀ᶠ i in l, 0 ≤ (z * ss i).im)
    (hνs₀ : ∀ᶠ i in l, ∀ᵐ t ∂(νs i : Measure ℝ), 0 ≤ t) :
    Tendsto (fun i ↦ ∫ t, (1 + (t : ℂ) * ss i)⁻¹ ∂(νs i : Measure ℝ)) l
      (𝓝 (∫ t, (1 + (t : ℂ) * s)⁻¹ ∂(ν : Measure ℝ))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hs₀ : 0 ≤ (z * s).im :=
    ge_of_tendsto (((continuous_im.comp (continuous_const_mul z)).tendsto s).comp hs) hss₀
  set c := ‖z‖ / z.im
  have hc : 0 ≤ c := by positivity
  have hint {w : ℂ} (hw : 0 ≤ (z * w).im) {ρ : ProbabilityMeasure ℝ}
      (hρ : ∀ᵐ t ∂(ρ : Measure ℝ), 0 ≤ t) :
      Integrable (fun t : ℝ ↦ (1 + (t : ℂ) * w)⁻¹) (ρ : Measure ℝ) :=
    .of_bound (by fun_prop : Measurable fun t : ℝ ↦ (1 + (t : ℂ) * w)⁻¹).aestronglyMeasurable c
      (hρ.mono fun t ht ↦ norm_inv_one_add_ofReal_mul_le hz hw ht)
  -- It suffices to change `sᵢ` into `s` in the integral against `νᵢ`.
  refine (tendsto_integral_inv_one_add_ofReal_mul_const hν hz hs₀ hνs₀).congr_dist ?_
  -- The difference is at most `(2 c + c²) min 1 (δ t)` as soon as `|sᵢ - s| ≤ δ`.
  have hbound (δ : ℝ≥0) (hδ : 0 < δ) : ∀ᶠ i in l,
      dist (∫ t, (1 + (t : ℂ) * s)⁻¹ ∂(νs i : Measure ℝ))
        (∫ t, (1 + (t : ℂ) * ss i)⁻¹ ∂(νs i : Measure ℝ)) ≤
          (2 * c + c ^ 2) * ∫ t, cutoff δ t ∂(νs i : Measure ℝ) := by
    filter_upwards [hss₀, hνs₀, Metric.tendsto_nhds.1 hs δ hδ] with i hi hνi hδi
    rw [dist_eq_norm, ← integral_sub (hint hs₀ hνi) (hint hi hνi), ← integral_const_mul]
    refine norm_integral_le_of_norm_le (((cutoff δ).integrable _).const_mul _) ?_
    filter_upwards [hνi] with t ht
    rw [cutoff_apply, max_eq_left ht, mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · have := norm_sub_le (1 + (t : ℂ) * s)⁻¹ (1 + (t : ℂ) * ss i)⁻¹
      have h₁ := norm_inv_one_add_ofReal_mul_le hz hs₀ ht
      have h₂ := norm_inv_one_add_ofReal_mul_le hz hi ht
      nlinarith [sq_nonneg c]
    · refine (norm_inv_one_add_ofReal_mul_sub_le hz hs₀ hi ht).trans ?_
      have hd : t * ‖s - ss i‖ ≤ δ * t := by
        rw [mul_comm, norm_sub_rev, ← dist_eq_norm]
        gcongr
      nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg c),
        mul_nonneg hc (mul_nonneg δ.coe_nonneg ht)]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hlim : Tendsto (fun k : ℕ ↦ (2 * c + c ^ 2) *
      ∫ t, cutoff (k + 1 : ℝ≥0)⁻¹ t ∂(ν : Measure ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_integral_cutoff ν).const_mul (2 * c + c ^ 2)
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hε).exists
  have hk' := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν
    (cutoff (k + 1 : ℝ≥0)⁻¹)).const_mul (2 * c + c ^ 2)).eventually_lt_const hk
  filter_upwards [hbound (k + 1 : ℝ≥0)⁻¹ (by positivity), hk'] with i h₁ h₂
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact h₁.trans_lt h₂

end Kernel

/-! ### Stability and existence of solutions -/

section Stability

variable {ι : Type*} {l : Filter ι} {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
  {ys : ι → ℝ≥0} {ss : ι → ℂ}

/-- Cluster points of approximate solutions of Silverstein's equation are solutions. -/
private lemma isSilversteinSolution_of_mapClusterPt (hz : 0 < z.im) (hν : Tendsto νs l (𝓝 ν))
    (hy : Tendsto ys l (𝓝 y)) (hνs₀ : ∀ᶠ i in l, ∀ᵐ t ∂(νs i : Measure ℝ), 0 ≤ t)
    (hss : ∀ᶠ i in l, 0 ≤ (ss i).im) (hzss : ∀ᶠ i in l, 0 ≤ (z * ss i).im)
    (herr : Tendsto (fun i ↦ (ys i : ℂ) * ∫ t, (1 + (t : ℂ) * ss i)⁻¹ ∂(νs i : Measure ℝ) -
      (ys i - 1 - z * ss i)) l (𝓝 0)) (hs : MapClusterPt s l ss) :
    IsSilversteinSolution (ν : Measure ℝ) y z s := by
  obtain ⟨U, hU, hsU⟩ := mapClusterPt_iff_ultrafilter.1 hs
  have hs₀ : 0 ≤ s.im :=
    ge_of_tendsto ((continuous_im.tendsto s).comp hsU) (hU hss)
  refine (isSilversteinSolution_iff_mul_integral_inv_one_add hz hs₀).2 (sub_eq_zero.1 ?_)
  have hyU : Tendsto (fun i ↦ ((ys i : ℝ) : ℂ)) U (𝓝 ((y : ℝ) : ℂ)) :=
    ((continuous_ofReal.comp NNReal.continuous_coe).tendsto y).comp (hy.mono_left hU)
  refine tendsto_nhds_unique (((hyU.mul (tendsto_integral_inv_one_add_ofReal_mul
    (hν.mono_left hU) hsU hz (hU hzss) (hU hνs₀))).sub
      ((hyU.sub_const 1).sub (hsU.const_mul z)))) (herr.mono_left hU)

/-- Approximate solutions of Silverstein's equation are eventually bounded. -/
private lemma exists_eventually_mem_closedBall (hz : 0 < z.im) (hy : Tendsto ys l (𝓝 y))
    (hνs₀ : ∀ᶠ i in l, ∀ᵐ t ∂(νs i : Measure ℝ), 0 ≤ t) (hzss : ∀ᶠ i in l, 0 ≤ (z * ss i).im)
    (herr : Tendsto (fun i ↦ (ys i : ℂ) * ∫ t, (1 + (t : ℂ) * ss i)⁻¹ ∂(νs i : Measure ℝ) -
      (ys i - 1 - z * ss i)) l (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ i in l, ss i ∈ Metric.closedBall (0 : ℂ) C := by
  have hz0 : 0 < ‖z‖ := hz.trans_le (im_le_norm z)
  refine ⟨(1 + (y + 1) * (‖z‖ / z.im) + (y + 1) + 1) / ‖z‖, ?_⟩
  have hy' : ∀ᶠ i in l, (ys i : ℝ) < y + 1 :=
    ((NNReal.continuous_coe.tendsto y).comp hy).eventually_lt_const (lt_add_one _)
  have herr' := (tendsto_zero_iff_norm_tendsto_zero.1 herr).eventually_lt_const one_pos
  filter_upwards [hy', herr', hνs₀, hzss] with i h₁ h₂ h₃ h₄
  have hI : ‖∫ t, (1 + (t : ℂ) * ss i)⁻¹ ∂(νs i : Measure ℝ)‖ ≤ ‖z‖ / z.im := by
    simpa using norm_integral_le_of_norm_le_const
      (h₃.mono fun t ht ↦ norm_inv_one_add_ofReal_mul_le hz h₄ ht)
  set I := ∫ t, (1 + (t : ℂ) * ss i)⁻¹ ∂(νs i : Measure ℝ)
  rw [mem_closedBall_zero_iff, le_div_iff₀ hz0, mul_comm, ← norm_mul]
  have he : z * ss i = ((ys i : ℂ) * I - (ys i - 1 - z * ss i)) - ys i * I + ys i - 1 := by ring
  have hyn : ‖((ys i : ℝ) : ℂ)‖ = ys i := by simp
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add h₂.le ?_)) ?_)) (by simp))
  · rw [norm_mul, hyn]
    exact mul_le_mul h₁.le hI (norm_nonneg _) (by positivity)
  · rw [hyn]
    exact h₁.le

/-- **Stability of Silverstein's equation.** Let `Im z > 0`, let `νᵢ → ν` weakly, all of them
probability measures on `[0, ∞)`, and let `yᵢ → y`. If points `sᵢ` with `0 ≤ Im sᵢ` and
`0 ≤ Im (z sᵢ)` satisfy the equations `yᵢ ∫ (1 + t sᵢ)⁻¹ dνᵢ = yᵢ - 1 - z sᵢ` up to an error tending
to zero, then `sᵢ` tends to the solution `s` of Silverstein's equation for `ν` and `y`. -/
theorem IsSilversteinSolution.tendsto_of_tendsto_zero
    (hs : IsSilversteinSolution (ν : Measure ℝ) y z s) (hz : 0 < z.im) (hν : Tendsto νs l (𝓝 ν))
    (hy : Tendsto ys l (𝓝 y)) (hνs₀ : ∀ᶠ i in l, ∀ᵐ t ∂(νs i : Measure ℝ), 0 ≤ t)
    (hss : ∀ᶠ i in l, 0 ≤ (ss i).im) (hzss : ∀ᶠ i in l, 0 ≤ (z * ss i).im)
    (herr : Tendsto (fun i ↦ (ys i : ℂ) * ∫ t, (1 + (t : ℂ) * ss i)⁻¹ ∂(νs i : Measure ℝ) -
      (ys i - 1 - z * ss i)) l (𝓝 0)) :
    Tendsto ss l (𝓝 s) := by
  obtain ⟨C, hC⟩ := exists_eventually_mem_closedBall hz hy hνs₀ hzss herr
  exact (isCompact_closedBall (0 : ℂ) C).tendsto_nhds_of_unique_mapClusterPt hC fun w _ hw ↦
    (isSilversteinSolution_of_mapClusterPt hz hν hy hνs₀ hss hzss herr hw).unique hs hz

/-- The solutions of Silverstein's equation depend continuously on `ν` and `y`: if `νᵢ → ν` weakly,
all of them probability measures on `[0, ∞)`, and `yᵢ → y`, then the solutions at a fixed `z` in the
upper half-plane converge. -/
theorem IsSilversteinSolution.tendsto (hs : IsSilversteinSolution (ν : Measure ℝ) y z s)
    (hz : 0 < z.im) (hν : Tendsto νs l (𝓝 ν)) (hy : Tendsto ys l (𝓝 y))
    (hνs₀ : ∀ᶠ i in l, ∀ᵐ t ∂(νs i : Measure ℝ), 0 ≤ t)
    (hss : ∀ᶠ i in l, IsSilversteinSolution (νs i : Measure ℝ) (ys i) z (ss i)) :
    Tendsto ss l (𝓝 s) := by
  refine hs.tendsto_of_tendsto_zero hz hν hy hνs₀ (hss.mono fun i hi ↦ hi.im_pos.le) ?_
    (tendsto_const_nhds.congr' (hss.mono fun i hi ↦ ?_))
  · filter_upwards [hss, hνs₀] with i hi hνi using hi.im_mul_nonneg hνi
  · exact (sub_eq_zero.2
      ((isSilversteinSolution_iff_mul_integral_inv_one_add hz hi.im_pos.le).1 hi)).symm

end Stability

section Existence

/-- The law of `max (k + 1)⁻¹ (min t (k + 1))` under `ν`: an approximation of a law on `[0, ∞)` by
laws on compact intervals of `(0, ∞)`. -/
private def clampLaw (ν : ProbabilityMeasure ℝ) (k : ℕ) : ProbabilityMeasure ℝ :=
  ν.map (fun t ↦ max (k + 1 : ℝ)⁻¹ (min t (k + 1)))

private lemma inv_le_add_one (k : ℕ) : (k + 1 : ℝ)⁻¹ ≤ k + 1 :=
  (inv_le_one_of_one_le₀ (by linarith [k.cast_nonneg (α := ℝ)])).trans
    (by linarith [k.cast_nonneg (α := ℝ)])

private lemma ae_mem_Icc_clampLaw (ν : ProbabilityMeasure ℝ) (k : ℕ) :
    ∀ᵐ t ∂(clampLaw ν k : Measure ℝ), t ∈ Icc (k + 1 : ℝ)⁻¹ (k + 1) := by
  rw [clampLaw, ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff (by fun_prop) measurableSet_Icc).2 (.of_forall fun t ↦
    ⟨le_max_left _ _, max_le (inv_le_add_one k) (min_le_right _ _)⟩)

private lemma ae_nonneg_clampLaw (ν : ProbabilityMeasure ℝ) (k : ℕ) :
    ∀ᵐ t ∂(clampLaw ν k : Measure ℝ), 0 ≤ t :=
  (ae_mem_Icc_clampLaw ν k).mono fun _ ht ↦ (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ)⁻¹).trans ht.1

private lemma tendsto_clampLaw {ν : ProbabilityMeasure ℝ} (hν : ∀ᵐ t ∂(ν : Measure ℝ), 0 ≤ t) :
    Tendsto (clampLaw ν) atTop (𝓝 ν) := by
  have hid : (Measure.map id (ν : Measure ℝ)).toProbabilityMeasure = ν :=
    ProbabilityMeasure.toMeasure_injective (by simp)
  have h := (tendstoInDistribution_of_ae_tendsto (l := atTop) (Z := id)
    (X := fun (k : ℕ) t ↦ max (k + 1 : ℝ)⁻¹ (min t (k + 1))) (fun k ↦ by fun_prop)
    aemeasurable_id (hν.mono fun t ht ↦ ?_)).tendsto
  · rwa [hid] at h
  have h₁ : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h₂ : Tendsto (fun k : ℕ ↦ min t (k + 1 : ℝ)) atTop (𝓝 t) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop ⌈t⌉₊).mono fun k hk ↦
      (min_eq_left ((Nat.ceil_le.1 hk).trans (by linarith))).symm
  simpa [max_eq_right ht] using h₁.max h₂

private lemma isCompact_support_clampLaw (ν : ProbabilityMeasure ℝ) (k : ℕ) :
    IsCompact (clampLaw ν k : Measure ℝ).support :=
  isCompact_Icc.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed isClosed_Icc (ae_mem_Icc_clampLaw ν k))

private lemma integral_clampLaw_ne_zero (ν : ProbabilityMeasure ℝ) (k : ℕ) :
    ∫ t, t ∂(clampLaw ν k : Measure ℝ) ≠ 0 := by
  have hint : Integrable (fun t : ℝ ↦ t) (clampLaw ν k : Measure ℝ) :=
    .of_bound measurable_id.aestronglyMeasurable (k + 1 : ℝ) <|
      (ae_mem_Icc_clampLaw ν k).mono fun t ht ↦ by
        rw [Real.norm_of_nonneg ((by positivity : (0 : ℝ) ≤ (k + 1 : ℝ)⁻¹).trans ht.1)]
        exact ht.2
  have h := integral_mono_ae (integrable_const ((k + 1 : ℝ)⁻¹)) hint
    ((ae_mem_Icc_clampLaw ν k).mono fun t ht ↦ ht.1)
  rw [integral_const, probReal_univ, one_smul] at h
  exact ((by positivity : (0 : ℝ) < (k + 1 : ℝ)⁻¹).trans_le h).ne'

/-- **Solvability of Silverstein's equation on `[0, ∞)`.** For every probability measure `ν` on
`[0, ∞)`, every `y ≥ 0` and every `z` in the upper half-plane, Silverstein's equation has exactly
one solution. No moment of `ν` need be finite. -/
theorem existsUnique_isSilversteinSolution_of_ae_nonneg [IsProbabilityMeasure ν]
    (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hz : 0 < z.im) : ∃! s, IsSilversteinSolution ν y z s := by
  let ρ : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  have hsol (k : ℕ) := isSilversteinSolution_marchenkoPastur_freeMulConv (y := y)
    (isCompact_support_clampLaw ρ k) (integral_clampLaw_ne_zero ρ k) hz
  have herr := (tendsto_const_nhds (f := atTop)).congr fun k ↦ (sub_eq_zero.2
    ((isSilversteinSolution_iff_mul_integral_inv_one_add hz (hsol k).im_pos.le).1 (hsol k))).symm
  have hzss := Eventually.of_forall (f := atTop) fun k ↦
    (hsol k).im_mul_nonneg (ae_nonneg_clampLaw ρ k)
  have h₀ := Eventually.of_forall (f := atTop) (ae_nonneg_clampLaw ρ)
  obtain ⟨C, hC⟩ := exists_eventually_mem_closedBall hz tendsto_const_nhds h₀ hzss herr
  obtain ⟨s, -, hs⟩ := (isCompact_closedBall (0 : ℂ) C).exists_mapClusterPt_of_frequently
    hC.frequently
  have hsν : IsSilversteinSolution ν y z s :=
    isSilversteinSolution_of_mapClusterPt (ν := ρ) hz (tendsto_clampLaw hν) tendsto_const_nhds h₀
      (.of_forall fun k ↦ (hsol k).im_pos.le) hzss herr hs
  exact ⟨s, hsν, fun _ h ↦ h.unique hsν hz⟩

end Existence

/-! ### The generalized Marchenko–Pastur law -/

/-- The *generalized Marchenko–Pastur law* with population spectral law `ν` and dimension ratio `y`:
the probability measure `μ` whose companion transform `y m_μ(z) - (1 - y) z⁻¹` solves Silverstein's
equation for `ν` and `y` at every `z` in the upper half-plane. For a probability measure `ν` on
`[0, ∞)` and `y > 0` there is exactly one such `μ`; otherwise the value has no meaning. -/
def generalizedMarchenkoPastur (y : ℝ≥0) (ν : Measure ℝ) : ProbabilityMeasure ℝ :=
  haveI : Nonempty (ProbabilityMeasure ℝ) := ⟨⟨Measure.dirac 0, inferInstance⟩⟩
  Classical.epsilon fun μ : ProbabilityMeasure ℝ ↦ ∀ z : ℂ, 0 < z.im →
    IsSilversteinSolution ν y z
      (y * resolventTransform (μ : Measure ℝ) z - (1 - (y : ℝ)) * z⁻¹)

/-- A probability measure is determined by its companion transform when `y ≠ 0`. -/
private lemma eq_of_companion_eq (hy : y ≠ 0) {μ₁ μ₂ : ProbabilityMeasure ℝ}
    (h : ∀ z : ℂ, 0 < z.im → (y : ℂ) * resolventTransform (μ₁ : Measure ℝ) z -
      (1 - (y : ℝ)) * z⁻¹ = y * resolventTransform (μ₂ : Measure ℝ) z - (1 - (y : ℝ)) * z⁻¹) :
    μ₁ = μ₂ :=
  ProbabilityMeasure.toMeasure_injective <| Measure.ext_of_resolventTransform fun z hz ↦
    mul_left_cancel₀ (by simpa using hy : ((y : ℝ) : ℂ) ≠ 0) (sub_left_injective (h z hz))

section Law

variable [IsProbabilityMeasure ν]

/-- The solutions `s(z)` of Silverstein's equation satisfy `z s(z) → -1` along the imaginary
axis. -/
private lemma tendsto_mul_I_mul_of_isSilversteinSolution (hν : ∀ᵐ t ∂ν, 0 ≤ t) {S : ℂ → ℂ}
    (hS : ∀ z : ℂ, 0 < z.im → IsSilversteinSolution ν y z (S z)) :
    Tendsto (fun T : ℝ ↦ T * I * S (T * I)) atTop (𝓝 (-1)) := by
  let ρ : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  have hIm {T : ℝ} : (T * I : ℂ).im = T := by simp
  have h0 : Tendsto (fun T : ℝ ↦ S (T * I)) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun T hT ↦ by
      simpa only [hIm] using (hS (T * I) (by rwa [hIm])).norm_le_inv_im (by rwa [hIm]))
      tendsto_inv_atTop_zero
  have hreg : ∀ᶠ T : ℝ in atTop, 0 ≤ (I * S (T * I)).im := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    have := (hS (T * I) (by rwa [hIm])).im_mul_nonneg hν
    rw [mul_assoc, im_ofReal_mul] at this
    exact nonneg_of_mul_nonneg_right this hT
  have hint := tendsto_integral_inv_one_add_ofReal_mul (νs := fun _ : ℝ ↦ ρ) (ν := ρ) (z := I)
    tendsto_const_nhds h0 (by simp) hreg (.of_forall fun _ ↦ hν)
  have hlim := (tendsto_const_nhds (x := ((y : ℝ) : ℂ) - 1)).sub
    (hint.const_mul ((y : ℝ) : ℂ))
  have hval : ((y : ℝ) : ℂ) - 1 - (y : ℝ) * ∫ t : ℝ, (1 + (t : ℂ) * 0)⁻¹ ∂(ρ : Measure ℝ) = -1 := by
    simp
  rw [hval] at hlim
  refine hlim.congr' ((eventually_gt_atTop 0).mono fun T hT ↦ ?_)
  have hsol := hS (T * I) (by rwa [hIm])
  have h := (isSilversteinSolution_iff_mul_integral_inv_one_add (by rwa [hIm])
    hsol.im_pos.le).1 hsol
  rw [show (ρ : Measure ℝ) = ν from rfl, h, sub_sub_cancel]

/-- The laws `MP_y ⊠ νₖ` of the approximations `νₖ` of `ν` converge to a probability measure on
`[0, ∞)` whose companion transform solves Silverstein's equation for `ν`. -/
private lemma exists_isSilversteinSolution_companion (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0) :
    ∃ μ : ProbabilityMeasure ℝ, (∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) ∧ ∀ z : ℂ, 0 < z.im →
      IsSilversteinSolution ν y z
        (y * resolventTransform (μ : Measure ℝ) z - (1 - (y : ℝ)) * z⁻¹) := by
  have hy' : ((y : ℝ) : ℂ) ≠ 0 := by simpa using hy
  let ρ : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  choose! S hS _ using fun (z : ℂ) (hz : 0 < z.im) ↦
    existsUnique_isSilversteinSolution_of_ae_nonneg (y := y) hν hz
  have hprob (k : ℕ) : IsProbabilityMeasure ((marchenkoPastur y).freeMulConv (clampLaw ρ k)) :=
    Measure.isProbabilityMeasure_freeMulConv (isCompact_support_marchenkoPastur y)
      (ae_nonneg_marchenkoPastur y) (isCompact_support_clampLaw ρ k)
  let μs (k : ℕ) : ProbabilityMeasure ℝ :=
    ⟨(marchenkoPastur y).freeMulConv (clampLaw ρ k), hprob k⟩
  -- The transforms of the approximating laws converge.
  let g (z : ℂ) : ℂ := (y : ℂ)⁻¹ * (S z + (1 - (y : ℝ)) * z⁻¹)
  have hconv {z : ℂ} (hz : 0 < z.im) :
      Tendsto (fun k ↦ resolventTransform (μs k : Measure ℝ) z) atTop (𝓝 (g z)) := by
    have h := (hS z hz).tendsto (ν := ρ) hz (tendsto_clampLaw hν) tendsto_const_nhds
      (.of_forall (ae_nonneg_clampLaw ρ)) (.of_forall fun k ↦
        isSilversteinSolution_marchenkoPastur_freeMulConv (y := y)
          (isCompact_support_clampLaw ρ k) (integral_clampLaw_ne_zero ρ k) hz)
    refine ((h.add_const ((1 - (y : ℝ)) * z⁻¹)).const_mul ((y : ℂ)⁻¹)).congr fun k ↦ ?_
    rw [sub_add_cancel, inv_mul_cancel_left₀ hy']
    rfl
  have hg : Tendsto (fun T : ℝ ↦ T * I * g (T * I)) atTop (𝓝 (-1)) := by
    have h := ((tendsto_mul_I_mul_of_isSilversteinSolution hν hS).add_const
      (1 - ((y : ℝ) : ℂ))).const_mul ((y : ℂ)⁻¹)
    have hval : ((y : ℝ) : ℂ)⁻¹ * (-1 + (1 - ((y : ℝ) : ℂ))) = -1 := by
      field_simp
      ring
    rw [hval] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun T hT ↦ ?_)
    have hT' : (T : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hT.ne') I_ne_zero
    simp only [g]
    linear_combination -(((y : ℝ) : ℂ)⁻¹ * (1 - ((y : ℝ) : ℂ))) * mul_inv_cancel₀ hT'
  have htight := isTightMeasureSet_range_of_tendsto_resolventTransform
    (μ := fun k ↦ (μs k : Measure ℝ)) hg fun T hT ↦ hconv (by simpa using hT)
  have hacc : I ∈ closure ({z : ℂ | 0 < z.im} \ {I}) :=
    mem_closure_ne_iff_frequently_within.mpr (eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_lt continuous_const continuous_im).mem_nhds (by simp))).frequently
  obtain ⟨μ, hμ, -⟩ :=
    ProbabilityMeasure.existsUnique_tendsto_of_isTightMeasureSet_of_tendsto_resolventTransform
      (μs := μs) (f := g) htight (by simp) hacc fun z hz ↦ hconv hz
  have h₀ (k : ℕ) : (μs k : Measure ℝ) (Ici 0)ᶜ = 0 :=
    Measure.ae_nonneg_freeMulConv (μ := marchenkoPastur y) (ae_nonneg_clampLaw ρ k)
  refine ⟨μ, ProbabilityMeasure.measure_compl_eq_zero_of_tendsto isClosed_Ici (.of_forall h₀) hμ,
    fun z hz ↦ ?_⟩
  have h := tendsto_nhds_unique (hconv hz)
    (ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hμ hz.ne')
  have hSz : (y : ℂ) * resolventTransform (μ : Measure ℝ) z - (1 - (y : ℝ)) * z⁻¹ = S z := by
    rw [← h, mul_inv_cancel_left₀ hy', add_sub_cancel_right]
  exact hSz ▸ hS z hz

/-- **The companion transform of the generalized Marchenko–Pastur law solves Silverstein's
equation.** For a probability measure `ν` on `[0, ∞)`, `y ≠ 0` and `Im z > 0`, the point
`y m_μ(z) - (1 - y) z⁻¹`, where `μ` is the generalized Marchenko–Pastur law, lies in the upper
half-plane and solves Silverstein's equation for `ν` and `y`. -/
theorem isSilversteinSolution_generalizedMarchenkoPastur (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (hz : 0 < z.im) :
    IsSilversteinSolution ν y z (y *
      resolventTransform (generalizedMarchenkoPastur y ν : Measure ℝ) z - (1 - (y : ℝ)) * z⁻¹) :=
  Classical.epsilon_spec (p := fun μ : ProbabilityMeasure ℝ ↦ ∀ z : ℂ, 0 < z.im →
    IsSilversteinSolution ν y z
      (y * resolventTransform (μ : Measure ℝ) z - (1 - (y : ℝ)) * z⁻¹))
    ((exists_isSilversteinSolution_companion hν hy).imp fun _ h ↦ h.2) z hz

/-- The generalized Marchenko–Pastur law is the only probability measure whose companion transform
solves Silverstein's equation at every point of the upper half-plane. -/
theorem eq_generalizedMarchenkoPastur (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    {μ : ProbabilityMeasure ℝ} (hμ : ∀ z : ℂ, 0 < z.im → IsSilversteinSolution ν y z
      (y * resolventTransform (μ : Measure ℝ) z - (1 - (y : ℝ)) * z⁻¹)) :
    μ = generalizedMarchenkoPastur y ν :=
  eq_of_companion_eq hy fun z hz ↦
    (hμ z hz).unique (isSilversteinSolution_generalizedMarchenkoPastur hν hy hz) hz

/-- The generalized Marchenko–Pastur law lives on `[0, ∞)`. -/
theorem ae_nonneg_generalizedMarchenkoPastur (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0) :
    ∀ᵐ x ∂(generalizedMarchenkoPastur y ν : Measure ℝ), 0 ≤ x := by
  obtain ⟨μ, hμ₀, hμ⟩ := exists_isSilversteinSolution_companion hν hy
  exact eq_generalizedMarchenkoPastur hν hy hμ ▸ hμ₀

/-- For compactly supported `ν` on `[0, ∞)` of nonzero mean, the generalized Marchenko–Pastur law is
the free multiplicative convolution `MP_y ⊠ ν`. -/
theorem generalizedMarchenkoPastur_eq_freeMulConv (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (hc : IsCompact ν.support) (hm : ∫ t, t ∂ν ≠ 0) :
    (generalizedMarchenkoPastur y ν : Measure ℝ) = (marchenkoPastur y).freeMulConv ν := by
  have hprob := Measure.isProbabilityMeasure_freeMulConv (isCompact_support_marchenkoPastur y)
    (ae_nonneg_marchenkoPastur y) hc
  exact (congrArg _ (eq_generalizedMarchenkoPastur (μ := ⟨_, hprob⟩) hν hy fun z hz ↦
    isSilversteinSolution_marchenkoPastur_freeMulConv hc hm hz)).symm

end Law

/-- For the identity population, `ν = δ₁`, the generalized Marchenko–Pastur law is `MP_y`. -/
@[simp]
theorem generalizedMarchenkoPastur_dirac_one (hy : y ≠ 0) :
    generalizedMarchenkoPastur y (Measure.dirac 1) = (marchenkoPastur y).toProbabilityMeasure := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [Measure.coe_toProbabilityMeasure, generalizedMarchenkoPastur_eq_freeMulConv (by simp) hy
    (Measure.isCompact_support_dirac 1) (by simp),
    Measure.freeMulConv_dirac_one _ (isCompact_support_marchenkoPastur y)
      (ae_nonneg_marchenkoPastur y)]

/-- For the zero population, `ν = δ₀`, the generalized Marchenko–Pastur law is `δ₀`. -/
@[simp]
theorem generalizedMarchenkoPastur_dirac_zero (hy : y ≠ 0) :
    generalizedMarchenkoPastur y (Measure.dirac 0) = (Measure.dirac 0).toProbabilityMeasure := by
  refine (eq_generalizedMarchenkoPastur (by simp) hy fun z hz ↦ ?_).symm
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h : (y : ℂ) * resolventTransform (Measure.dirac (0 : ℝ)) z - (1 - (y : ℝ)) * z⁻¹ =
      -z⁻¹ := by
    rw [resolventTransform_dirac, Complex.resolvent_real_eq_inv, ofReal_zero, zero_sub, inv_neg]
    ring
  rw [Measure.coe_toProbabilityMeasure, h]
  refine ⟨?_, by simp⟩
  rw [neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hz (normSq_pos.2 hz0)

/-- **Continuity of the generalized Marchenko–Pastur law.** If `νᵢ → ν` weakly, all of them
probability measures on `[0, ∞)`, and `yᵢ → y ≠ 0`, then the generalized Marchenko–Pastur laws
converge weakly. -/
theorem tendsto_generalizedMarchenkoPastur {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} {ys : ι → ℝ≥0}
    (hν : Tendsto νs l (𝓝 ν)) (hy : Tendsto ys l (𝓝 y)) (hy₀ : y ≠ 0)
    (hνs₀ : ∀ᶠ i in l, ∀ᵐ t ∂(νs i : Measure ℝ), 0 ≤ t) :
    Tendsto (fun i ↦ generalizedMarchenkoPastur (ys i) (νs i)) l
      (𝓝 (generalizedMarchenkoPastur y ν)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hν₀ := ae_nonneg_of_tendsto hν hνs₀
  refine ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform.2 fun z hz ↦ ?_
  have hys₀ : ∀ᶠ i in l, ys i ≠ 0 := hy.eventually_ne hy₀
  have h := (isSilversteinSolution_generalizedMarchenkoPastur hν₀ hy₀ hz).tendsto hz hν hy hνs₀
    (hys₀.mp (hνs₀.mono fun i hi hyi ↦ isSilversteinSolution_generalizedMarchenkoPastur hi hyi hz))
  have hyc : Tendsto (fun i ↦ ((ys i : ℝ) : ℂ)) l (𝓝 ((y : ℝ) : ℂ)) :=
    ((continuous_ofReal.comp NNReal.continuous_coe).tendsto y).comp hy
  have hy' : ((y : ℝ) : ℂ) ≠ 0 := by simpa using hy₀
  have h' := (hyc.inv₀ hy').mul (h.add ((hyc.const_sub 1).mul_const z⁻¹))
  rw [sub_add_cancel, inv_mul_cancel_left₀ hy'] at h'
  refine h'.congr' (hys₀.mono fun i hi ↦ ?_)
  rw [sub_add_cancel, inv_mul_cancel_left₀ (by simpa using hi)]

/-! ### The atom at zero -/

/-- The companion transform `y m(iη) - (1 - y) (iη)⁻¹` of the generalized Marchenko–Pastur law at
the point `iη` of the imaginary axis. -/
private def companionAxis (y : ℝ≥0) (ν : Measure ℝ) (η : ℝ) : ℂ :=
  y * resolventTransform (generalizedMarchenkoPastur y ν : Measure ℝ) (η * I) -
    (1 - (y : ℝ)) * (η * I)⁻¹

private lemma mul_im_companionAxis {η : ℝ} (hη : η ≠ 0) : η * (companionAxis y ν η).im =
    y * (η * (resolventTransform (generalizedMarchenkoPastur y ν : Measure ℝ) (η * I)).im) +
      (1 - y) := by
  have h : ((1 : ℂ) - (y : ℝ)) * (η * I)⁻¹ = (((y - 1) / η : ℝ) : ℂ) * I := by
    rw [mul_inv, inv_I]
    push_cast
    ring
  rw [companionAxis, h, sub_im, im_ofReal_mul, im_ofReal_mul, I_im]
  field_simp
  ring

section Atom

variable [IsProbabilityMeasure ν] (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0) {η : ℝ}
include hν hy

private lemma isSilversteinSolution_companionAxis (hη : 0 < η) :
    IsSilversteinSolution ν y (η * I) (companionAxis y ν η) :=
  isSilversteinSolution_generalizedMarchenkoPastur hν hy (by simpa using hη)

private lemma re_companionAxis_nonneg (hη : 0 < η) : 0 ≤ (companionAxis y ν η).re := by
  have h := (isSilversteinSolution_companionAxis hν hy hη).im_mul_nonneg hν
  rw [mul_assoc, im_ofReal_mul, I_mul_im] at h
  exact nonneg_of_mul_nonneg_right h hη

private lemma norm_inv_one_add_mul_companionAxis_le (hη : 0 < η) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1 + (t : ℂ) * companionAxis y ν η)⁻¹‖ ≤ 1 := by
  have h := norm_inv_one_add_ofReal_mul_le (z := η * I) (by simpa using hη)
    ((isSilversteinSolution_companionAxis hν hy hη).im_mul_nonneg hν) ht
  simpa [abs_of_pos hη, div_self hη.ne'] using h

private lemma integrable_inv_one_add_mul_companionAxis (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ (1 + (t : ℂ) * companionAxis y ν η)⁻¹) ν :=
  .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    (hν.mono fun _ ht ↦ norm_inv_one_add_mul_companionAxis_le hν hy hη ht)

private lemma re_inv_one_add_mul_companionAxis_nonneg (hη : 0 < η) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ((1 + (t : ℂ) * companionAxis y ν η)⁻¹).re := by
  rw [inv_re, add_re, one_re, re_ofReal_mul]
  exact div_nonneg (add_nonneg zero_le_one
    (mul_nonneg ht (re_companionAxis_nonneg hν hy hη))) (normSq_nonneg _)

/-- The real part of Silverstein's equation on the imaginary axis. -/
private lemma integral_re_inv_one_add_mul_companionAxis (hη : 0 < η) :
    ∫ t, ((1 + (t : ℂ) * companionAxis y ν η)⁻¹).re ∂ν =
      η * (resolventTransform (generalizedMarchenkoPastur y ν : Measure ℝ) (η * I)).im := by
  have hs := isSilversteinSolution_companionAxis hν hy hη
  have h := congrArg re ((isSilversteinSolution_iff_mul_integral_inv_one_add (by simpa using hη)
    hs.im_pos.le).1 hs)
  have hre := integral_re (integrable_inv_one_add_mul_companionAxis hν hy hη)
  simp only [RCLike.re_eq_complex_re] at hre
  have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  rw [re_ofReal_mul, ← hre, mul_assoc, sub_re, re_ofReal_mul, I_mul_re] at h
  simp only [sub_re, ofReal_re, one_re] at h
  refine mul_left_cancel₀ hy' ?_
  linear_combination h + mul_im_companionAxis (y := y) (ν := ν) hη.ne'

/-- If `η Im s(iη)` has a positive limit as `η → 0`, then `s(iη) → ∞` and the integrals of
`Re (1 + t s(iη))⁻¹` tend to the mass of `ν` at zero. -/
private lemma tendsto_integral_re_inv_one_add_mul_companionAxis {c : ℝ} (hc : 0 < c)
    (hs : Tendsto (fun η : ℝ ↦ η * (companionAxis y ν η).im) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun η : ℝ ↦ ∫ t, ((1 + (t : ℂ) * companionAxis y ν η)⁻¹).re ∂ν) (𝓝[>] 0)
      (𝓝 (ν.real {0})) := by
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  have htop : Tendsto (fun η : ℝ ↦ (companionAxis y ν η).im) (𝓝[>] 0) atTop :=
    (hs.pos_mul_atTop hc tendsto_inv_nhdsGT_zero).congr' (hpos.mono fun η hη ↦ by
      rw [mul_comm, inv_mul_cancel_left₀ hη.ne'])
  rw [← integral_indicator_one (measurableSet_singleton (0 : ℝ))]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (.of_forall fun η ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (hpos.mono fun η hη ↦ hν.mono fun t ht ↦ (abs_re_le_norm _).trans
      (norm_inv_one_add_mul_companionAxis_le hν hy hη ht)) (integrable_const _)
    (hν.mono fun t ht ↦ ?_)
  rcases ht.eq_or_lt with rfl | ht
  · simp
  rw [Set.indicator_of_notMem (by simpa using ht.ne')]
  refine squeeze_zero_norm' ?_ (htop.const_mul_atTop ht).inv_tendsto_atTop
  filter_upwards [htop.eventually_gt_atTop 0] with η hη
  refine (abs_re_le_norm _).trans ?_
  rw [norm_inv]
  refine inv_anti₀ (by positivity) ((le_of_eq ?_).trans (abs_im_le_norm _))
  rw [add_im, one_im, zero_add, im_ofReal_mul, abs_of_pos (by positivity)]

/-- **The atom at zero.** The generalized Marchenko–Pastur law with population law `ν` on `[0, ∞)`
and ratio `y > 0` gives the point `0` the mass `max (ν {0}) (1 - y⁻¹)`. -/
theorem measureReal_singleton_zero_generalizedMarchenkoPastur :
    (generalizedMarchenkoPastur y ν : Measure ℝ).real {0} = max (ν.real {0}) (1 - (y : ℝ)⁻¹) := by
  have hy' : (0 : ℝ) < y := by positivity
  set μ₀ := (generalizedMarchenkoPastur y ν : Measure ℝ).real {0}
  have hμ : Tendsto (fun η : ℝ ↦ η * (resolventTransform
      (generalizedMarchenkoPastur y ν : Measure ℝ) (η * I)).im) (𝓝[>] 0) (𝓝 μ₀) := by
    simpa only [ofReal_zero, zero_add] using tendsto_mul_im_resolventTransform
      (μ := (generalizedMarchenkoPastur y ν : Measure ℝ)) 0
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  have hs : Tendsto (fun η : ℝ ↦ η * (companionAxis y ν η).im) (𝓝[>] 0)
      (𝓝 (y * μ₀ + (1 - y))) :=
    ((hμ.const_mul (y : ℝ)).add_const (1 - (y : ℝ))).congr'
      (hpos.mono fun η hη ↦ (mul_im_companionAxis hη.ne').symm)
  -- The integrand is nonnegative and equal to one at `0`.
  have hν₀ : ν.real {0} ≤ μ₀ := by
    refine ge_of_tendsto hμ (hpos.mono fun η hη ↦ ?_)
    rw [← integral_re_inv_one_add_mul_companionAxis hν hy hη,
      ← integral_indicator_one (measurableSet_singleton (0 : ℝ))]
    refine integral_mono_ae ((integrable_const 1).indicator (measurableSet_singleton _))
      (integrable_inv_one_add_mul_companionAxis hν hy hη).re (hν.mono fun t ht ↦ ?_)
    by_cases h0 : t = 0
    · simp [h0]
    · rw [Set.indicator_of_notMem (by simpa using h0)]
      exact re_inv_one_add_mul_companionAxis_nonneg hν hy hη ht
  have hc : 0 ≤ y * μ₀ + (1 - y) := ge_of_tendsto hs (hpos.mono fun η hη ↦
    mul_nonneg hη.le (isSilversteinSolution_companionAxis hν hy hη).im_pos.le)
  have hyμ : 1 - (y : ℝ)⁻¹ ≤ μ₀ := by
    rw [sub_le_iff_le_add, ← sub_nonneg]
    exact nonneg_of_mul_nonneg_right (a := (y : ℝ)) (by field_simp; linarith) hy'
  refine le_antisymm ?_ (max_le hν₀ hyμ)
  rcases hc.eq_or_lt with hc | hc
  · refine le_max_of_le_right (le_of_eq (mul_left_cancel₀ hy'.ne' ?_))
    field_simp
    linarith
  -- If `y μ₀ + 1 - y > 0`, then `s(iη) → ∞` and the integrand tends to the indicator of `{0}`.
  exact le_max_of_le_left (tendsto_nhds_unique (hμ.congr' (hpos.mono fun η hη ↦
    (integral_re_inv_one_add_mul_companionAxis hν hy hη).symm))
      (tendsto_integral_re_inv_one_add_mul_companionAxis hν hy hc hs)).le

end Atom

end TauCeti.Probability
