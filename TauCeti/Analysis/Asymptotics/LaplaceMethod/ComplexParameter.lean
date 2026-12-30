/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Laplace's method at an interior minimum, with a complex parameter

Let `P` be a real phase on a neighbourhood `S` of `a ∈ ℝ` with `P(t) ≥ c (t - a)²` for some `c > 0`
and `P(t)/(t - a)² → κ` as `t → a`, and let the amplitude `q` be bounded on `S` and continuous at
`a`. Then

`z^{1/2} ∫_S e^{-z P(t)} q(t) dt → (π/κ)^{1/2} q(a)`

as the complex parameter `z` tends to `∞` in a sector `δ |z| ≤ Re z` with `δ > 0`, that is, in a
closed sector inside the open right half-plane.

Put `u = z/|z|` and `t = a + s/√|z|`. The integrand becomes `e^{-u |z| P(t)} q(t)` at this `t`.
Its difference from `e^{-u κ s²} q(a)` tends to `0` for every `s ≠ 0`, although `u` need not
converge, and it is dominated by a Gaussian since `Re u ≥ δ`. The Gaussian integral of
`e^{-u κ s²}` is `(π/(u κ))^{1/2}`, and `z^{1/2} = |z|^{1/2} u^{1/2}`.

## Main results

* `TauCeti.tendsto_cpow_smul_setIntegral_cexp_neg_mul`: the limit above, for an amplitude with
  values in a complex Banach space.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 3, §7.1, p. 80.

The argument for a parameter in a sector is modelled on B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>, files
`DLMFMathlib/Analysis/Asymptotics/LaplaceMinimum.lean` and
`DLMFMathlib/Analysis/Asymptotics/WatsonSector.lean`.
-/

public section

open Bornology Complex Filter MeasureTheory Set

open scoped Real Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The points `a + s/√|z|` tend to `a` as `z → ∞`. -/
private theorem tendsto_add_inv_sqrt_norm_mul (a s : ℝ) :
    Tendsto (fun z : ℂ ↦ a + (√‖z‖)⁻¹ * s) (cobounded ℂ) (𝓝 a) := by
  have h : Tendsto (fun z : ℂ ↦ (√‖z‖)⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_norm_cobounded_atTop)
  simpa using (h.mul_const s).const_add a

/-- The pointwise limit in Laplace's method: the rescaled integrand differs from the Gaussian by a
null function. -/
private theorem tendsto_cexp_neg_mul_smul_sub {P : ℝ → ℝ} {q : ℝ → E} {a κ s : ℝ} (hs : s ≠ 0)
    (hqa : ContinuousAt q a)
    (hlim : Tendsto (fun t ↦ P t / (t - a) ^ 2) (𝓝[≠] a) (𝓝 κ)) :
    Tendsto (fun z : ℂ ↦ cexp (-z * P (a + (√‖z‖)⁻¹ * s)) • q (a + (√‖z‖)⁻¹ * s) -
      cexp (-(z / ‖z‖ * κ) * (s : ℂ) ^ 2) • q a) (cobounded ℂ) (𝓝 0) := by
  have hne : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := eventually_ne_cobounded 0
  have ht := tendsto_add_inv_sqrt_norm_mul a s
  have ht' : Tendsto (fun z : ℂ ↦ a + (√‖z‖)⁻¹ * s) (cobounded ℂ) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨ht, hne.mono fun z hz ↦ ?_⟩
    simpa using ⟨hz, hs⟩
  -- `|z| P(a + s/√|z|) → κ s²`
  have hx : Tendsto (fun z : ℂ ↦ ‖z‖ * P (a + (√‖z‖)⁻¹ * s) - κ * s ^ 2) (cobounded ℂ) (𝓝 0) := by
    have h := ((hlim.comp ht').mul_const (s ^ 2)).sub_const (κ * s ^ 2)
    rw [sub_self] at h
    refine h.congr' (hne.mono fun z hz ↦ ?_)
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    simp only [Function.comp_apply, add_sub_cancel_left, mul_pow, inv_pow, Real.sq_sqrt hz0.le]
    field_simp
  -- the unimodular factor `z/|z|` does not matter
  have hunit (z : ℂ) : ‖z / ‖z‖‖ ≤ 1 := by simpa using div_self_le_one ‖z‖
  have he : Tendsto (fun z : ℂ ↦
      cexp (-(z / ‖z‖ * ((‖z‖ * P (a + (√‖z‖)⁻¹ * s) - κ * s ^ 2 : ℝ) : ℂ))) - 1)
      (cobounded ℂ) (𝓝 0) := by
    have h0 : Tendsto (fun z : ℂ ↦
        -(z / ‖z‖ * ((‖z‖ * P (a + (√‖z‖)⁻¹ * s) - κ * s ^ 2 : ℝ) : ℂ))) (cobounded ℂ) (𝓝 0) := by
      refine squeeze_zero_norm (fun z ↦ ?_) (by simpa using hx.norm)
      rw [norm_neg, norm_mul, norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (hunit z)
    simpa using ((continuous_exp.tendsto 0).comp h0).sub_const 1
  have hmain := (he.smul (hqa.tendsto.comp ht)).add ((hqa.tendsto.comp ht).sub_const (q a))
  rw [zero_smul, sub_self, add_zero] at hmain
  have hbound := hmain.norm.const_mul (Real.exp (|κ| * s ^ 2))
  rw [norm_zero, mul_zero] at hbound
  refine squeeze_zero_norm' (hne.mono fun z hz ↦ ?_) hbound
  have hz0 : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have hsplit : cexp (-z * P (a + (√‖z‖)⁻¹ * s)) = cexp (-(z / ‖z‖ * κ) * (s : ℂ) ^ 2) *
      cexp (-(z / ‖z‖ * ((‖z‖ * P (a + (√‖z‖)⁻¹ * s) - κ * s ^ 2 : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hle : ‖cexp (-(z / ‖z‖ * κ) * (s : ℂ) ^ 2)‖ ≤ Real.exp (|κ| * s ^ 2) := by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs, norm_pow, norm_real,
      Real.norm_eq_abs, sq_abs]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg κ) (hunit z)
  rw [hsplit, mul_smul, ← smul_sub, norm_smul]
  refine (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_eq ?_
  rw [Function.comp_apply, sub_smul, one_smul, sub_add_sub_cancel]

/-- The Gaussian integral of the limit, multiplied by the square root of the direction `u`. -/
private theorem cpow_mul_integral_cexp_neg_mul {u : ℂ} {κ : ℝ} (hu : 0 < u.re) (hκ : 0 < κ) :
    u ^ (1 / 2 : ℂ) * ∫ s : ℝ, cexp (-(u * κ) * (s : ℂ) ^ 2) = √(π / κ) := by
  have hu0 : u ≠ 0 := ne_of_apply_ne re hu.ne'
  have harg : u.arg ≠ π := (mem_slitPlane_iff_arg.1 (.inl hu)).1
  rw [integral_gaussian_complex (by rw [re_mul_ofReal]; positivity),
    show (π : ℂ) / (u * κ) = ((π / κ : ℝ) : ℂ) * u⁻¹ by push_cast; field_simp,
    ofReal_mul_cpow (by positivity), inv_cpow _ _ harg, mul_left_comm,
    mul_inv_cancel₀ (cpow_ne_zero_iff.2 (.inl hu0)), mul_one, Real.sqrt_eq_rpow,
    ofReal_cpow (by positivity)]
  norm_num

/-- The affine substitution `t = a + s/√|z|`; for `z = 0` both sides are `0`. -/
private theorem cpow_smul_integral_eq (f : ℝ → E) (a : ℝ) (z : ℂ) :
    z ^ (1 / 2 : ℂ) • ∫ t, f t =
      (z / ‖z‖) ^ (1 / 2 : ℂ) • ∫ s, f (a + (√‖z‖)⁻¹ * s) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hr : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have h1 : z ^ (1 / 2 : ℂ) = (z / ‖z‖) ^ (1 / 2 : ℂ) * (√‖z‖ : ℂ) := by
    nth_rewrite 1 [← mul_div_cancel₀ z hr]
    rw [ofReal_mul_cpow (norm_nonneg z), Real.sqrt_eq_rpow, ofReal_cpow (norm_nonneg z), mul_comm]
    norm_num
  rw [Measure.integral_comp_inv_mul_left (fun s ↦ f (a + s)), integral_add_left_eq_self f a, h1,
    mul_smul, abs_of_nonneg (Real.sqrt_nonneg _), coe_smul]

private theorem norm_div_norm_cpow_half {z : ℂ} (hz : z ≠ 0) : ‖(z / ‖z‖) ^ (1 / 2 : ℂ)‖ = 1 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_cpow_real, norm_div, norm_real,
    norm_norm, div_self (norm_ne_zero_iff.2 hz), Real.one_rpow]

/-- The Gaussian majorant of the rescaled integrand. -/
private theorem norm_cexp_neg_mul_smul_le {z : ℂ} {q : E} {p x c M δ : ℝ} (hδ : 0 ≤ δ)
    (hz0 : z ≠ 0) (hz : δ * ‖z‖ ≤ z.re) (hc : 0 ≤ c) (hp : c * ((√‖z‖)⁻¹ * x) ^ 2 ≤ p)
    (hq : ‖q‖ ≤ M) : ‖cexp (-z * p) • q‖ ≤ Real.exp (-(δ * c) * x ^ 2) * M := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  rw [norm_smul, norm_exp]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) hq (norm_nonneg _) (Real.exp_nonneg _)
  rw [mul_pow, inv_pow, Real.sq_sqrt hr.le] at hp
  have h := mul_le_mul hz hp (by positivity) ((by positivity : 0 ≤ δ * ‖z‖).trans hz)
  have he : δ * ‖z‖ * (c * (‖z‖⁻¹ * x ^ 2)) = δ * c * x ^ 2 := by field_simp
  rw [he] at h
  rw [re_mul_ofReal, neg_re]
  linarith

/-- If `c (t - a)² ≤ P(t)` almost everywhere near `a` and `P(t)/(t - a)² → κ`, then `c ≤ κ`. -/
private theorem le_of_ae_le_of_tendsto_div_sq {S : Set ℝ} {P : ℝ → ℝ} {a c κ : ℝ} (hS : S ∈ 𝓝 a)
    (hP : ∀ᵐ t ∂volume.restrict S, c * (t - a) ^ 2 ≤ P t)
    (hlim : Tendsto (fun t ↦ P t / (t - a) ^ 2) (𝓝[≠] a) (𝓝 κ)) : c ≤ κ := by
  by_contra! hlt
  -- otherwise `P(t) < c (t - a)²` on a punctured neighbourhood of `a`, which has positive measure
  have h := (eventually_nhdsWithin_iff.1 (hlim.eventually_lt_const hlt)).and
    (interior_mem_nhds.2 hS)
  have hP' := (ae_restrict_iff' isOpen_interior.measurableSet).1
    (ae_restrict_of_ae_restrict_of_subset interior_subset hP)
  refine (Measure.measure_pos_of_mem_nhds volume h).ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [hP', Measure.ae_ne volume a] with t ht hta hmem
  have h1 := hmem.1 hta
  rw [div_lt_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.2 hta))] at h1
  exact h1.not_ge (ht hmem.2)

/-- The integrand of Laplace's method, extended by zero outside `T`, at `t = a + s/√|z|`. -/
private noncomputable def rescaledIntegrand (T : Set ℝ) (P : ℝ → ℝ) (q : ℝ → E) (a : ℝ) (z : ℂ)
    (s : ℝ) : E :=
  T.indicator (fun t ↦ cexp (-z * P t) • q t) (a + (√‖z‖)⁻¹ * s)

private theorem quasiMeasurePreserving_add_inv_sqrt_norm_mul (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    QuasiMeasurePreserving (fun s : ℝ ↦ a + (√‖z‖)⁻¹ * s) volume volume :=
  (quasiMeasurePreserving_add_left volume a).comp (Measure.quasiMeasurePreserving_smul volume
    (inv_ne_zero (Real.sqrt_ne_zero'.2 (norm_pos_iff.2 hz))))

private theorem aestronglyMeasurable_rescaledIntegrand {T : Set ℝ} {P : ℝ → ℝ} {q : ℝ → E}
    (hT : MeasurableSet T) (hPm : AEStronglyMeasurable P (volume.restrict T))
    (hqm : AEStronglyMeasurable q (volume.restrict T)) (a : ℝ) (z : ℂ) :
    AEStronglyMeasurable (rescaledIntegrand T P q a z) volume := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact aestronglyMeasurable_const (b := rescaledIntegrand T P q a 0 0) |>.congr
      (.of_forall fun s ↦ by simp [rescaledIntegrand])
  refine AEStronglyMeasurable.comp_quasiMeasurePreserving
    (g := T.indicator fun t ↦ cexp (-z * P t) • q t) ?_
    (quasiMeasurePreserving_add_inv_sqrt_norm_mul a hz)
  exact (aestronglyMeasurable_indicator_iff hT).2 ((continuous_exp.comp_aestronglyMeasurable
    ((continuous_ofReal.comp_aestronglyMeasurable hPm).const_mul (-z))).smul hqm)

private theorem norm_rescaledIntegrand_le {T : Set ℝ} {P : ℝ → ℝ} {q : ℝ → E} {a c M δ : ℝ}
    (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hP : ∀ᵐ t, t ∈ T → c * (t - a) ^ 2 ≤ P t)
    (hqM : ∀ᵐ t, t ∈ T → ‖q t‖ ≤ M) {z : ℂ} (hz : z ≠ 0) (hzδ : δ * ‖z‖ ≤ z.re) :
    ∀ᵐ s : ℝ, ‖rescaledIntegrand T P q a z s‖ ≤ Real.exp (-(δ * c) * s ^ 2) * max M 0 := by
  have hqmp := quasiMeasurePreserving_add_inv_sqrt_norm_mul a hz
  filter_upwards [hqmp.ae hP, hqmp.ae hqM] with s h1 h2
  by_cases hs : a + (√‖z‖)⁻¹ * s ∈ T
  · rw [rescaledIntegrand, indicator_of_mem hs]
    refine norm_cexp_neg_mul_smul_le hδ hz hzδ hc ?_ ((h2 hs).trans (le_max_left _ _))
    simpa only [add_sub_cancel_left] using h1 hs
  · rw [rescaledIntegrand, indicator_of_notMem hs, norm_zero]
    positivity

private theorem norm_cexp_neg_mul_sq_smul_le {u : ℂ} {κ δ : ℝ} (hκ : 0 ≤ κ) (hu : δ ≤ u.re)
    (v : E) (s : ℝ) :
    ‖cexp (-(u * κ) * (s : ℂ) ^ 2) • v‖ ≤ Real.exp (-(δ * κ) * s ^ 2) * ‖v‖ := by
  rw [norm_smul, norm_exp, ← ofReal_pow, re_mul_ofReal, neg_re, re_mul_ofReal]
  gcongr

/-- Dominated convergence for the difference of the rescaled integrand and the Gaussian. -/
private theorem tendsto_integral_rescaledIntegrand_sub {T : Set ℝ} {P : ℝ → ℝ} {q : ℝ → E}
    {a κ : ℝ} {g : ℝ → ℝ} {l : Filter ℂ} [l.IsCountablyGenerated]
    (hl : l ≤ cobounded ℂ) (hT : T ∈ 𝓝 a)
    (hqa : ContinuousAt q a) (hlim : Tendsto (fun t ↦ P t / (t - a) ^ 2) (𝓝[≠] a) (𝓝 κ))
    (hm : ∀ᶠ z in l, AEStronglyMeasurable (rescaledIntegrand T P q a z) volume)
    (hg : Integrable g) (hb : ∀ᶠ z in l, ∀ᵐ s : ℝ,
      ‖rescaledIntegrand T P q a z s - cexp (-(z / ‖z‖ * κ) * (s : ℂ) ^ 2) • q a‖ ≤ g s) :
    Tendsto (fun z ↦ ∫ s, (rescaledIntegrand T P q a z s -
      cexp (-(z / ‖z‖ * κ) * (s : ℂ) ^ 2) • q a)) l (𝓝 0) := by
  rw [← integral_zero ℝ E]
  refine tendsto_integral_filter_of_dominated_convergence g (hm.mono fun z hz ↦ hz.sub
    (by fun_prop : Continuous _).aestronglyMeasurable) hb hg ?_
  filter_upwards [Measure.ae_ne volume 0] with s hs
  refine ((tendsto_cexp_neg_mul_smul_sub hs hqa hlim).mono_left hl).congr' ?_
  filter_upwards [((tendsto_add_inv_sqrt_norm_mul a s).mono_left hl) hT]
    with z hz
  rw [rescaledIntegrand, indicator_of_mem (mem_preimage.1 hz)]

/-- **Laplace's method at an interior minimum, with a complex parameter.** Let `S` be a
neighbourhood of `a`, and let `c (t - a)² ≤ P(t)` and `|q(t)| ≤ M` for almost every `t ∈ S`, with
`c > 0`. Let `P(t)/(t - a)² → κ` as `t → a`, `t ≠ a`, and let `q` be continuous at `a`. Then
`z^{1/2} ∫_S e^{-z P(t)} q(t) dt → (π/κ)^{1/2} q(a)` as `z → ∞` with `δ |z| ≤ Re z`, for every
`δ > 0`. -/
theorem tendsto_cpow_smul_setIntegral_cexp_neg_mul [CompleteSpace E] {S : Set ℝ} {P : ℝ → ℝ}
    {q : ℝ → E} {a c κ M δ : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hS : S ∈ 𝓝 a)
    (hPm : AEStronglyMeasurable P (volume.restrict S))
    (hqm : AEStronglyMeasurable q (volume.restrict S))
    (hP : ∀ᵐ t ∂volume.restrict S, c * (t - a) ^ 2 ≤ P t)
    (hqM : ∀ᵐ t ∂volume.restrict S, ‖q t‖ ≤ M) (hqa : ContinuousAt q a)
    (hlim : Tendsto (fun t ↦ P t / (t - a) ^ 2) (𝓝[≠] a) (𝓝 κ)) :
    Tendsto (fun z : ℂ ↦ z ^ (1 / 2 : ℂ) • ∫ t in S, cexp (-z * P t) • q t)
      (cobounded ℂ ⊓ 𝓟 {z | δ * ‖z‖ ≤ z.re}) (𝓝 ((√(π / κ) : ℂ) • q a)) := by
  have hκ : 0 < κ := hc.trans_le (le_of_ae_le_of_tendsto_div_sq hS hP hlim)
  -- Replace `S` by a measurable set.
  set T := toMeasurable volume S
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hrT : volume.restrict T = volume.restrict S := Measure.restrict_toMeasurable_of_sfinite S
  rw [← hrT] at hPm hqm hP hqM ⊢
  rw [ae_restrict_iff' hTm] at hP hqM
  set l : Filter ℂ := cobounded ℂ ⊓ 𝓟 {z | δ * ‖z‖ ≤ z.re}
  have hl : ∀ᶠ z in l, z ≠ 0 ∧ δ * ‖z‖ ≤ z.re :=
    ((eventually_ne_cobounded 0).filter_mono inf_le_left).and
      (mem_inf_of_right (mem_principal_self _))
  have hu {z : ℂ} (hz : z ≠ 0 ∧ δ * ‖z‖ ≤ z.re) : δ ≤ (z / ‖z‖).re := by
    rw [div_ofReal_re, le_div_iff₀ (norm_pos_iff.2 hz.1)]
    exact hz.2
  have hfm := aestronglyMeasurable_rescaledIntegrand hTm hPm hqm a
  have hfb {z : ℂ} (hz : z ≠ 0 ∧ δ * ‖z‖ ≤ z.re) :=
    norm_rescaledIntegrand_le hδ.le hc.le hP hqM hz.1 hz.2
  have hG (z : ℂ) : Continuous fun s : ℝ ↦ cexp (-(z / ‖z‖ * κ) * (s : ℂ) ^ 2) • q a := by fun_prop
  have hi1 : Integrable fun s : ℝ ↦ Real.exp (-(δ * c) * s ^ 2) * max M 0 :=
    (integrable_exp_neg_mul_sq (by positivity)).mul_const _
  have hi2 : Integrable fun s : ℝ ↦ Real.exp (-(δ * κ) * s ^ 2) * ‖q a‖ :=
    (integrable_exp_neg_mul_sq (by positivity)).mul_const _
  have hD := tendsto_integral_rescaledIntegrand_sub (l := l) inf_le_left
    (mem_of_superset hS (subset_toMeasurable _ _)) hqa hlim
    (.of_forall hfm) (hi1.add hi2) (hl.mono fun z hz ↦ (hfb hz).mono fun s hs ↦
      (norm_sub_le _ _).trans (add_le_add hs (norm_cexp_neg_mul_sq_smul_le hκ.le (hu hz) _ s)))
  -- The factor `u^{1/2}` has modulus `1`, and the Gaussian integral contributes the limit.
  have hmain : Tendsto (fun z : ℂ ↦ (z / ‖z‖) ^ (1 / 2 : ℂ) • ∫ s, (rescaledIntegrand T P q a z s -
      cexp (-(z / ‖z‖ * κ) * (s : ℂ) ^ 2) • q a)) l (𝓝 0) := by
    refine squeeze_zero_norm' (hl.mono fun z hz ↦ ?_) (norm_zero (E := E) ▸ hD.norm)
    rw [norm_smul, norm_div_norm_cpow_half hz.1, one_mul]
  refine (zero_add ((√(π / κ) : ℂ) • q a) ▸ hmain.add_const _).congr' (hl.mono fun z hz ↦ ?_)
  beta_reduce
  rw [← integral_indicator hTm, cpow_smul_integral_eq _ a z,
    integral_sub (hi1.mono' (hfm z) (hfb hz)) (hi2.mono' (hG z).aestronglyMeasurable
      (.of_forall (norm_cexp_neg_mul_sq_smul_le hκ.le (hu hz) _))), smul_sub,
    integral_smul_const, smul_smul,
    cpow_mul_integral_cexp_neg_mul (hδ.trans_le (hu hz)) hκ, sub_add_cancel]
  simp only [rescaledIntegrand]

end TauCeti
