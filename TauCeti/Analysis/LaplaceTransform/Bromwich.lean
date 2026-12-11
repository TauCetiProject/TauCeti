/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.VerticalStrip.LineIntegral
import TauCeti.Analysis.Contour.ConnectorLimit
import TauCeti.Analysis.Contour.Residue.VerticalLineShift
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.LaplaceTransform.Dini
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.MeasureTheory.Integral.Exp.Complex

/-!
# Inverse Laplace transforms

Let `q : ℝ → ℂ` have `t ↦ e^{-ct} q(t)` integrable on `(0, ∞)`, and let
`Q(z) = ∫₀^∞ e^{-zt} q(t) dt` be its Laplace transform (DLMF 2.4.2). Then `Q` is continuous on the
closed half-plane `Re z ≥ c` and holomorphic on the open half-plane `Re z > c`, and at every
`t > 0` where `q` is differentiable, for every `σ ≥ c`,

`q(t) = lim_{η → ∞} (2πi)⁻¹ ∫_{σ-iη}^{σ+iη} e^{tz} Q(z) dz`   (DLMF 2.4.3).

Conversely, let `Q` be holomorphic on a neighbourhood of a closed half-plane `Re z ≥ c`, with
`Q(z) ∼ ∑ Γ(α_s) a_s z^{-α_s}` and `Q′(z) ∼ -∑ α_s Γ(α_s) a_s z^{-α_s-1}` as `z → ∞` in
`Re z ≥ c`, where every `Re α_s` is positive. Then the improper Bromwich integral
`q(t) = lim_{η → ∞} (2πi)⁻¹ ∫_{σ-iη}^{σ+iη} e^{tz} Q(z) dz` exists for every `t > 0` and does not
depend on `σ ≥ c`, and `q(t) - ∑_{s<N} a_s t^{α_s - 1} = O(t^{Re α_N - 1})` as `t → 0+`
(DLMF 2.4.4–2.4.5). No sign condition on `c` is needed.

The Bromwich integrals are written with the path `z = σ + iy`, `dz = i dy`, as
`(2πi)⁻¹ ∫_{-η}^{η} e^{t(σ+iy)} Q(σ+iy) i dy`.

## Main results

* `TauCeti.continuousOn_setIntegral_cexp_neg_mul_mul`,
  `TauCeti.differentiableOn_setIntegral_cexp_neg_mul_mul`: continuity and holomorphy of the
  Laplace transform (DLMF 2.4.2).
* `TauCeti.tendsto_inverseLaplace_of_differentiableAt`: the inversion formula DLMF 2.4.3.
* `TauCeti.tendsto_inverseLaplace_cpow_neg`: the Bromwich integral of `z^{-α}` is
  `t^{α-1}/Γ(α)` for `Re α > 0`.
* `TauCeti.tendsto_inverseLaplace_sub`: Bromwich integrals of a function tending to `0` at
  infinity in a half-plane do not depend on the line.
* `TauCeti.exists_inverseLaplace_isBigO_of_one_lt`,
  `TauCeti.exists_inverseLaplace_isBigO_of_deriv`: a function with power decay of order greater
  than `1`, or of positive order together with its derivative, has a Bromwich integral
  independent of the line, of order `t^{a-1}` as `t → 0+`.
* `Asymptotics.exists_inverseLaplace_hasExpansion_of_re_pos`,
  `Asymptotics.exists_inverseLaplace_hasExpansion`: DLMF 2.4.4–2.4.5.

## References

* NIST *Digital Library of Mathematical Functions*, Chapter 2 (F. W. J. Olver and R. Wong),
  §2.4(ii), <https://dlmf.nist.gov/2.4.ii>, equations 2.4.2–2.4.5.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>): the inversion
formula from `DLMF/AsymptoticApproximations/Integrals/Watson.lean` (`laplace_inversion`,
`tendsto_bromwichPartialIntegral_Gamma_cpow`), here derived from the two-sided inversion at a
Dini point; the power-decay inversion from `DLMFMathlib/Analysis/Complex/LaplaceInversion.lean`
(`exists_inverseLaplace_of_norm_le_rpow`, `tendsto_integral_exp_mul_vertical_of_deriv`,
`exists_inverseLaplace_of_deriv_norm_le_rpow`); and the expansion from
`DLMF/AsymptoticApproximations/Integrals/InverseLaplace.lean`
(`exists_inverseLaplace_hasExpansion'`), here without the condition `c > 0`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Complex Asymptotics
open scoped Topology Real Interval

namespace TauCeti

/-- The Bromwich normalisation: `(2πi)⁻¹ ∫ F(y) i dy = (2π)⁻¹ ∫ F(y) dy`. -/
private theorem inv_two_pi_I_mul_intervalIntegral_mul_I (F : ℝ → ℂ) (a b : ℝ) :
    (2 * π * I)⁻¹ * ∫ y in a..b, F y * I = (2 * π : ℂ)⁻¹ * ∫ y in a..b, F y := by
  rw [intervalIntegral.integral_mul_const, mul_inv, mul_comm (∫ y in a..b, F y) I, ← mul_assoc,
    mul_assoc _ I⁻¹ I, inv_mul_cancel₀ I_ne_zero, mul_one]

/-- On `(0, ∞)`, integrability of `e^{-ct} q(t)` makes `q` almost everywhere strongly
measurable. -/
private theorem aestronglyMeasurable_of_integrableOn {q : ℝ → ℂ} {c : ℝ}
    (hq : IntegrableOn (fun t => Real.exp (-c * t) • q t) (Ioi 0)) :
    AEStronglyMeasurable q (volume.restrict (Ioi 0)) := by
  refine ((by fun_prop : Continuous fun t : ℝ => Real.exp (c * t)).aestronglyMeasurable.smul
    hq.aestronglyMeasurable).congr (.of_forall fun t => ?_)
  simp only [Pi.smul_apply', smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
    one_smul]

/-- On `(0, ∞)` and for `c ≤ Re z`, the Laplace integrand is dominated by `e^{-ct} ‖q(t)‖`. -/
private theorem norm_cexp_neg_mul_mul_le {q : ℝ → ℂ} {c : ℝ} {z : ℂ} (hz : c ≤ z.re) {t : ℝ}
    (ht : 0 ≤ t) : ‖cexp (-(z * t)) * q t‖ ≤ ‖Real.exp (-c * t) • q t‖ := by
  rw [norm_mul, norm_exp, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr
  simp only [neg_re, re_mul_ofReal]
  nlinarith

/-- **Continuity of the Laplace transform** (DLMF 2.4.2). If `e^{-ct} q(t)` is integrable on
`(0, ∞)`, then `z ↦ ∫₀^∞ e^{-zt} q(t) dt` is continuous on the closed half-plane `c ≤ Re z`. -/
theorem continuousOn_setIntegral_cexp_neg_mul_mul {q : ℝ → ℂ} {c : ℝ}
    (hq : IntegrableOn (fun t => Real.exp (-c * t) • q t) (Ioi 0)) :
    ContinuousOn (fun z : ℂ => ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * q t) {z | c ≤ z.re} := by
  have hm := aestronglyMeasurable_of_integrableOn hq
  refine continuousOn_of_dominated (fun z _ => ?_) (fun z hz => ?_) hq.norm
    (.of_forall fun t => ?_)
  · exact (by fun_prop : Continuous fun t : ℝ => cexp (-(z * t))).aestronglyMeasurable.mul hm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_cexp_neg_mul_mul_le hz (le_of_lt ht)
  · exact (by fun_prop : Continuous fun z : ℂ => cexp (-(z * t)) * q t).continuousOn

/-- **Holomorphy of the Laplace transform** (DLMF 2.4.2). If `e^{-ct} q(t)` is integrable on
`(0, ∞)`, then `z ↦ ∫₀^∞ e^{-zt} q(t) dt` is holomorphic on the open half-plane `c < Re z`. -/
theorem differentiableOn_setIntegral_cexp_neg_mul_mul {q : ℝ → ℂ} {c : ℝ}
    (hq : IntegrableOn (fun t => Real.exp (-c * t) • q t) (Ioi 0)) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * q t)
      {z | c < z.re} := by
  refine differentiableOn_of_hasLaplace_re_gt (f := q) fun z hz => HasLaplace.intro ?_ ?_
  · refine integrable_cexp_neg_mul_smul_of_re_le (s₀ := c) ?_
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => le_of_lt ht) (by simpa using hz.le)
    refine hq.congr (.of_forall fun t => ?_)
    simp [← ofReal_neg, ← ofReal_mul, ← ofReal_exp, Complex.real_smul]
  · simp only [smul_eq_mul, neg_mul]

/-- Differentiability of `q` at `t > 0` gives Dini's condition at `t` for the extension of `q` by
`0` to `(-∞, 0]`. -/
private theorem exists_intervalIntegrable_indicator_sub_div {q : ℝ → ℂ} {t : ℝ} (ht : 0 < t)
    (hm : AEStronglyMeasurable ((Ioi 0).indicator q) volume) (hqt : DifferentiableAt ℝ q t) :
    ∃ δ : ℝ, δ ≠ 0 ∧ IntervalIntegrable (fun v : ℝ =>
      ((Ioi 0).indicator q (t - v) - (Ioi 0).indicator q t) / (v : ℂ)) volume (-δ) δ := by
  obtain ⟨C, -, hC⟩ := hqt.hasDerivAt.isBigO_sub.exists_pos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hC.bound
  have hδ : 0 < min (ε / 2) (t / 2) := by positivity
  refine ⟨min (ε / 2) (t / 2), hδ.ne', ?_⟩
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := max C 0)
    ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne ?_ ?_
  · exact ((hm.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving).sub
      aestronglyMeasurable_const).div₀
      continuous_ofReal.measurable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hv' : |v| ≤ min (ε / 2) (t / 2) := by
      have := uIoc_subset_uIcc hv
      rw [uIcc_of_le (by linarith)] at this
      exact abs_le.mpr ⟨this.1, this.2⟩
    have htv : t - v ∈ Ioi 0 := by
      have := (le_abs_self v).trans (hv'.trans (min_le_right _ _))
      simp only [mem_Ioi]
      linarith
    have hb := hball (y := t - v) (by
      rw [Real.dist_eq, show t - v - t = -v by ring, abs_neg]
      linarith [hv'.trans (min_le_left _ _)])
    rw [indicator_of_mem htv, indicator_of_mem (show t ∈ Ioi 0 from ht), norm_div, norm_real,
      Real.norm_eq_abs, div_le_iff₀ (abs_pos.mpr hv0)]
    rw [show t - v - t = -v by ring, norm_neg, Real.norm_eq_abs] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

/-- **The inversion formula for the Laplace transform** (DLMF 2.4.3). If `e^{-ct} q(t)` is
integrable on `(0, ∞)` and `q` is differentiable at `t > 0`, then for every `σ ≥ c` the
symmetric truncations of the Bromwich integral
`(2πi)⁻¹ ∫_{σ-iη}^{σ+iη} e^{tz} Q(z) dz` of the Laplace transform `Q(z) = ∫₀^∞ e^{-zu} q(u) du`
tend to `q(t)` as `η → ∞`. -/
theorem tendsto_inverseLaplace_of_differentiableAt {q : ℝ → ℂ} {c σ t : ℝ}
    (hq : IntegrableOn (fun t => Real.exp (-c * t) • q t) (Ioi 0)) (hσ : c ≤ σ) (ht : 0 < t)
    (hqt : DifferentiableAt ℝ q t) :
    Tendsto (fun η : ℝ => (2 * π * I)⁻¹ * ∫ y in -η..η,
        cexp (t * (σ + y * I)) * (∫ u in Ioi (0 : ℝ), cexp (-((σ + y * I) * u)) * q u) * I)
      atTop (𝓝 (q t)) := by
  have hσq : IntegrableOn (fun u => Real.exp (-σ * u) • q u) (Ioi 0) := by
    have hq' : Integrable (fun t => Real.exp (-c * t) • q t) (volume.restrict (Ioi 0)) := hq
    refine hq'.norm.mono' ((by fun_prop : Continuous fun u : ℝ => Real.exp (-σ * u))
      |>.aestronglyMeasurable.smul (aestronglyMeasurable_of_integrableOn hq)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa using norm_cexp_neg_mul_mul_le (q := q) (z := σ) hσ (le_of_lt hu)
  have heq : (fun u : ℝ => (Real.exp (-σ * u) : ℂ) * (Ioi 0).indicator q u) =
      (Ioi 0).indicator (fun u => Real.exp (-σ * u) • q u) := by
    funext u
    simp only [Complex.real_smul, indicator_mul_right]
  have hg : Integrable fun u : ℝ => (Real.exp (-σ * u) : ℂ) * (Ioi 0).indicator q u := by
    rw [heq, integrable_indicator_iff measurableSet_Ioi]
    exact hσq
  have hm : AEStronglyMeasurable ((Ioi 0).indicator q) volume := by
    refine ((by fun_prop : Continuous fun u : ℝ => (Real.exp (σ * u) : ℂ)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable).congr (.of_forall fun u => ?_)
    simp only [Pi.mul_apply, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel,
      Real.exp_zero, ofReal_one, one_mul]
  obtain ⟨δ, hδ, hdini⟩ := exists_intervalIntegrable_indicator_sub_div ht hm hqt
  have h := tendsto_truncated_laplaceInv_of_dini hg hδ hdini
  rw [indicator_of_mem (show t ∈ Ioi 0 from ht)] at h
  refine h.congr fun η => ?_
  rw [inv_two_pi_I_mul_intervalIntegral_mul_I, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  have hi : ∫ u : ℝ, cexp (-((σ + y * I) * u)) * (Ioi 0).indicator q u =
      ∫ u in Ioi (0 : ℝ), cexp (-((σ + y * I) * u)) * q u := by
    rw [← integral_indicator measurableSet_Ioi]
    simp only [indicator_mul_right]
  rw [hi, mul_comm, mul_comm (t : ℂ)]

/-- **The Bromwich integral of a complex power.** For `Re α > 0`, `σ > 0` and `t > 0`, the
symmetric truncations of `(2πi)⁻¹ ∫_{σ-iη}^{σ+iη} e^{tz} z^{-α} dz` tend to `t^{α-1}/Γ(α)`. -/
theorem tendsto_inverseLaplace_cpow_neg {α : ℂ} (hα : 0 < α.re) {σ t : ℝ} (hσ : 0 < σ)
    (ht : 0 < t) :
    Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
        ∫ y in -η..η, cexp (t * (σ + y * I)) * (σ + y * I) ^ (-α) * I)
      atTop (𝓝 ((t : ℂ) ^ (α - 1) / Gamma α)) := by
  have hΓ : Gamma α ≠ 0 := Gamma_ne_zero_of_re_pos hα
  have hq : IntegrableOn (fun u => Real.exp (-σ * u) • ((u : ℂ) ^ (α - 1) / Gamma α))
      (Ioi 0) := by
    have h0 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (α - 1) * cexp (-(σ * u)) / Gamma α)
        (Ioi 0) := (integrableOn_cpow_mul_exp_neg_mul_Ioi hα (w := σ) (by simpa using hσ)).div_const
          (Gamma α)
    refine h0.congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp only [Complex.real_smul, ofReal_exp, ofReal_mul, ofReal_neg, neg_mul]
    ring
  have hqt : DifferentiableAt ℝ (fun u : ℝ => (u : ℂ) ^ (α - 1) / Gamma α) t :=
    ((((hasDerivAt_id (t : ℂ)).cpow_const (c := α - 1)
      (ofReal_mem_slitPlane.mpr ht)).comp_ofReal).div_const _).differentiableAt
  refine (tendsto_inverseLaplace_of_differentiableAt hq le_rfl ht hqt).congr fun η => ?_
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  have hint := integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hα (z := σ + y * I) (by simpa using hσ)
  congr 2
  rw [← mul_div_cancel_left₀ ((σ + y * I : ℂ) ^ (-α)) hΓ, ← hint, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  ring

/-- On the closed vertical strip between `Re z = d` and `Re z = e`, the kernel `e^{tz}` is bounded
by `e^{|t| (|d| + |e|)}`. -/
private theorem norm_cexp_mul_le {d e t : ℝ} {z : ℂ} (hz : z.re ∈ [[d, e]]) :
    ‖cexp (t * z)‖ ≤ Real.exp (|t| * (|d| + |e|)) := by
  rw [norm_exp, re_ofReal_mul, Real.exp_le_exp]
  have hx : |z.re| ≤ |d| + |e| := by
    rcases mem_uIcc.mp hz with h | h <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self d, le_abs_self e, neg_abs_le d, neg_abs_le e]
  calc t * z.re ≤ |t| * |z.re| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (abs_nonneg t)

/-- The points `x + iT` with `x` between `d` and `e` tend to infinity in the closed strip between
`Re z = d` and `Re z = e` as `|T| → ∞`. -/
private theorem tendsto_add_mul_I_cocompact_prod (d e : ℝ) :
    Tendsto (fun q : ℝ × ℝ => (q.2 : ℂ) + q.1 * I) (cocompact ℝ ×ˢ 𝓟 [[d, e]])
      (Bornology.cobounded ℂ ⊓ 𝓟 (re ⁻¹' [[d, e]])) := by
  refine tendsto_inf.mpr ⟨tendsto_norm_atTop_iff_cobounded.mp ?_, tendsto_principal.mpr ?_⟩
  · refine tendsto_atTop_mono (fun q => ?_)
      ((tendsto_norm_cocompact_atTop (E := ℝ)).comp tendsto_fst)
    simpa using abs_im_le_norm ((q.2 : ℂ) + q.1 * I)
  · have h : {q : ℝ × ℝ | q.2 ∈ [[d, e]]} ∈ cocompact ℝ ×ˢ 𝓟 [[d, e]] :=
      mem_prod_principal.mpr (univ_mem' fun _ _ hb => hb)
    filter_upwards [h] with q hq
    simpa using hq

/-- Shift of the line of integration, through the residue line shift with no singularities: if
`f` is holomorphic on the closed strip between `Re z = d` and `Re z = e` and tends to `0` at
infinity in it, the symmetric truncations on the two lines differ by a quantity tending to `0`. -/
private theorem tendsto_intervalIntegral_vertical_sub {f : ℂ → ℂ} {d e : ℝ}
    (hd : DifferentiableOn ℂ f (re ⁻¹' [[d, e]]))
    (hf : Tendsto f (Bornology.cobounded ℂ ⊓ 𝓟 (re ⁻¹' [[d, e]])) (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ y in -T..T, f (e + y * I)) - ∫ y in -T..T, f (d + y * I))
      atTop (𝓝 0) := by
  wlog hde : d ≤ e generalizing d e
  · rw [uIcc_comm] at hd hf
    simpa using (this hd hf (le_of_not_ge hde)).neg
  have hS : {t : ℂ | d ≤ t.re ∧ t.re ≤ e} = re ⁻¹' [[d, e]] := by
    ext t; simp [uIcc_of_le hde]
  have hH := Contour.tendsto_intervalIntegral_horizontal (c := e) (d := d)
    (hf.comp (by simpa only [uIcc_comm d e] using tendsto_add_mul_I_cocompact_prod e d))
  have h := Contour.tendsto_intervalIntegral_vertical_sub f hde ∅ (by simp)
    (by simpa [hS] using hd.continuousOn)
    (by simpa using hd.mono fun t ht => by rw [← hS]; exact ⟨ht.1.le, ht.2.le⟩)
    (hH.mono_left atTop_le_cocompact) (hH.mono_left atBot_le_cocompact)
  simpa using h

/-- **The Bromwich integral does not depend on the line.** If `R` is holomorphic on the closed
half-plane `c ≤ Re z` and tends to `0` at infinity in it, then for every real `t` the truncated
Bromwich integrals of `R` on two lines `Re z = d` and `Re z = e` with `c ≤ d, e` differ by a
quantity that tends to `0`. -/
theorem tendsto_inverseLaplace_sub {R : ℂ → ℂ} {c d e : ℝ} (t : ℝ) (hd : c ≤ d) (he : c ≤ e)
    (hR : DifferentiableOn ℂ R {z | c ≤ z.re})
    (hR0 : Tendsto R (Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}) (𝓝 0)) :
    Tendsto (fun η : ℝ =>
      (2 * π * I)⁻¹ * (∫ y in -η..η, cexp (t * (e + y * I)) * R (e + y * I) * I) -
        (2 * π * I)⁻¹ * ∫ y in -η..η, cexp (t * (d + y * I)) * R (d + y * I) * I)
      atTop (𝓝 0) := by
  have hS : re ⁻¹' [[d, e]] ⊆ {z | c ≤ z.re} := fun z hz => (le_min hd he).trans hz.1
  have hb : IsBoundedUnder (· ≤ ·) (Bornology.cobounded ℂ ⊓ 𝓟 (re ⁻¹' [[d, e]]))
      (fun z => ‖cexp (t * z)‖) :=
    isBoundedUnder_of_eventually_le (eventually_inf_principal.mpr (.of_forall fun z hz =>
      norm_cexp_mul_le hz))
  have hf := ((hR0.mono_left (inf_le_inf_left _ (principal_mono.mpr hS))).zero_mul_isBoundedUnder_le
    hb)
  have hdiff : DifferentiableOn ℂ (fun z => R z * cexp (t * z)) (re ⁻¹' [[d, e]]) :=
    (hR.mono hS).mul (by fun_prop : Differentiable ℂ fun z : ℂ => cexp (t * z)).differentiableOn
  have h := (tendsto_intervalIntegral_vertical_sub hdiff hf).const_mul (2 * π : ℂ)⁻¹
  simp only [mul_zero, mul_sub] at h
  simp only [inv_two_pi_I_mul_intervalIntegral_mul_I]
  simpa only [mul_comm (R _)] using h

/-- The truncated Bromwich integrals on a line along which the integrand is integrable tend to the
full integral. -/
private theorem tendsto_inverseLaplace_of_integrable {R : ℂ → ℂ} {σ t : ℝ}
    (h : Integrable fun y : ℝ => cexp (t * (σ + y * I)) * R (σ + y * I)) :
    Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
        ∫ y in -η..η, cexp (t * (σ + y * I)) * R (σ + y * I) * I)
      atTop (𝓝 ((2 * π : ℂ)⁻¹ * ∫ y : ℝ, cexp (t * (σ + y * I)) * R (σ + y * I))) := by
  simp only [inv_two_pi_I_mul_intervalIntegral_mul_I]
  exact (intervalIntegral_tendsto_integral h tendsto_neg_atTop_atBot tendsto_id).const_mul _

/-- A bound `‖R(σ + iy)‖ ≤ C ‖σ + iy‖^{-a}` with `a > 1` and `σ > 0` makes the Bromwich integrand
integrable on the line, with the integral bounded by `e^{tσ} C σ^{1-a} ∫ ‖1 + iy‖^{-a} dy`. -/
private theorem integrable_and_norm_integral_le {R : ℂ → ℂ} {σ C t a : ℝ} (hσ : 0 < σ)
    (ha : 1 < a) (hR : Continuous fun y : ℝ => R (σ + y * I))
    (hb : ∀ y : ℝ, ‖R (σ + y * I)‖ ≤ C * ‖(σ : ℂ) + y * I‖ ^ (-a)) :
    Integrable (fun y : ℝ => cexp (t * (σ + y * I)) * R (σ + y * I)) ∧
      ‖∫ y : ℝ, cexp (t * (σ + y * I)) * R (σ + y * I)‖ ≤
        Real.exp (t * σ) * C * (σ ^ (1 - a) * ∫ y : ℝ, ‖(1 : ℂ) + y * I‖ ^ (-a)) := by
  have hi := (integrable_norm_add_mul_I_rpow_neg ha hσ.ne').const_mul (Real.exp (t * σ) * C)
  have hb' (y : ℝ) : ‖cexp (t * (σ + y * I)) * R (σ + y * I)‖ ≤
      Real.exp (t * σ) * C * ‖(σ : ℂ) + y * I‖ ^ (-a) := by
    rw [norm_mul, norm_exp, mul_assoc]
    have : (t * ((σ : ℂ) + y * I)).re = t * σ := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (hb y) (Real.exp_pos _).le
  refine ⟨hi.mono' ((by fun_prop : Continuous fun y : ℝ =>
    cexp (t * (σ + y * I))).mul hR).aestronglyMeasurable (.of_forall hb'), ?_⟩
  refine (norm_integral_le_of_norm_le hi (.of_forall hb')).trans_eq ?_
  rw [integral_const_mul, integral_norm_add_mul_I_rpow_neg, abs_of_pos hσ]

/-- Along a vertical line `Re z = σ` with `c ≤ σ`, the point `σ + iy` tends to infinity in the
half-plane `c ≤ Re z` as `|y| → ∞`. -/
private theorem tendsto_ofReal_add_mul_I_cocompact {c σ : ℝ} (hσ : c ≤ σ) :
    Tendsto (fun y : ℝ => (σ : ℂ) + y * I) (cocompact ℝ)
      (Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}) := by
  refine tendsto_inf.mpr ⟨tendsto_norm_atTop_iff_cobounded.mp ?_,
    tendsto_principal.mpr (.of_forall fun y => by simpa using hσ)⟩
  refine tendsto_atTop_mono (fun y => ?_) (tendsto_norm_cocompact_atTop (E := ℝ))
  simpa using abs_im_le_norm ((σ : ℂ) + y * I)

/-- **Inverse Laplace transforms of absolutely integrable decay.** Let `R` be holomorphic on the
closed half-plane `c ≤ Re z` with `R(z) = O(‖z‖^{-a})` at infinity there, for some `a > 1`. Then
the Bromwich integral `q(t)` of `R` exists for every `t > 0` and does not depend on the line
`Re z = σ ≥ c`, and `q(t) = O(t^{a-1})` as `t → 0+`. -/
theorem exists_inverseLaplace_isBigO_of_one_lt {R : ℂ → ℂ} {c a : ℝ} (ha : 1 < a)
    (hR : DifferentiableOn ℂ R {z | c ≤ z.re})
    (hRa : R =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => ‖z‖ ^ (-a)) :
    ∃ q : ℝ → ℂ,
      (∀ t : ℝ, 0 < t → ∀ σ : ℝ, c ≤ σ → Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
          ∫ y in -η..η, cexp (t * (σ + y * I)) * R (σ + y * I) * I) atTop (𝓝 (q t))) ∧
      q =O[𝓝[>] 0] fun t => t ^ (a - 1) := by
  obtain ⟨C, -, hC⟩ := hRa.exists_pos
  have hb := hC.bound
  rw [eventually_inf_principal, hasBasis_cobounded_norm.eventually_iff] at hb
  obtain ⟨K, -, hK⟩ := hb
  set S := max c (max K 1)
  have hcS : c ≤ S := le_max_left _ _
  have hKS : K ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hS : 0 < S := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hlarge (σ : ℝ) (hσ : S ≤ σ) (t : ℝ) := by
    refine integrable_and_norm_integral_le (C := C) (t := t) (hS.trans_le hσ) ha
      (hR.continuousOn.comp_continuous (by fun_prop) fun y => by simpa using hcS.trans hσ)
      fun y => ?_
    have hn : σ ≤ ‖(σ : ℂ) + y * I‖ := by
      simpa [abs_of_pos (hS.trans_le hσ)] using abs_re_le_norm ((σ : ℂ) + y * I)
    have h := hK (hKS.trans (hσ.trans hn)) (show c ≤ ((σ : ℂ) + y * I).re by
      simpa using hcS.trans hσ)
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at h
  have hR0 : Tendsto R (Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}) (𝓝 0) :=
    hRa.trans_tendsto ((tendsto_rpow_neg_atTop (by linarith)).comp
      (tendsto_norm_cobounded_atTop.mono_left inf_le_left))
  let q : ℝ → ℂ := fun t => (2 * π : ℂ)⁻¹ * ∫ y : ℝ, cexp (t * (S + y * I)) * R (S + y * I)
  have hspec (t : ℝ) (σ : ℝ) (hσ : c ≤ σ) : Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (σ + y * I)) * R (σ + y * I) * I) atTop (𝓝 (q t)) := by
    have h := (tendsto_inverseLaplace_of_integrable (hlarge S le_rfl t).1).add
      (tendsto_inverseLaplace_sub t hcS hσ hR hR0)
    rw [add_zero] at h
    exact h.congr fun η => add_sub_cancel _ _
  refine ⟨q, fun t _ σ hσ => hspec t σ hσ, IsBigO.of_bound (‖(2 * π : ℂ)⁻¹‖ * Real.exp 1 * C *
    ∫ y : ℝ, ‖(1 : ℂ) + y * I‖ ^ (-a)) ?_⟩
  filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually_ge_atTop S] with t
    (ht : 0 < t) hSt
  have hqt : q t = (2 * π : ℂ)⁻¹ * ∫ y : ℝ, cexp (t * (t⁻¹ + y * I)) * R (t⁻¹ + y * I) :=
    tendsto_nhds_unique (hspec t t⁻¹ (hcS.trans hSt))
      (tendsto_inverseLaplace_of_integrable (hlarge t⁻¹ hSt t).1)
  rw [hqt, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  calc _ ≤ ‖(2 * π : ℂ)⁻¹‖ * (Real.exp (t * t⁻¹) * C * ((t⁻¹) ^ (1 - a) *
        ∫ y : ℝ, ‖(1 : ℂ) + y * I‖ ^ (-a))) :=
        mul_le_mul_of_nonneg_left (hlarge t⁻¹ hSt t).2 (norm_nonneg _)
    _ = _ := by
      rw [mul_inv_cancel₀ ht.ne', Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_sub]
      ring

/-- **Integration by parts in the Bromwich integral.** Let `R` be holomorphic at every point of
the line `Re z = σ` and tend to `0` along it, and let `t ≠ 0`. If the truncated Bromwich
integrals of `R′` tend to `L`, then those of `R` tend to `-L / t`. -/
theorem tendsto_inverseLaplace_of_deriv {R : ℂ → ℂ} {σ t : ℝ} {L : ℂ} (ht : t ≠ 0)
    (hR : ∀ y : ℝ, AnalyticAt ℂ R (σ + y * I))
    (hzero : Tendsto (fun y : ℝ => R (σ + y * I)) (cocompact ℝ) (𝓝 0))
    (hlim : Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (σ + y * I)) * deriv R (σ + y * I) * I) atTop (𝓝 L)) :
    Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (σ + y * I)) * R (σ + y * I) * I) atTop (𝓝 (-L / t)) := by
  simp only [inv_two_pi_I_mul_intervalIntegral_mul_I] at hlim ⊢
  set c : ℂ := (2 * π : ℂ)⁻¹
  set u : ℝ → ℂ := fun y => cexp (t * (σ + y * I)) with hu_def
  set v : ℝ → ℂ := fun y => R (σ + y * I)
  have hu (y : ℝ) : HasDerivAt u (t * I * u y) y := by
    have h := (((((hasDerivAt_id (y : ℂ)).mul_const I).const_add (σ : ℂ)).const_mul
      (t : ℂ)).comp_ofReal).cexp
    simp only [id] at h
    convert h using 1
    simp only [hu_def]
    ring
  have hv (y : ℝ) : HasDerivAt v (I * deriv R (σ + y * I)) y := by
    have h := ((hR y).differentiableAt.hasDerivAt.comp (y : ℂ)
      (((hasDerivAt_id (y : ℂ)).mul_const I).const_add (σ : ℂ))).comp_ofReal
    simp only [id, Function.comp_def] at h
    convert h using 1
    ring
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun y => (hu y).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun y => (hv y).continuousAt
  have hdc : Continuous fun y : ℝ => deriv R (σ + y * I) :=
    continuous_iff_continuousAt.mpr fun y => ContinuousAt.comp (g := deriv R)
      (f := fun y : ℝ => (σ : ℂ) + y * I) (hR y).deriv.continuousAt (by fun_prop)
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  have he (T : ℝ) : c * ∫ y in -T..T, u y * v y =
      (c * (u T * v T - u (-T) * v (-T)) / I - c * ∫ y in -T..T, u y * deriv R (σ + y * I)) /
        t := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := -T) (b := T)
      huc.continuousOn hvc.continuousOn (fun y _ => hu y) (fun y _ => hv y)
      ((continuous_const.mul huc).intervalIntegrable _ _)
      ((continuous_const.mul hdc).intervalIntegrable _ _)
    have h₁ : (fun y : ℝ => u y * (I * deriv R (σ + y * I))) =
        fun y : ℝ => I * (u y * deriv R (σ + y * I)) := by
      funext y
      ring
    have h₂ : (fun y : ℝ => t * I * u y * v y) = fun y : ℝ => (t * I) * (u y * v y) := by
      funext y
      ring
    rw [h₁, h₂, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    rw [eq_div_iff htc, div_eq_mul_inv, inv_I]
    linear_combination (-c * I) * h + (c * (∫ y in -T..T, u y * deriv R (σ + y * I)) +
      c * t * ∫ y in -T..T, u y * v y) * I_sq
  have hzero' : Tendsto (fun y => u y * v y) (cocompact ℝ) (𝓝 0) := by
    refine isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of_eventually_le
      (a := Real.exp (t * σ)) (.of_forall fun y => ?_)) hzero
    simp [u, norm_exp]
  have hb := (hzero'.mono_left atTop_le_cocompact).sub
    ((hzero'.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot)
  have h := (((hb.const_mul c).div_const I).sub hlim).div_const (t : ℂ)
  simp only [sub_self, mul_zero, zero_div, zero_sub] at h
  exact h.congr fun T => (he T).symm

/-- **Inverse Laplace transforms of power decay.** Let `R` be holomorphic on a neighbourhood of
the closed half-plane `c ≤ Re z`, with `R(z) = O(‖z‖^{-a})` and `R′(z) = O(‖z‖^{-a-1})` at
infinity there, for some `a > 0`. Then the Bromwich integral `q(t)` of `R` exists for every
`t > 0` and does not depend on the line `Re z = σ ≥ c`, and `q(t) = O(t^{a-1})` as `t → 0+`. -/
theorem exists_inverseLaplace_isBigO_of_deriv {R : ℂ → ℂ} {c a : ℝ} (ha : 0 < a)
    (hR : AnalyticOnNhd ℂ R {z | c ≤ z.re})
    (hRa : R =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => ‖z‖ ^ (-a))
    (hRd : deriv R =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => ‖z‖ ^ (-(a + 1))) :
    ∃ q : ℝ → ℂ,
      (∀ t : ℝ, 0 < t → ∀ σ : ℝ, c ≤ σ → Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
          ∫ y in -η..η, cexp (t * (σ + y * I)) * R (σ + y * I) * I) atTop (𝓝 (q t))) ∧
      q =O[𝓝[>] 0] fun t => t ^ (a - 1) := by
  obtain ⟨qD, hqD, hbD⟩ := exists_inverseLaplace_isBigO_of_one_lt (by linarith : 1 < a + 1)
    hR.deriv.differentiableOn hRd
  have hR0 : Tendsto R (Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}) (𝓝 0) :=
    hRa.trans_tendsto ((tendsto_rpow_neg_atTop ha).comp
      (tendsto_norm_cobounded_atTop.mono_left inf_le_left))
  refine ⟨fun t => -qD t / t, fun t ht σ hσ => ?_, ?_⟩
  · exact tendsto_inverseLaplace_of_deriv ht.ne' (fun y => hR _ (by simpa using hσ))
      (hR0.comp (tendsto_ofReal_add_mul_I_cocompact hσ)) (hqD t ht σ hσ)
  · obtain ⟨B, -, hB⟩ := hbD.exists_pos
    refine IsBigO.of_bound B ?_
    filter_upwards [self_mem_nhdsWithin, hB.bound] with t (ht : 0 < t) hbt
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), add_sub_cancel_right] at hbt
    rw [norm_div, norm_neg, norm_real, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), div_le_iff₀ ht,
      mul_assoc, ← Real.rpow_add_one ht.ne', sub_add_cancel]
    exact hbt

/-- Truncated Bromwich integrals are linear: subtracting a finite sum of functions continuous on
the line commutes with the truncated integral. -/
private theorem inverseLaplace_sub_sum {Q : ℂ → ℂ} {P : ℕ → ℂ → ℂ} {σ t : ℝ}
    (hQ : Continuous fun y : ℝ => Q (σ + y * I))
    (hP : ∀ s, Continuous fun y : ℝ => P s (σ + y * I)) (N : ℕ) (η : ℝ) :
    (2 * π * I)⁻¹ * ∫ y in -η..η, cexp (t * (σ + y * I)) *
        (Q (σ + y * I) - ∑ s ∈ Finset.range N, P s (σ + y * I)) * I =
      (2 * π * I)⁻¹ * (∫ y in -η..η, cexp (t * (σ + y * I)) * Q (σ + y * I) * I) -
        ∑ s ∈ Finset.range N,
          (2 * π * I)⁻¹ * ∫ y in -η..η, cexp (t * (σ + y * I)) * P s (σ + y * I) * I := by
  have hc (f : ℝ → ℂ) (hf : Continuous f) :
      Continuous fun y : ℝ => cexp (t * (σ + y * I)) * f y * I :=
    ((by fun_prop : Continuous fun y : ℝ => cexp (t * (σ + y * I))).mul hf).mul continuous_const
  simp only [mul_sub, Finset.mul_sum, sub_mul, Finset.sum_mul]
  rw [intervalIntegral.integral_sub ((hc _ hQ).intervalIntegrable _ _)
    ((continuous_finsetSum _ fun s _ => hc _ (hP s)).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum fun s _ => (hc _ (hP s)).intervalIntegrable _ _,
    mul_sub, Finset.mul_sum]

/-- The Bromwich integral of `Γ(α) b z^{-α}` is `b t^{α-1}` for `Re α > 0`, `σ > 0`, `t > 0`. -/
private theorem tendsto_inverseLaplace_cpow_neg_mul {α b : ℂ} (hα : 0 < α.re) {σ t : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) :
    Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (σ + y * I)) * ((σ + y * I) ^ (-α) * (Gamma α * b)) * I)
      atTop (𝓝 (b * (t : ℂ) ^ (α - 1))) := by
  have h := (tendsto_inverseLaplace_cpow_neg hα hσ ht).const_mul (Gamma α * b)
  have hΓ := Gamma_ne_zero_of_re_pos hα
  rw [show Gamma α * b * ((t : ℂ) ^ (α - 1) / Gamma α) = b * (t : ℂ) ^ (α - 1) by
    field_simp] at h
  refine h.congr fun η => ?_
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
  congr 2
  funext y
  ring

/-- The remainder after `N` terms of an expansion `∑ Γ(α_s) a_s z^{-α_s}`, on a half-plane
`c ≤ Re z` with `c > 0`, has a Bromwich integral of order `t^{Re α_N - 1}` as `t → 0+`. -/
private theorem exists_inverseLaplace_sub_sum {Q : ℂ → ℂ} {c : ℝ} {α a : ℕ → ℂ} {N : ℕ}
    (hc : 0 < c) (hQ : AnalyticOnNhd ℂ Q {z | c ≤ z.re}) (hαN : 0 < (α N).re)
    (hexp : (fun z => Q z - ∑ s ∈ Finset.range N, z ^ (-α s) * (Gamma (α s) * a s))
      =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => z ^ (-α N))
    (hexp' : (fun z => deriv Q z -
        ∑ s ∈ Finset.range N, z ^ (-α s - 1) * -(α s * Gamma (α s) * a s))
      =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => z ^ (-α N - 1)) :
    ∃ qN : ℝ → ℂ,
      (∀ t : ℝ, 0 < t → ∀ σ : ℝ, c ≤ σ → Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
          ∫ y in -η..η, cexp (t * (σ + y * I)) * (Q (σ + y * I) - ∑ s ∈ Finset.range N,
            (σ + y * I) ^ (-α s) * (Gamma (α s) * a s)) * I) atTop (𝓝 (qN t))) ∧
      qN =O[𝓝[>] 0] fun t => t ^ ((α N).re - 1) := by
  have hslit {z : ℂ} (hz : c ≤ z.re) : z ∈ slitPlane := Or.inl (hc.trans_le hz)
  have hRd {z : ℂ} (hz : c ≤ z.re) :
      deriv (fun w => Q w - ∑ s ∈ Finset.range N, w ^ (-α s) * (Gamma (α s) * a s)) z =
        deriv Q z - ∑ s ∈ Finset.range N, z ^ (-α s - 1) * -(α s * Gamma (α s) * a s) := by
    refine ((hQ z hz).differentiableAt.hasDerivAt.sub
      (HasDerivAt.fun_sum fun s _ => ?_)).deriv
    convert ((hasDerivAt_id' z).cpow_const (c := -α s) (hslit hz)).mul_const
      (Gamma (α s) * a s) using 1
    ring
  have hRa : AnalyticOnNhd ℂ
      (fun w => Q w - ∑ s ∈ Finset.range N, w ^ (-α s) * (Gamma (α s) * a s)) {z | c ≤ z.re} :=
    hQ.fun_sub fun z hz => Finset.analyticAt_fun_sum _ fun s _ =>
      (analyticAt_id.cpow analyticAt_const (hslit hz)).mul analyticAt_const
  have h1 : (fun w => Q w - ∑ s ∈ Finset.range N, w ^ (-α s) * (Gamma (α s) * a s))
      =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => ‖z‖ ^ (-(α N).re) := by
    have h := hexp.trans (isBigO_cpow_rpow isBoundedUnder_const)
    rwa [neg_re] at h
  have h2 : deriv (fun w => Q w - ∑ s ∈ Finset.range N, w ^ (-α s) * (Gamma (α s) * a s))
      =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => ‖z‖ ^ (-((α N).re + 1)) := by
    have h := hexp'.trans (isBigO_cpow_rpow isBoundedUnder_const)
    rw [sub_re, neg_re, one_re, ← neg_add'] at h
    refine h.congr' ?_ EventuallyEq.rfl
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    exact (hRd hz).symm
  obtain ⟨qN, h3, h4⟩ := exists_inverseLaplace_isBigO_of_deriv hαN hRa h1 h2
  exact ⟨qN, h3, h4⟩

end TauCeti

namespace Asymptotics

open TauCeti

/-- **Inverse Laplace transforms of asymptotic expansions** (DLMF 2.4.4–2.4.5), for exponents
with positive real parts. Let `Q` be holomorphic on a neighbourhood of the closed half-plane
`c ≤ Re z`, with `Q(z) ∼ ∑ Γ(α_s) a_s z^{-α_s}` and `Q′(z) ∼ -∑ α_s Γ(α_s) a_s z^{-α_s-1}` as
`z → ∞` in that half-plane, in the sense of `Asymptotics.HasAsymptoticExpansion`, where every
`Re α_s` is positive. Then the Bromwich integral `q(t)` of `Q` exists for every `t > 0`, does not
depend on the line `Re z = σ ≥ c`, and `q(t) - ∑_{s<N} a_s t^{α_s - 1} = O(t^{Re α_N - 1})` as
`t → 0+`, for every `N`. -/
theorem exists_inverseLaplace_hasExpansion_of_re_pos {Q : ℂ → ℂ} {c : ℝ} {α a : ℕ → ℂ}
    (hQ : ∃ U : Set ℂ, IsOpen U ∧ {z | c ≤ z.re} ⊆ U ∧ DifferentiableOn ℂ Q U)
    (hα : ∀ s, 0 < (α s).re)
    (hexp : HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re})
      (fun s z => z ^ (-α s)) (fun s => Gamma (α s) * a s) Q)
    (hexp' : HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re})
      (fun s z => z ^ (-α s - 1)) (fun s => -(α s * Gamma (α s) * a s)) (deriv Q)) :
    ∃ q : ℝ → ℂ,
      (∀ t : ℝ, 0 < t → ∀ σ : ℝ, c ≤ σ → Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
          ∫ y in -η..η, cexp (t * (σ + y * I)) * Q (σ + y * I) * I) atTop (𝓝 (q t))) ∧
      ∀ N, (fun t : ℝ => q t - ∑ s ∈ Finset.range N, a s * (t : ℂ) ^ (α s - 1))
        =O[𝓝[>] 0] fun t => t ^ ((α N).re - 1) := by
  obtain ⟨U, hU, hcU, hQU⟩ := hQ
  rw [hasAsymptoticExpansion_iff] at hexp hexp'
  simp only [smul_eq_mul] at hexp hexp'
  have hQa (c' : ℝ) (hc' : c ≤ c') : AnalyticOnNhd ℂ Q {z | c' ≤ z.re} :=
    fun z hz => hQU.analyticOnNhd hU z (hcU (hc'.trans hz))
  have h10 : Q =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => ‖z‖ ^ (-(α 0).re) := by
    have h := (hexp 0).trans (isBigO_cpow_rpow isBoundedUnder_const)
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, neg_re] using h
  have h20 : deriv Q =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}]
      fun z => ‖z‖ ^ (-((α 0).re + 1)) := by
    have h := (hexp' 0).trans (isBigO_cpow_rpow isBoundedUnder_const)
    rw [sub_re, neg_re, one_re, ← neg_add'] at h
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero] using h
  obtain ⟨q, hq, -⟩ := exists_inverseLaplace_isBigO_of_deriv (hα 0) (hQa c le_rfl) h10 h20
  refine ⟨q, hq, fun N => ?_⟩
  -- the remainder after `N` terms is treated on the half-plane `c' ≤ Re z`, with `c' = max c 1`
  obtain ⟨c', hcc', hc'0⟩ : ∃ c' : ℝ, c ≤ c' ∧ 0 < c' :=
    ⟨max c 1, le_max_left _ _, zero_lt_one.trans_le (le_max_right _ _)⟩
  have hl : Bornology.cobounded ℂ ⊓ 𝓟 {z | c' ≤ z.re} ≤
      Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re} :=
    inf_le_inf_left _ (principal_mono.mpr fun z hz => hcc'.trans hz)
  obtain ⟨qN, hqN, hbN⟩ := exists_inverseLaplace_sub_sum hc'0 (hQa c' hcc') (hα N)
    ((hexp N).mono hl) ((hexp' N).mono hl)
  have hcont {F : ℂ → ℂ} (hF : ∀ y : ℝ, ContinuousAt F (c' + y * I)) :
      Continuous fun y : ℝ => F (c' + y * I) :=
    continuous_iff_continuousAt.mpr fun y => ContinuousAt.comp (g := F)
      (f := fun y : ℝ => (c' : ℂ) + y * I) (hF y) (by fun_prop)
  have hslit (y : ℝ) : (c' : ℂ) + y * I ∈ slitPlane := Or.inl (by simpa using hc'0)
  have he (t : ℝ) (ht : 0 < t) :
      q t - ∑ s ∈ Finset.range N, a s * (t : ℂ) ^ (α s - 1) = qN t := by
    refine tendsto_nhds_unique ?_ (hqN t ht c' le_rfl)
    refine ((hq t ht c' hcc').sub (tendsto_finsetSum _ fun s _ =>
      tendsto_inverseLaplace_cpow_neg_mul (hα s) hc'0 ht)).congr fun η => ?_
    exact (inverseLaplace_sub_sum (P := fun s z => z ^ (-α s) * (Gamma (α s) * a s))
      (hcont fun y => (hQa c' hcc' _ (by simp)).continuousAt)
      (fun s => hcont (F := fun z => z ^ (-α s) * (Gamma (α s) * a s)) fun y =>
        ((continuousAt_id.cpow continuousAt_const (hslit y)).mul continuousAt_const)) N η).symm
  exact hbN.congr' (eventually_nhdsWithin_of_forall fun t ht => (he t ht).symm)
    EventuallyEq.rfl

/-- **Inverse Laplace transforms of asymptotic expansions** (DLMF 2.4.4–2.4.5). Let `Q` be
holomorphic on a neighbourhood of the closed half-plane `c ≤ Re z`, with
`Q(z) ∼ ∑ Γ(α_s) a_s z^{-α_s}` and `Q′(z) ∼ -∑ α_s Γ(α_s) a_s z^{-α_s-1}` as `z → ∞` in that
half-plane, where `Re α_0 > 0` and the real parts `Re α_s` strictly increase. Then the Bromwich
integral `q(t)` of `Q` exists for every `t > 0`, does not depend on the line `Re z = σ ≥ c`, and
`q(t) - ∑_{s<N} a_s t^{α_s - 1} = O(t^{Re α_N - 1})` as `t → 0+`, for every `N`. -/
theorem exists_inverseLaplace_hasExpansion {Q : ℂ → ℂ} {c : ℝ} {α a : ℕ → ℂ}
    (hQ : ∃ U : Set ℂ, IsOpen U ∧ {z | c ≤ z.re} ⊆ U ∧ DifferentiableOn ℂ Q U)
    (hα0 : 0 < (α 0).re) (hα : StrictMono fun s => (α s).re)
    (hexp : HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re})
      (fun s z => z ^ (-α s)) (fun s => Gamma (α s) * a s) Q)
    (hexp' : HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re})
      (fun s z => z ^ (-α s - 1)) (fun s => -(α s * Gamma (α s) * a s)) (deriv Q)) :
    ∃ q : ℝ → ℂ,
      (∀ t : ℝ, 0 < t → ∀ σ : ℝ, c ≤ σ → Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
          ∫ y in -η..η, cexp (t * (σ + y * I)) * Q (σ + y * I) * I) atTop (𝓝 (q t))) ∧
      ∀ N, (fun t : ℝ => q t - ∑ s ∈ Finset.range N, a s * (t : ℂ) ^ (α s - 1))
        =O[𝓝[>] 0] fun t => t ^ ((α N).re - 1) :=
  exists_inverseLaplace_hasExpansion_of_re_pos hQ
    (fun s => hα0.trans_le (hα.monotone (Nat.zero_le s))) hexp hexp'

end Asymptotics
