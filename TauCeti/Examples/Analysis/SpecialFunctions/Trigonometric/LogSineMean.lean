/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Oscillation of a long-time mean

A horizontally constant observable in Rayleigh–Bénard convection already illustrates why
long-time averages use a limsup. For the signal `sin (log (1 + t))`, sampling at exponentially
spaced times preserves the phase. The phases `3π/4` and `-π/4` detect the upper and lower limits.
-/

public section

open Real Filter Set Topology

namespace TauCeti.LogSineMean

/-- The primitive evaluated at a terminal time parametrized by its logarithmic phase. -/
theorem integral (s : ℝ) :
    (∫ t in (0 : ℝ)..exp s - 1, sin (log (1 + t))) =
      exp s * (sin s - cos s) / 2 + 1 / 2 := by
  have hp : ∀ t ∈ uIcc (0 : ℝ) (exp s - 1), 0 < 1 + t := by
    intro t ht
    rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1, exp_pos s]
  let F := fun t : ℝ ↦ (1 + t) * (sin (log (1 + t)) - cos (log (1 + t))) / 2
  have hd : ∀ t ∈ uIcc (0 : ℝ) (exp s - 1), HasDerivAt F (sin (log (1 + t))) t := by
    intro t ht
    have h := (hasDerivAt_id' t).const_add (1 : ℝ)
    have hn := (hp t ht).ne'
    have hl := h.log hn
    convert (h.mul (hl.sin.sub hl.cos)).div_const 2 using 1
    simp only [Pi.sub_apply]
    field_simp
    ring
  have hc : ContinuousOn (fun t : ℝ ↦ sin (log (1 + t))) (uIcc 0 (exp s - 1)) :=
    continuous_sin.comp_continuousOn <|
      (continuous_const.add continuous_id').continuousOn.log (fun t ht ↦ (hp t ht).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp [F, show 1 + (exp s - 1) = exp s by ring]
  ring

/-- The time mean in the extended reals, so that its order limits always exist. -/
noncomputable def mean (T : ℝ) : EReal :=
  ↑(⨍ t in (0 : ℝ)..T, sin (log (1 + t)))

/-- The running mean as a normalized integral, including the degenerate interval at zero. -/
theorem mean_eq_integral_div (T : ℝ) :
    mean T = ↑((∫ t in (0 : ℝ)..T, sin (log (1 + t))) / T) := by
  rw [mean, interval_average_eq_div, sub_zero]

private noncomputable def envelope (a T : ℝ) : EReal :=
  ↑(a + (a + 1 / 2) / T)

private theorem envelope_tendsto (a : ℝ) : Tendsto (envelope a) atTop (𝓝 (a : EReal)) := by
  apply EReal.tendsto_coe.mpr
  simpa using (tendsto_const_nhds (x := a)).add
    ((tendsto_const_nhds (x := a + 1 / 2)).div_atTop tendsto_id)

private theorem mean_eq :
    ∀ᶠ T in atTop, mean T = envelope ((sin (log (1 + T)) - cos (log (1 + T))) / 2) T := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have h := integral (log (1 + T))
  rw [exp_log (by positivity), add_sub_cancel_left] at h
  unfold envelope
  rw [mean_eq_integral_div, h]
  congr 1
  field_simp
  ring

private theorem bounds :
    ∀ᶠ T in atTop, envelope (-(√2 / 2)) T ≤ mean T ∧ mean T ≤ envelope (√2 / 2) T := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), mean_eq] with T hT he
  rw [he]
  have hm : Monotone (fun a ↦ envelope a T) := by
    intro a b hab
    exact EReal.coe_le_coe_iff.mpr (add_le_add hab
      (div_le_div_of_nonneg_right (add_le_add_left hab _) hT.le))
  set x := log (1 + T)
  have h : |sin x - cos x| ≤ √2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _), sq_abs, sq_sqrt (by norm_num)]
    nlinarith [sin_sq_add_cos_sq x, sq_nonneg (sin x + cos x)]
  exact ⟨hm (by linarith [(abs_le.mp h).1]), hm (by linarith [(abs_le.mp h).2])⟩

private theorem phase (s : ℝ) :
    ∃ v : ℕ → ℝ, Tendsto v atTop atTop ∧
      Tendsto (mean ∘ v) atTop (𝓝 (↑((sin s - cos s) / 2) : EReal)) := by
  let v := fun n : ℕ ↦ exp (s + n * (2 * π)) - 1
  have hv : Tendsto v atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) (tendsto_exp_atTop.comp
      (tendsto_atTop_add_const_left _ s
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2 * π))))
  refine ⟨v, hv, ((envelope_tendsto ((sin s - cos s) / 2)).comp hv).congr' ?_⟩
  filter_upwards [hv.eventually mean_eq] with n hn
  rw [Function.comp_apply, Function.comp_apply, hn,
    show 1 + v n = exp (s + n * (2 * π)) by unfold v; ring,
    log_exp, sin_add_nat_mul_two_pi, cos_add_nat_mul_two_pi]

/-- The upper time average equals `√2 / 2`. -/
theorem limsup_mean : limsup mean atTop = ↑(√2 / 2) := by
  obtain ⟨v, hv, h⟩ := phase (π - π / 4)
  rw [sin_pi_sub, cos_pi_sub, sin_pi_div_four, cos_pi_div_four,
    show (√2 / 2 - -(√2 / 2)) / 2 = √2 / 2 by ring] at h
  exact le_antisymm ((limsup_le_limsup (bounds.mono fun _ hT ↦ hT.2)).trans_eq
    (envelope_tendsto _).limsup_eq) (h.limsup_eq ▸ hv.limsup_comp_le_limsup (u := mean))

/-- The lower time average equals `-(√2 / 2)`. -/
theorem liminf_mean : liminf mean atTop = ↑(-(√2 / 2)) := by
  obtain ⟨v, hv, h⟩ := phase (-(π / 4))
  rw [sin_neg, cos_neg, sin_pi_div_four, cos_pi_div_four,
    show (-(√2 / 2) - √2 / 2) / 2 = -(√2 / 2) by ring] at h
  exact le_antisymm ((hv.liminf_le_liminf_comp (u := mean)).trans_eq h.liminf_eq)
    ((envelope_tendsto _).liminf_eq.ge.trans (liminf_le_liminf (bounds.mono fun _ hT ↦ hT.1)))

/-- The time mean has no limit, even allowing infinite values. -/
theorem not_tendsto_mean (a : EReal) : ¬Tendsto mean atTop (𝓝 a) := by
  intro h
  have he := h.liminf_eq.trans h.limsup_eq.symm
  rw [liminf_mean, limsup_mean, EReal.coe_eq_coe_iff] at he
  exact (neg_lt_self (by positivity : 0 < √2 / 2)).ne he

end TauCeti.LogSineMean
