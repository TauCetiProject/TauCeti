/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Space
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Truncation
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Measure.Haar.Average

/-!
# Logarithms of the norm and mean oscillation

On a finite-dimensional real normed space `E` of dimension `n ≥ 1` with an additive Haar
measure `μ`, the function `x ↦ log ‖x‖` is the basic example separating the space of functions of
bounded mean oscillation from the bounded functions and from the functions of vanishing mean
oscillation:

* it has bounded mean oscillation, with `‖log ‖·‖‖_{BMO} ≤ 2 · 3ⁿ`
  (`TauCeti.bmoSeminorm_log_norm_le`, `TauCeti.memBMO_log_norm`);
* it is not essentially bounded, not even on a neighbourhood of the origin
  (`TauCeti.not_memLp_top_log_norm_restrict`, `TauCeti.not_memLp_top_log_norm`), so the inclusion
  `L^∞ ⊆ BMO` of `MeasureTheory.MemLp.memBMO` is strict;
* its mean oscillation on every ball centred at the origin is at least `log 2 / (2 · 8ⁿ)`, however
  small the ball (`TauCeti.ofReal_le_setLAverage_enorm_log_norm_sub_setAverage_ball_zero`), so it
  does not have vanishing mean oscillation (`TauCeti.not_memVMO_log_norm`).

One more logarithm separates the functions of vanishing mean oscillation from the bounded ones.
The function `log (1 + log⁺ ‖x‖⁻¹)`, which vanishes for `‖x‖ ≥ 1` and near the origin is
`log log (1 / ‖x‖)` up to a bounded error:

* has vanishing mean oscillation (`TauCeti.memVMO_log_one_add_posLog_norm_inv`);
* tends to `∞` at the origin (`TauCeti.tendsto_log_one_add_posLog_norm_inv`), so in positive
  dimension it is not essentially bounded (`TauCeti.not_memLp_top_log_one_add_posLog_norm_inv`).

## Main declarations

* `TauCeti.setLIntegral_enorm_log_norm_sub_log_le`: `∫_{B(0, R)} |log ‖y‖ - log R| ≤ μ(B(0, R))`.
* `TauCeti.bmoSeminorm_log_norm_le`, `TauCeti.memBMO_log_norm`: `log ‖·‖` has bounded mean
  oscillation.
* `TauCeti.not_memLp_top_log_norm_restrict`, `TauCeti.not_memLp_top_log_norm`: `log ‖·‖` is not
  essentially bounded near the origin, nor on the whole space.
* `TauCeti.ofReal_le_setLAverage_enorm_log_norm_sub_setAverage_ball_zero`,
  `TauCeti.not_memVMO_log_norm`: `log ‖·‖` does not have vanishing mean oscillation.
* `TauCeti.setLAverage_enorm_log_norm_sub_setAverage_ball_zero_eq`: the mean oscillation of
  `log ‖·‖` on `B(0, r)` does not depend on `r > 0`.
* `TauCeti.memBMO_posLog_norm_inv`: `log⁺ ‖·‖⁻¹` has bounded mean oscillation.
* `TauCeti.memVMO_log_one_add_posLog_norm_inv`,
  `TauCeti.not_memLp_top_log_one_add_posLog_norm_inv`: `log (1 + log⁺ ‖·‖⁻¹)` has vanishing mean
  oscillation and is not essentially bounded.
* `TauCeti.VMO.ne_top`, `TauCeti.BMO.ofLpTop_not_surjective`: for a nontrivial complete codomain,
  `log ‖·‖` times a unit vector shows that the space `TauCeti.VMO` is a proper subspace of
  `TauCeti.BMO`, and that the map `TauCeti.BMO.ofLpTop` from `L^∞` to BMO is not surjective.

## The bounds

The upper bound distinguishes two kinds of balls `B = B(c, r)`. If `‖c‖ ≥ 2r`, the ball stays
away from the origin and `‖y‖ / ‖c‖` lies between `1/2` and `3/2` on it, so `log ‖·‖` differs from
the constant `log ‖c‖` by at most `1` there. Otherwise `B ⊆ B(0, 3r)`, and the layer cake formula
computes the mean of `log (3r / ‖y‖)` over `B(0, 3r)`: its superlevel set at height `t > 0` lies in
the ball `B(0, 3r e^{-t})`, of measure at most `e^{-t} μ(B(0, 3r))`, so the mean is at most `1`, and
the mean over `B` is at most `μ(B(0, 3r)) / μ(B) = 3ⁿ` times as large. Replacing the constant by
the average of `log ‖·‖` over `B` costs a factor `2`.

The lower bound is scale invariant. The ball `B(0, r)` contains two balls of radius `r / 8`, each
of measure `8⁻ⁿ μ(B(0, r))`, one on which `log ‖·‖ < log (r / 4)` and one on which
`log ‖·‖ > log (r / 2)`. No constant is within `log 2 / 2` of both ranges.

The vanishing mean oscillation of `log (1 + L)`, `L = log⁺ ‖·‖⁻¹`, comes from the slow growth of
the outer logarithm rather than from a bound on balls. `L` has bounded mean oscillation, as a
`1`-Lipschitz function of `log ‖·‖`. Its truncation `min L n` agrees away from the origin with the
continuous compactly supported function `log⁺ (max ‖·‖ e⁻ⁿ)⁻¹`, so `log (1 + min L n)` has
vanishing mean oscillation. What remains,
`log (1 + L) - log (1 + min L n) = log⁺ ((1 + L) / (n + 1))`, is an `(n + 1)⁻¹`-Lipschitz function
of `L`, so its BMO seminorm is at most `2 (n + 1)⁻¹ ‖L‖_{BMO}`. As `n → ∞` this tends to `0`, and
functions of vanishing mean oscillation are closed in the BMO seminorm. This is the general
truncation criterion `TauCeti.memVMO_log_one_add_of_forall_memVMO_min` of
`TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Truncation`.

## References

* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Section 3.1.
* D. Sarason, *Functions of vanishing mean oscillation*, Trans. Amer. Math. Soc. **207** (1975),
  391–405.
* E. M. Stein, *Harmonic Analysis*, Chapter IV, §1.1.
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Module Set
open scoped Topology
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E}

/-- **`log ‖x‖` is not essentially bounded near the origin**: on a nontrivial real normed space,
for any measure that is positive on nonempty open sets, `log ‖x‖` is not essentially bounded for the
restriction of the measure to any neighbourhood of `0`, since it tends to `-∞` there. -/
theorem not_memLp_top_log_norm_restrict [Nontrivial E] [μ.IsOpenPosMeasure] {Ω : Set E}
    (hΩ : Ω ∈ 𝓝 0) : ¬ MemLp (fun x : E => Real.log ‖x‖) ∞ (μ.restrict Ω) := by
  intro h
  set M := eLpNormEssSup (fun x : E => Real.log ‖x‖) (μ.restrict Ω)
  have hM : M ≠ ∞ := by
    have h' := h.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at h'
    · exact h'.ne
    · exact h.aestronglyMeasurable
  obtain ⟨ε, hε, hεΩ⟩ := Metric.mem_nhds_iff.1 hΩ
  -- The nonzero points of norm less than `δ = min ε e^{-M - 1}` form a nonempty open subset of `Ω`,
  -- hence one of positive measure, on which `|log ‖·‖|` exceeds its essential supremum.
  set δ := min ε (Real.exp (-(M.toReal + 1)))
  have hδ : 0 < δ := lt_min hε (Real.exp_pos _)
  set U : Set E := {x | 0 < ‖x‖} ∩ {x | ‖x‖ < δ}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨x, hx⟩ := exists_norm_eq E (half_pos hδ).le
  have hUne : U.Nonempty := ⟨x, by simp only [U, mem_inter_iff, mem_ofPred_eq, hx]; constructor <;>
    linarith⟩
  have hUΩ : U ⊆ Ω := fun y hy ↦ hεΩ (mem_ball_zero_iff.2 (hy.2.trans_le (min_le_left _ _)))
  have hUsub : U ⊆ {x | ¬ ‖Real.log ‖x‖‖ₑ ≤ M} := by
    intro y hy
    simp only [mem_ofPred_eq]
    have hlog : Real.log ‖y‖ < -(M.toReal + 1) := by
      rw [Real.log_lt_iff_lt_exp hy.1]
      exact hy.2.trans_le (min_le_right _ _)
    rw [not_le, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hM]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2
      (by rw [abs_of_neg (by linarith [ENNReal.toReal_nonneg (a := M)])]; linarith)
  have hpos : 0 < μ.restrict Ω U := by
    have h := Measure.le_restrict_apply (μ := μ) Ω U
    rw [inter_eq_left.2 hUΩ] at h
    exact (hU.measure_pos μ hUne).trans_le h
  exact hpos.ne' (measure_mono_null hUsub ae_le_eLpNormEssSup)

/-- **`log ‖x‖` is not essentially bounded** on a nontrivial real normed space, for any measure that
is positive on nonempty open sets. With `TauCeti.memBMO_log_norm`, this shows that the inclusion
`L^∞ ⊆ BMO` is strict. -/
theorem not_memLp_top_log_norm [Nontrivial E] [μ.IsOpenPosMeasure] :
    ¬ MemLp (fun x : E => Real.log ‖x‖) ∞ μ := by
  simpa using not_memLp_top_log_norm_restrict (μ := μ) univ_mem

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- On a ball `B(0, R)` of a nontrivial finite-dimensional real normed space with an additive Haar
measure, the function `log (R / ‖y‖)` has mean at most `1`:
`∫_{B(0, R)} |log ‖y‖ - log R| ≤ μ(B(0, R))`. -/
theorem setLIntegral_enorm_log_norm_sub_log_le [Nontrivial E] {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in ball (0 : E) R, ‖Real.log ‖y‖ - Real.log R‖ₑ ∂μ ≤ μ (ball 0 R) := by
  set g : E → ℝ := fun y => Real.log R - Real.log ‖y‖
  -- On the ball `g` is nonnegative away from the null set `{0}`.
  have hg0 : ∀ᵐ y ∂μ.restrict (ball (0 : E) R), 0 ≤ g y ∧
      ‖Real.log ‖y‖ - Real.log R‖ₑ = ENNReal.ofReal (g y) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (μ := μ) (0 : E)))]
      with y hy hy0
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 (by simpa using hy0)
    have hle : 0 ≤ g y := sub_nonneg.2 (Real.log_le_log hpos (mem_ball_zero_iff.1 hy).le)
    refine ⟨hle, ?_⟩
    rw [← eNorm_neg, neg_sub, Real.eNorm_eq_ofReal hle]
  have hmeas : AEMeasurable g (μ.restrict (ball 0 R)) :=
    (measurable_const.sub (Real.measurable_log.comp measurable_norm)).aemeasurable
  rw [lintegral_congr_ae (hg0.mono fun _ hy => hy.2),
    lintegral_eq_lintegral_meas_lt _ (hg0.mono fun _ hy => hy.1) hmeas]
  -- The superlevel set at height `t > 0` lies in the ball of radius `e^{-t} R`.
  have hlevel : ∀ t ∈ Ioi (0 : ℝ), μ.restrict (ball 0 R) {y | t < g y} ≤
      ENNReal.ofReal (Real.exp (-t)) * μ (ball 0 R) := by
    intro t ht
    have hsub : {y | t < g y} ⊆ ball (0 : E) (Real.exp (-t) * R) := by
      intro y hy
      rw [mem_ball_zero_iff]
      rcases eq_or_ne y 0 with rfl | hy0
      · simpa using mul_pos (Real.exp_pos _) hR
      have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have hlt : Real.log ‖y‖ < Real.log (Real.exp (-t) * R) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hR.ne', Real.log_exp]
        simp only [g, mem_ofPred_eq] at hy
        linarith
      exact (Real.log_lt_log_iff hpos (mul_pos (Real.exp_pos _) hR)).1 hlt
    calc μ.restrict (ball 0 R) {y | t < g y} ≤ μ {y | t < g y} := Measure.restrict_apply_le _ _
      _ ≤ μ (ball 0 (Real.exp (-t) * R)) := measure_mono hsub
      _ = ENNReal.ofReal (Real.exp (-t) ^ finrank ℝ E) * μ (ball 0 R) :=
        Measure.addHaar_ball_mul_of_pos μ 0 (Real.exp_pos _) R
      _ ≤ ENNReal.ofReal (Real.exp (-t)) * μ (ball 0 R) := by
        gcongr
        exact pow_le_of_le_one (Real.exp_pos _).le
          (Real.exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt ht))) finrank_pos.ne'
  have hexp : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (ae_of_all _ fun t => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
  calc ∫⁻ t in Ioi (0 : ℝ), μ.restrict (ball 0 R) {y | t < g y}
      ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * μ (ball 0 R) :=
        setLIntegral_mono' measurableSet_Ioi hlevel
    _ = μ (ball 0 R) := by
        rw [lintegral_mul_const' _ _ measure_ball_lt_top.ne, hexp, one_mul]

omit [NormedSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Away from the origin `log ‖·‖` is nearly constant: if `‖y - c‖ < r` and `2r ≤ ‖c‖`, then
`|log ‖y‖ - log ‖c‖| ≤ 1`. -/
private theorem abs_log_norm_sub_log_norm_le_one {y c : E} {r : ℝ} (hyc : ‖y - c‖ < r)
    (hc : 2 * r ≤ ‖c‖) : |Real.log ‖y‖ - Real.log ‖c‖| ≤ 1 := by
  have hc0 : 0 < ‖c‖ := by linarith [(norm_nonneg _).trans_lt hyc]
  -- `‖y‖ / ‖c‖` lies between `1 / 2` and `3 / 2`.
  have hlo : ‖c‖ / 2 < ‖y‖ := by linarith [norm_le_insert' c y, norm_sub_rev c y]
  have hhi : ‖y‖ < 3 / 2 * ‖c‖ := by linarith [norm_le_insert' y c]
  have hy0 : 0 < ‖y‖ := by linarith
  have hq : 0 < ‖y‖ / ‖c‖ := div_pos hy0 hc0
  rw [← Real.log_div hy0.ne' hc0.ne', abs_le]
  constructor
  · have h2 : (‖y‖ / ‖c‖)⁻¹ ≤ 2 := by
      rw [inv_div, div_le_iff₀ hy0]
      linarith
    linarith [Real.one_sub_inv_le_log_of_pos hq]
  · have h2 : ‖y‖ / ‖c‖ ≤ 2 := by
      rw [div_le_iff₀ hc0]
      linarith
    linarith [Real.log_le_sub_one_of_pos hq]

/-- The mean of `|log ‖·‖ - a|` over a ball, for a suitable constant `a`, is at most `3ⁿ`. -/
private theorem exists_setLAverage_enorm_log_norm_sub_le [Nontrivial E] (c : E) {r : ℝ}
    (hr : 0 < r) :
    ∃ a : ℝ, ⨍⁻ y in ball c r, ‖Real.log ‖y‖ - a‖ₑ ∂μ ≤ 3 ^ finrank ℝ E := by
  rcases le_or_gt (2 * r) ‖c‖ with hc | hc
  · -- Away from the origin, `log ‖·‖` is within `1` of `log ‖c‖`.
    refine ⟨Real.log ‖c‖, (laverage_le_essSup _).trans (essSup_le_of_ae_le _ ?_)⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have habs := abs_log_norm_sub_log_norm_le_one (mem_ball_iff_norm.1 hy) hc
    rw [Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_le_one.2 habs).trans (one_le_pow₀ (by norm_num))
  · -- Near the origin, `B(c, r) ⊆ B(0, 3r)` and `log ‖·‖` is within `1` of `log (3r)` in mean
    -- over `B(0, 3r)`.
    refine ⟨Real.log (3 * r), ?_⟩
    have hsub : ball c r ⊆ ball (0 : E) (3 * r) := by
      intro y hy
      rw [mem_ball_zero_iff]
      have := norm_le_insert' y c
      linarith [mem_ball_iff_norm.1 hy]
    have hball : μ (ball (0 : E) (3 * r)) = 3 ^ finrank ℝ E * μ (ball c r) := by
      rw [Measure.addHaar_ball_mul_of_pos μ 0 three_pos, Measure.addHaar_ball_center μ c,
        ENNReal.ofReal_pow zero_le_three, ENNReal.ofReal_ofNat]
    rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul ?_
    calc ∫⁻ y in ball c r, ‖Real.log ‖y‖ - Real.log (3 * r)‖ₑ ∂μ
        ≤ ∫⁻ y in ball (0 : E) (3 * r), ‖Real.log ‖y‖ - Real.log (3 * r)‖ₑ ∂μ :=
          lintegral_mono_set hsub
      _ ≤ μ (ball (0 : E) (3 * r)) := setLIntegral_enorm_log_norm_sub_log_le (by positivity)
      _ = 3 ^ finrank ℝ E * μ (ball c r) := hball

/-- **`log ‖x‖` has bounded mean oscillation**, with `‖log ‖·‖‖_{BMO} ≤ 2 · 3ⁿ` on a
finite-dimensional real normed space of dimension `n` with an additive Haar measure. -/
theorem bmoSeminorm_log_norm_le :
    bmoSeminorm (fun x : E => Real.log ‖x‖) μ ≤ 2 * 3 ^ finrank ℝ E := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h : (fun x : E => Real.log ‖x‖) = fun _ => 0 := by
      funext x
      rw [Subsingleton.elim x 0, norm_zero, Real.log_zero]
    rw [h, bmoSeminorm_const]
    exact zero_le
  refine bmoSeminorm_le fun c r => ?_
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  obtain ⟨a, ha⟩ := exists_setLAverage_enorm_log_norm_sub_le (μ := μ) c hr
  have hint : IntegrableOn (fun x : E => Real.log ‖x‖) (ball c r) μ :=
    (locallyIntegrable_log_norm.integrableOn_isCompact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall
  exact (setLAverage_enorm_sub_setAverage_le hint a).trans (by gcongr)

/-- **`log ‖x‖` has bounded mean oscillation** on a finite-dimensional real normed space with an
additive Haar measure. -/
theorem memBMO_log_norm : MemBMO (fun x : E => Real.log ‖x‖) μ :=
  memBMO_iff.2 ⟨locallyIntegrable_log_norm, bmoSeminorm_log_norm_le.trans_lt (by finiteness)⟩

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- For every constant `a`, the ball `B(0, r)` contains a ball of radius `r / 8` on which `log ‖·‖`
stays at distance at least `log 2 / 2` from `a`. -/
private theorem exists_forall_mem_ball_ofReal_le_enorm_log_norm_sub [Nontrivial E] (a : ℝ)
    {r : ℝ} (hr : 0 < r) : ∃ z : E, ball z (r / 8) ⊆ ball 0 r ∧
      ∀ y ∈ ball z (r / 8), ENNReal.ofReal (Real.log 2 / 2) ≤ ‖Real.log ‖y‖ - a‖ₑ := by
  set δ := Real.log 2 / 2 with hδ
  have hsub {z : E} (hz : ‖z‖ ≤ 3 / 4 * r) : ball z (r / 8) ⊆ ball 0 r := fun y hy => by
    rw [mem_ball_zero_iff]
    linarith [norm_le_insert' y z, mem_ball_iff_norm.1 hy]
  have h42 : Real.log (r / 2) = Real.log (r / 4) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) two_ne_zero]
    congr 1
    ring
  rcases le_or_gt (Real.log (r / 4) + δ) a with ha | ha
  · -- `a` lies above the values of `log ‖·‖` on a ball of points of norm in `(0, r / 4)`.
    obtain ⟨z, hz⟩ := exists_norm_eq E (by positivity : 0 ≤ r / 8)
    refine ⟨z, hsub (by rw [hz]; linarith), fun y hy => ?_⟩
    have hyz := mem_ball_iff_norm.1 hy
    have hy0 : 0 < ‖y‖ := by linarith [norm_le_insert' z y, norm_sub_rev y z]
    have hlog := Real.log_lt_log hy0 (by linarith [norm_le_insert' y z] : ‖y‖ < r / 4)
    rw [Real.eNorm_eq_ofReal_abs, abs_sub_comm]
    exact ENNReal.ofReal_le_ofReal ((by linarith : δ ≤ a - Real.log ‖y‖).trans (le_abs_self _))
  · -- `a` lies below the values of `log ‖·‖` on a ball of points of norm in `(r / 2, r)`.
    obtain ⟨z, hz⟩ := exists_norm_eq E (by positivity : 0 ≤ 3 / 4 * r)
    refine ⟨z, hsub hz.le, fun y hy => ?_⟩
    have hyz := mem_ball_iff_norm.1 hy
    have hlog := Real.log_lt_log (by positivity)
      (by linarith [norm_le_insert' z y, norm_sub_rev y z] : r / 2 < ‖y‖)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((by linarith : δ ≤ Real.log ‖y‖ - a).trans (le_abs_self _))

/-- **The mean oscillation of `log ‖x‖` does not vanish on small balls.** On a nontrivial
finite-dimensional real normed space of dimension `n` with an additive Haar measure, the mean
oscillation of `log ‖·‖` on every ball centred at the origin is at least `log 2 / (2 · 8ⁿ)`. -/
theorem ofReal_le_setLAverage_enorm_log_norm_sub_setAverage_ball_zero [Nontrivial E] {r : ℝ}
    (hr : 0 < r) :
    ENNReal.ofReal (Real.log 2 / (2 * 8 ^ finrank ℝ E)) ≤
      ⨍⁻ y in ball (0 : E) r,
        ‖Real.log ‖y‖ - ⨍ z in ball (0 : E) r, Real.log ‖z‖ ∂μ‖ₑ ∂μ := by
  set a := ⨍ z in ball (0 : E) r, Real.log ‖z‖ ∂μ
  obtain ⟨z, hsub, hz⟩ := exists_forall_mem_ball_ofReal_le_enorm_log_norm_sub (E := E) a hr
  have h := mul_ofReal_div_pow_le_setLAverage_ball (μ := μ) (by positivity : 0 < r / 8) hsub hz
  rwa [← ENNReal.ofReal_mul (by positivity), show r / 8 / r = 8⁻¹ by field_simp, inv_pow,
    ← div_eq_mul_inv, div_div] at h

/-- **The mean oscillation of `log ‖x‖` is dilation invariant.** On a nontrivial
finite-dimensional real normed space with an additive Haar measure, the mean oscillation of
`log ‖x‖` on the ball `B(0, r)` does not depend on `r > 0`: the dilation `y ↦ r • y` carries
`B(0, 1)` onto `B(0, r)`, and `log ‖r • y‖ = log ‖y‖ + log r` differs from `log ‖y‖` by a
constant. -/
theorem setLAverage_enorm_log_norm_sub_setAverage_ball_zero_eq [Nontrivial E] {r : ℝ}
    (hr : 0 < r) :
    ⨍⁻ y in ball (0 : E) r, ‖Real.log ‖y‖ - ⨍ z in ball (0 : E) r, Real.log ‖z‖ ∂μ‖ₑ ∂μ =
      ⨍⁻ y in ball (0 : E) 1, ‖Real.log ‖y‖ - ⨍ z in ball (0 : E) 1, Real.log ‖z‖ ∂μ‖ₑ ∂μ := by
  have hpre : (fun y : E ↦ r • y) ⁻¹' ball 0 r = ball 0 1 := by
    simpa [abs_of_pos hr] using
      preimage_smul_ball_smul_norm (0 : E) (c := r) (by simpa using hr.ne') 1
  have h := setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul (μ := μ) (ν := μ)
    (e := MeasurableEquiv.smul₀ r hr.ne') (Measure.map_addHaar_smul μ hr.ne') (by simp [hr.ne'])
    ENNReal.ofReal_ne_top (fun y : E ↦ Real.log ‖y‖) (ball 0 r)
  rw [MeasurableEquiv.coe_smul₀, hpre] at h
  have hae : (fun y : E ↦ Real.log ‖r • y‖) =ᵐ[μ] fun y ↦ Real.log ‖y‖ + Real.log r := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := μ) (0 : E))] with y hy
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      Real.log_mul hr.ne' (norm_ne_zero_iff.2 hy), add_comm]
  rw [← h, setLAverage_enorm_sub_setAverage_congr_ae hae, setLAverage_enorm_add_const_sub]
  exact (Real.measurable_log.comp measurable_norm).aestronglyMeasurable

/-- **`log ‖x‖` does not have vanishing mean oscillation** on a nontrivial finite-dimensional real
normed space with an additive Haar measure. -/
theorem not_memVMO_log_norm [Nontrivial E] :
    ¬ MemVMO (fun x : E => Real.log ‖x‖) μ := by
  intro h
  set δ := ENNReal.ofReal (Real.log 2 / (2 * 8 ^ finrank ℝ E))
  have hδ : δ ≠ 0 := by
    simp only [δ, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos (Real.log_pos one_lt_two) (by positivity)
  obtain ⟨r, hr, hle⟩ := (memVMO_iff.1 h).2 (δ / 2) (ENNReal.half_pos hδ)
  have := (ofReal_le_setLAverage_enorm_log_norm_sub_setAverage_ball_zero (μ := μ) hr).trans
    ((setLAverage_enorm_sub_setAverage_le_vmoModulus _ μ 0 le_rfl).trans hle)
  exact (ENNReal.half_lt_self hδ ENNReal.ofReal_ne_top).not_ge this

/-! ### An unbounded function of vanishing mean oscillation -/

omit [NormedSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The function `log (1 + log⁺ ‖x‖⁻¹)`, which near the origin is `log log (1 / ‖x‖)` up to a
bounded error, tends to `∞` at the origin. -/
theorem tendsto_log_one_add_posLog_norm_inv :
    Tendsto (fun x : E => Real.log (1 + Real.posLog ‖x‖⁻¹)) (𝓝[≠] 0) atTop := by
  have hpos : Tendsto Real.posLog atTop atTop :=
    tendsto_atTop_mono (fun x => by rw [Real.posLog_apply]; exact le_max_right _ _)
      Real.tendsto_log_atTop
  exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1
    (hpos.comp (tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)))

/-- **`log⁺ (1 / ‖x‖)` has bounded mean oscillation** on a finite-dimensional real normed space
with an additive Haar measure. -/
theorem memBMO_posLog_norm_inv : MemBMO (fun x : E => Real.posLog ‖x‖⁻¹) μ := by
  have h : (fun x : E => Real.posLog ‖x‖⁻¹) = (fun t : ℝ => t⁻) ∘ fun x => Real.log ‖x‖ := by
    funext x
    simp [Real.posLog_apply, negPart_def, Real.log_inv, max_comm]
  rw [h]
  exact memBMO_log_norm.comp_lipschitz lipschitzWith_negPart

/-- The truncations of `log⁺ (1 / ‖x‖)` have vanishing mean oscillation: away from the origin,
`min (log⁺ ‖x‖⁻¹) n` is the continuous compactly supported function
`log⁺ (max ‖x‖ (exp (-n)))⁻¹`. -/
private theorem memVMO_min_posLog_norm_inv [Nontrivial E] (n : ℕ) :
    MemVMO (fun x : E => min (Real.posLog ‖x‖⁻¹) n) μ := by
  have hpos (x : E) : 0 < max ‖x‖ (Real.exp (-n)) := lt_max_of_lt_right (Real.exp_pos _)
  have hcont : Continuous fun x : E => Real.posLog (max ‖x‖ (Real.exp (-n)))⁻¹ :=
    Real.continuous_posLog.comp ((continuous_norm.max continuous_const).inv₀ fun x => (hpos x).ne')
  have hsupp : HasCompactSupport fun x : E => Real.posLog (max ‖x‖ (Real.exp (-n)))⁻¹ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun x hx => ?_
    have h1 : 1 < ‖x‖ := by simpa using hx
    have hle : Real.exp (-n) ≤ ‖x‖ :=
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg n))).trans h1.le
    rw [max_eq_left hle, Real.posLog_eq_zero_iff, abs_inv, abs_norm]
    exact inv_le_one_of_one_le₀ h1.le
  refine (hcont.memVMO_of_hasCompactSupport hsupp).congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := μ) (0 : E))] with x hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (by simpa using hx)
  have hn : Real.posLog (Real.exp n) = n := by
    rw [Real.posLog_eq_log (by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.one_le_exp (Nat.cast_nonneg n)), Real.log_exp]
  rcases le_total ‖x‖ (Real.exp (-n)) with h | h
  · have hinv : Real.exp n ≤ ‖x‖⁻¹ := by
      rw [← inv_inv (Real.exp n), ← Real.exp_neg]
      exact inv_anti₀ hx0 h
    rw [max_eq_right h, ← Real.exp_neg, neg_neg, hn, min_eq_right]
    exact hn ▸ Real.posLog_le_posLog (by linarith [Real.exp_pos (n : ℝ)]) hinv
  · have hinv : ‖x‖⁻¹ ≤ Real.exp n := by
      rw [← inv_inv (Real.exp n), ← Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) h
    rw [max_eq_left h, min_eq_left]
    exact hn ▸ Real.posLog_le_posLog (by linarith [inv_pos.2 hx0]) hinv

/-- **`log log (1 / ‖x‖)`, cut off away from the origin, has vanishing mean oscillation.** On a
finite-dimensional real normed space with an additive Haar measure, the function
`log (1 + log⁺ ‖x‖⁻¹)`, which vanishes for `‖x‖ ≥ 1` and is `log log (1 / ‖x‖)` up to a bounded
error near the origin, has vanishing mean oscillation. In positive dimension it is not
essentially bounded (`TauCeti.not_memLp_top_log_one_add_posLog_norm_inv`), unlike the continuous
functions with compact support of `Continuous.memVMO_of_hasCompactSupport`. -/
theorem memVMO_log_one_add_posLog_norm_inv :
    MemVMO (fun x : E => Real.log (1 + Real.posLog ‖x‖⁻¹)) μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h : (fun x : E => Real.log (1 + Real.posLog ‖x‖⁻¹)) = fun _ => 0 := by
      funext x
      simp [Subsingleton.elim x 0]
    rw [h]
    exact memVMO_const 0
  exact memVMO_log_one_add_of_forall_memVMO_min memBMO_posLog_norm_inv
    (.of_forall fun _ => Real.posLog_nonneg) memVMO_min_posLog_norm_inv

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **`log log (1 / ‖x‖)`, cut off away from the origin, is not essentially bounded.** For a
measure that is positive on nonempty open sets and vanishes on points, such as an additive Haar
measure in positive dimension, the function `log (1 + log⁺ ‖x‖⁻¹)` is not essentially bounded.
Since it has vanishing mean oscillation (`TauCeti.memVMO_log_one_add_posLog_norm_inv`), functions
of vanishing mean oscillation need not be bounded. -/
theorem not_memLp_top_log_one_add_posLog_norm_inv [μ.IsOpenPosMeasure] [NullSingletonClass μ] :
    ¬ MemLp (fun x : E => Real.log (1 + Real.posLog ‖x‖⁻¹)) ∞ μ := by
  intro h
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.1
    (eLpNorm_exponent_top h.aestronglyMeasurable ▸ h.eLpNorm_lt_top)
  -- On a punctured neighbourhood of the origin the function exceeds the essential bound `C`.
  obtain ⟨o, ho, h0o, hos⟩ := mem_nhdsWithin.1
    ((tendsto_log_one_add_posLog_norm_inv (E := E)).eventually_gt_atTop (C : ℝ))
  have hpos : 0 < μ (o \ {0}) := by
    rw [measure_sdiff_null (measure_singleton _)]
    exact ho.measure_pos μ ⟨0, h0o⟩
  refine hpos.ne' (measure_mono_null (fun y hy => ?_) (ae_iff.1 (eventually_map.1 hC)))
  rw [mem_ofPred_eq, not_le, ← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs]
  exact (hos ⟨hy.1, hy.2⟩).trans_le (le_abs_self _)

/-! ### The spaces BMO and VMO -/

section Space

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Nontrivial F]

/-- On a nontrivial finite-dimensional space, with values in a nontrivial Banach space, VMO is a
proper subspace of BMO: it does not contain `log ‖x‖ • v` for a unit vector `v`. -/
theorem VMO.ne_top [Nontrivial E] : VMO F μ ≠ ⊤ := fun h => by
  obtain ⟨v, hv⟩ := exists_norm_eq F zero_le_one
  set L := LinearIsometry.toSpanSingleton ℝ F hv
  have hb : MemBMO (L ∘ fun x : E => Real.log ‖x‖) μ := L.memBMO_comp_iff.2 memBMO_log_norm
  exact not_memVMO_log_norm (μ := μ) <| L.memVMO_comp_iff.1 <|
    (VMO.toBMO_mem_VMO_iff hb).1 (h ▸ AddSubgroup.mem_top _)

/-- On a nontrivial finite-dimensional space, with values in a nontrivial Banach space, the
inclusion `L^∞ → BMO` is not surjective: `log ‖x‖ • v`, for a unit vector `v`, is in BMO and is not
essentially bounded. -/
theorem BMO.ofLpTop_not_surjective [Nontrivial E] {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] : ¬ Function.Surjective (BMO.ofLpTop F μ 𝕜) := by
  intro h
  obtain ⟨v, hv⟩ := exists_norm_eq F zero_le_one
  set L := LinearIsometry.toSpanSingleton ℝ F hv
  have hb : MemBMO (L ∘ fun x : E => Real.log ‖x‖) μ := L.memBMO_comp_iff.2 memBMO_log_norm
  obtain ⟨f, hf⟩ := h (hb.toBMO _)
  have hfL : (f : E → F) =ᵐ[μ] L ∘ fun x : E => Real.log ‖x‖ :=
    (BMO.coeFn_ofLpTop 𝕜 f).symm.trans (hf ▸ hb.coeFn_toBMO)
  exact not_memLp_top_log_norm (μ := μ) <| ((Lp.memLp f).ae_eq hfL).of_le
    memBMO_log_norm.locallyIntegrable.aestronglyMeasurable
    (Eventually.of_forall fun x => (L.norm_map _).ge)

end Space

end TauCeti
