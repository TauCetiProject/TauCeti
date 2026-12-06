/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.BorelCantelli
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.Probability.IdentDistrib
import TauCeti.Probability.Independence.Basic

/-!
# Growth of independent identically distributed sequences

For identically distributed real random variables `X 0, X 1, …` the ratios `X n / n` tend to `0`
almost surely when `X 0` is integrable, without independence
(`TauCeti.Probability.ae_tendsto_div_natCast_of_identDistrib`). Conversely, when the
variables are independent and the positive part of `X 0` has infinite mean, almost surely
`X n / n > C` for infinitely many `n`, simultaneously for every real `C`. So `X n / n → 0`
almost surely exactly when `X 0` is integrable, and for nonnegative variables
`limsup X n / n` is almost surely `0` or `∞` according as `E X 0` is finite or infinite.

Applied to `log⁺ |X n|`, the dichotomy compares the growth of `|X n|` with geometric sequences:
if `E log⁺ |X 0| < ∞`, almost surely `|X n| ≤ c ^ n` eventually for every `c > 1`, so
`∑ X n / a ^ n` converges for every `a > 1`; if the variables are independent and
`E log⁺ |X 0| = ∞`, almost surely `|X n| > C c ^ n` infinitely often for all real `C` and `c`.
The first two of these statements need no independence.
This is the form in which the dichotomy controls the immigration in a branching process with
immigration (Seneta's theorem).

## Main results

* `TauCeti.Probability.ae_frequently_lt_div_of_lintegral_ofReal_eq_top` — for independent,
  identically distributed variables whose positive part has infinite mean, almost surely
  `C < X n / n` frequently for every `C`.
* `TauCeti.Probability.ae_frequently_lt_div_of_not_integrable` — the same for nonnegative
  variables that are not integrable.
* `TauCeti.Probability.ae_tendsto_div_natCast_iff_integrable` — for independent, identically
  distributed variables, `X n / n → 0` almost surely if and only if `X 0` is integrable.
* `TauCeti.Probability.ae_eventually_abs_le_pow_of_integrable_posLog`,
  `TauCeti.Probability.ae_summable_div_pow_of_integrable_posLog` and
  `TauCeti.Probability.ae_frequently_lt_mul_pow_of_not_integrable_posLog` — the logarithmic
  forms.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Lemma 12.1 and Exercise 12.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace TauCeti.Probability

section IdentDistrib

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {Q : Measure Ω'} {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ}

/-- If `E log⁺ |Y| < ∞` for the common law `Y` of the `X n`, then almost surely `|X n| ≤ c ^ n`
for all large `n`, simultaneously for every `c > 1`. The variables may be dependent. -/
theorem ae_eventually_abs_le_pow_of_integrable_posLog (hid : ∀ i, IdentDistrib (X i) Y P Q)
    (hint : Integrable (fun ω ↦ Real.posLog (Y ω)) Q) :
    ∀ᵐ ω ∂P, ∀ c > (1 : ℝ), ∀ᶠ n : ℕ in atTop, |X n ω| ≤ c ^ n := by
  have hm : Measurable Real.posLog := Real.continuous_posLog.measurable
  filter_upwards [ae_tendsto_div_natCast_of_identDistrib (fun i ↦ (hid i).comp hm) hint]
    with ω hω c hc
  have hlog : 0 < Real.log c := Real.log_pos hc
  filter_upwards [hω.eventually (gt_mem_nhds hlog), eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  rw [Function.comp_apply, div_lt_iff₀ hn'] at hn
  -- `|x| ≤ exp (log⁺ x)`, with equality when `|x| ≥ 1`.
  have habs : |X n ω| ≤ Real.exp (Real.posLog (X n ω)) := by
    rcases le_or_gt |X n ω| 1 with h | h
    · exact h.trans (Real.one_le_exp Real.posLog_nonneg)
    · rw [Real.posLog_eq_log h.le, ← Real.log_abs, Real.exp_log (one_pos.trans h)]
  calc |X n ω| ≤ Real.exp (Real.posLog (X n ω)) := habs
    _ ≤ Real.exp (n * Real.log c) := Real.exp_le_exp.2 (by linarith)
    _ = c ^ n := by rw [Real.exp_natCast_mul, Real.exp_log (one_pos.trans hc)]

/-- If `E log⁺ |Y| < ∞` for the common law `Y` of the `X n`, then almost surely the series
`∑ X n / a ^ n` is summable for every `a > 1`. The variables may be dependent. -/
theorem ae_summable_div_pow_of_integrable_posLog (hid : ∀ i, IdentDistrib (X i) Y P Q)
    (hint : Integrable (fun ω ↦ Real.posLog (Y ω)) Q) :
    ∀ᵐ ω ∂P, ∀ a > (1 : ℝ), Summable fun n : ℕ ↦ X n ω / a ^ n := by
  filter_upwards [ae_eventually_abs_le_pow_of_integrable_posLog hid hint] with ω hω a ha
  -- Compare with the geometric series of ratio `c / a < 1`, where `1 < c < a`.
  set c := (1 + a) / 2 with hc
  have ha0 : 0 < a := one_pos.trans ha
  have hc0 : 0 ≤ c / a := div_nonneg (by positivity) ha0.le
  have hca : c / a < 1 := (div_lt_one ha0).2 (by linarith)
  refine (summable_geometric_of_lt_one hc0 hca).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hω c (by linarith)] with n hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ha0 n), div_pow]
  exact div_le_div_of_nonneg_right hn (pow_pos ha0 n).le

end IdentDistrib

section Independent

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **Growth of independent identically distributed variables with infinite mean.** If the
variables `X n` are independent and identically distributed and the positive part of `X 0` has
infinite mean, then almost surely `C < X n / n` for infinitely many `n`, simultaneously for every
real `C`. -/
theorem ae_frequently_lt_div_of_lintegral_ofReal_eq_top (hindep : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (htop : ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P = ∞) :
    ∀ᵐ ω ∂P, ∀ C : ℝ, ∃ᶠ n : ℕ in atTop, C < X n ω / n := by
  have := hindep.isProbabilityMeasure
  obtain ⟨X', hX', hX'_ae, hindep', hid', -⟩ := hindep.exists_measurable_ae_eq_of_identDistrib hid
  have htop' : ∫⁻ ω, ENNReal.ofReal (X' 0 ω) ∂P = ∞ := by
    rw [← htop]
    exact lintegral_congr_ae ((hX'_ae 0).mono fun ω h ↦ congrArg ENNReal.ofReal h.symm)
  -- For `C = k + 1`, the independent events `{(k + 1) n < X' n}` have infinite total
  -- probability, so by the second Borel–Cantelli lemma infinitely many of them occur.
  have hfreq (k : ℕ) : ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, ((k : ℝ) + 1) * n < X' n ω := by
    let s (n : ℕ) : Set Ω := X' n ⁻¹' Ioi (((k : ℝ) + 1) * n)
    have hsm (n : ℕ) : MeasurableSet (s n) := hX' n measurableSet_Ioi
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hsum : ∑' n, P (s n) = ∞ := by
      rw [tsum_congr fun n ↦ (hid' n).measure_mem_eq measurableSet_Ioi]
      -- `∫⁻ ofReal (X' 0 / (k + 1)) = ∞` is at most `∑ P (n < X' 0 / (k + 1))`.
      refine top_le_iff.1 (le_trans (le_of_eq ?_)
        ((lintegral_le_tsum_measure_natCast_lt P
          fun ω ↦ ENNReal.ofReal (X' 0 ω / (k + 1))).trans_eq (tsum_congr fun n ↦ ?_)))
      · simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.2 hk.le)]
        rw [lintegral_mul_const' _ _ (by simp), htop', ENNReal.top_mul (by simpa using hk)]
      · simp [Set.preimage, ENNReal.natCast_lt_ofReal, lt_div_iff₀ hk, mul_comm]
    have hlimsup : ∀ᵐ ω ∂P, ω ∈ limsup s atTop :=
      mem_ae_iff.2 <| (prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hsm)).2 <|
        measure_limsup_eq_one hsm (hindep'.iIndepSet_preimage fun _ ↦ measurableSet_Ioi) hsum
    filter_upwards [hlimsup] with ω hω
    exact mem_limsup_iff_frequently_mem.1 hω
  filter_upwards [ae_all_iff.2 hfreq, ae_all_iff.2 hX'_ae] with ω hω hωX C
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ((hω k).and_eventually (eventually_gt_atTop 0)).mono fun n ⟨hn, hn0⟩ ↦ ?_
  rw [hωX n, lt_div_iff₀ (Nat.cast_pos.2 hn0)]
  calc C * n ≤ k * n := by gcongr
    _ < ((k : ℝ) + 1) * n := by gcongr; linarith
    _ < X' n ω := hn

/-- **Growth of nonnegative independent identically distributed variables with infinite mean.**
If the variables `X n` are independent, identically distributed and nonnegative, and `X 0` is
not integrable, then almost surely `C < X n / n` for infinitely many `n`, simultaneously for
every real `C`. -/
theorem ae_frequently_lt_div_of_not_integrable (hindep : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hnonneg : 0 ≤ᵐ[P] X 0)
    (hint : ¬ Integrable (X 0) P) :
    ∀ᵐ ω ∂P, ∀ C : ℝ, ∃ᶠ n : ℕ in atTop, C < X n ω / n := by
  refine ae_frequently_lt_div_of_lintegral_ofReal_eq_top hindep hid ?_
  by_contra h
  exact hint ((lintegral_ofReal_ne_top_iff_integrable
    (hid 0).aemeasurable_fst.aestronglyMeasurable hnonneg).1 h)

/-- **The growth dichotomy for independent identically distributed variables.** For
independent, identically distributed real variables, `X n / n` tends to `0` almost surely if and
only if `X 0` is integrable. -/
theorem ae_tendsto_div_natCast_iff_integrable (hindep : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X n ω / n) atTop (𝓝 0)) ↔ Integrable (X 0) P := by
  refine ⟨fun h ↦ ?_, ae_tendsto_div_natCast_of_identDistrib hid⟩
  have := hindep.isProbabilityMeasure
  -- A sequence frequently above `1` cannot tend to `0`.
  have hfreq_false {Y : ℕ → Ω → ℝ} (hY : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Y n ω / n) atTop (𝓝 0))
      (hfreq : ∀ᵐ ω ∂P, ∀ C : ℝ, ∃ᶠ n : ℕ in atTop, C < Y n ω / n) : False := by
    obtain ⟨ω, hω, hω'⟩ := (hY.and hfreq).exists
    exact ((hω' 1).and_eventually (hω.eventually (gt_mem_nhds one_pos))).exists.elim
      fun n hn ↦ hn.1.not_gt hn.2
  have hmeas : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  by_contra hint
  -- If `X 0` is not integrable, its positive or its negative part has infinite mean.
  have htop : ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P = ∞ ∨
      ∫⁻ ω, ENNReal.ofReal (-X 0 ω) ∂P = ∞ := by
    have hnorm : ∫⁻ ω, ‖X 0 ω‖ₑ ∂P = ∞ := by
      by_contra hne
      exact hint ⟨hmeas.aestronglyMeasurable, lt_top_iff_ne_top.2 hne⟩
    rw [← ENNReal.add_eq_top, ← lintegral_add_left' hmeas.ennreal_ofReal]
    refine top_le_iff.1 (hnorm ▸ lintegral_mono fun ω ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    rcases le_total 0 (X 0 ω) with hX | hX
    · rw [abs_of_nonneg hX]
      exact le_self_add
    · rw [abs_of_nonpos hX]
      exact le_add_self
  rcases htop with htop | htop
  · exact hfreq_false h (ae_frequently_lt_div_of_lintegral_ofReal_eq_top hindep hid htop)
  · refine hfreq_false (Y := fun n ω ↦ -X n ω) ?_ ?_
    · filter_upwards [h] with ω hω
      simpa [neg_div] using hω.neg
    · exact ae_frequently_lt_div_of_lintegral_ofReal_eq_top
        (hindep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)
        (fun i ↦ (hid i).comp measurable_neg) htop

/-- If the `X n` are independent and identically distributed and `E log⁺ |X 0| = ∞`, then
almost surely `C * c ^ n < |X n|` for infinitely many `n`, simultaneously for all real `C` and
`c`. -/
theorem ae_frequently_lt_mul_pow_of_not_integrable_posLog (hindep : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : ¬ Integrable (fun ω ↦ Real.posLog (X 0 ω)) P) :
    ∀ᵐ ω ∂P, ∀ C c : ℝ, ∃ᶠ n : ℕ in atTop, C * c ^ n < |X n ω| := by
  have hm : Measurable Real.posLog := Real.continuous_posLog.measurable
  filter_upwards [ae_frequently_lt_div_of_not_integrable (hindep.comp (fun _ ↦ Real.posLog)
    fun _ ↦ hm) (fun i ↦ (hid i).comp hm) (.of_forall fun _ ↦ Real.posLog_nonneg) hint]
    with ω hω C c
  -- Since `C * c ^ n ≤ C' * c' ^ n` for `C' = max |C| 1` and `c' = max |c| 1`, it suffices to
  -- compare `log |X n|` with `log C' + n log c' ≤ (log C' + log c') n`.
  set C' := max |C| 1
  set c' := max |c| 1
  have hC' : 1 ≤ C' := le_max_right _ _
  have hc' : 1 ≤ c' := le_max_right _ _
  have hlogC := Real.log_nonneg hC'
  have hlogc := Real.log_nonneg hc'
  refine ((hω (Real.log C' + Real.log c')).and_eventually (eventually_gt_atTop 0)).mono
    fun n ⟨hn, hn0⟩ ↦ ?_
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn0
  rw [Function.comp_apply, lt_div_iff₀ (one_pos.trans_le hn')] at hn
  have hpos : 0 < Real.posLog (X n ω) := lt_of_le_of_lt (by positivity) hn
  have habs : 1 < |X n ω| := by
    by_contra! h
    exact hpos.ne' ((Real.posLog_eq_zero_iff _).2 h)
  rw [Real.posLog_eq_log habs.le, ← Real.log_abs (X n ω)] at hn
  calc C * c ^ n ≤ |C| * |c| ^ n := by rw [← abs_pow, ← abs_mul]; exact le_abs_self _
    _ ≤ C' * c' ^ n := by gcongr <;> exact le_max_left _ _
    _ < |X n ω| := by
      rw [← Real.log_lt_log_iff (by positivity) (one_pos.trans habs), Real.log_mul (by positivity)
        (by positivity), Real.log_pow]
      nlinarith

end Independent

end TauCeti.Probability
