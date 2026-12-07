/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Ruin.Basic
public import TauCeti.Probability.Ruin.ExponentialMartingale
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Probability.Ruin.AdjustmentCoefficient
import Mathlib.Probability.Martingale.OptionalSampling
import TauCeti.Probability.Process.StoppedValue

/-!
# The overshoot identity

Let `Sₙ = ∑ i ∈ Finset.range n, Y i` be a random walk with measurable, independent, identically
distributed increments that are not almost surely zero, and let `R > 0` be an adjustment
coefficient, `mgf (Y 0) P R = 1`. For a capital `u`, let `τ` be the time of ruin and
`ξ = S_τ - u` the amount by which the walk overshoots `u` at that time, defined on `{τ ≠ ⊤}`.
Then

  `∫ ω in {τ ≠ ⊤}, exp (R ξ ω) ∂P = exp (-(R u))`.

Since the overshoot is strictly positive, this sharpens Lundberg's inequality to
`0 < ruinProb P Y u < exp (-(R u))`, and expresses the ruin probability as
`exp (-(R u))` divided by the mean of `exp (R ξ)` over the event of ruin. For exponential claims
that conditional mean is explicit, which gives the exact ruin probability.

The proof applies optional stopping to the martingale `exp (R Sₙ)` at the bounded times
`min τ n`. The part of the integral on `{n < τ}` is at most `exp (R u / 2) mgf (Y 0) P (R / 2) ^ n`,
because `Sₙ ≤ u` there, and `mgf (Y 0) P (R / 2) < 1` by strict convexity of the
moment-generating function. So this part vanishes as `n → ∞`, and monotone convergence on the
increasing events `{τ ≤ n}` gives the identity.

## Main results

* `TauCeti.Probability.setIntegral_exp_overshoot`: the overshoot identity.
* `TauCeti.Probability.ruinProb_pos`: ruin has positive probability from every capital.
* `TauCeti.Probability.ruinProb_lt_exp`: the strict form of Lundberg's inequality.
* `TauCeti.Probability.ruinProb_eq_exp_div_setAverage`: the ruin probability as
  `exp (-(R u))` divided by the conditional mean of `exp (R ξ)` given ruin.

## References

* P. Kevei, *Financial mathematics and risk theory*, lecture notes, University of Szeged,
  version of 19 November 2026, Proposition 7, p. 80: the identity in the Cramér–Lundberg model,
  by optional stopping of the continuous-time exponential martingale.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℕ → Ω → ℝ} {R : ℝ}

/-- Optional stopping at the bounded times `min τ n`: for an adjustment coefficient `R`, the
exponential martingale `exp (R Sₙ)` stopped at the time of ruin has integral one. On `{τ ≤ n}` the
stopped martingale is `exp (R S_τ)`, and on `{n < τ}` it is `exp (R Sₙ)`. -/
private theorem setIntegral_exp_stoppedValue_add_setIntegral_compl (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hmgf : mgf (Y 0) P R = 1) (u : ℝ) (n : ℕ) :
    IntegrableOn (fun ω ↦ exp (R * stoppedValue (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (ruinTime Y u) ω)) {ω | ruinTime Y u ω ≤ n} P ∧
    ∫ ω in {ω | ruinTime Y u ω ≤ n}, exp (R * stoppedValue
      (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω) (ruinTime Y u) ω) ∂P +
    ∫ ω in {ω | ruinTime Y u ω ≤ n}ᶜ, exp (R * ∑ i ∈ Finset.range n, Y i ω) ∂P = 1 := by
  have := hind.isProbabilityMeasure
  have hM := martingale_exp_mul_sum hY hind hident hmgf
  have hτ := isStoppingTime_ruinTime Y hY u
  have hA : MeasurableSet {ω | ruinTime Y u ω ≤ n} :=
    Filtration.le _ n _ (hτ.measurableSet_le n)
  have h := hM.stoppedValue_min_ae_eq_condExp (isStoppingTime_const _ n) hτ (n := n)
    fun _ ↦ le_rfl
  simp only [stoppedValue_comp, ← Nat.cast_withTop] at h
  have hint := integrable_condExp.congr h.symm
  have hon : Set.EqOn (fun ω ↦ exp (R * stoppedValue (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (ruinTime Y u) ω)) (fun ω ↦ exp (R * stoppedValue (fun n ω ↦
      ∑ i ∈ Finset.range n, Y i ω) (fun ω ↦ min (ruinTime Y u ω) n) ω))
      {ω | ruinTime Y u ω ≤ n} :=
    fun ω (hω : ruinTime Y u ω ≤ n) ↦ by
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (by simp) hω)
      simp only [stoppedValue_of_eq hk.symm,
        stoppedValue_of_eq (τ := fun ω ↦ min (ruinTime Y u ω) n) ((min_eq_left hω).trans hk.symm)]
  have hoff : Set.EqOn (fun ω ↦ exp (R * ∑ i ∈ Finset.range n, Y i ω)) (fun ω ↦ exp (R *
      stoppedValue (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω)
        (fun ω ↦ min (ruinTime Y u ω) n) ω)) {ω | ruinTime Y u ω ≤ n}ᶜ :=
    fun ω (hω : ¬ ruinTime Y u ω ≤ n) ↦ by
      simp only [stoppedValue_of_eq (τ := fun ω ↦ min (ruinTime Y u ω) n)
        ((min_eq_right (le_of_not_ge hω)).trans (Nat.cast_withTop n))]
  -- The stopped martingale has the integral of the martingale at time `0`, which is `1`.
  have hmean : ∫ ω, exp (R * stoppedValue (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (fun ω ↦ min (ruinTime Y u ω) n) ω) ∂P = 1 := by
    rw [integral_congr_ae h, integral_condExp hτ.measurableSpace_le, Nat.cast_withTop,
      stoppedValue_const, ← setIntegral_univ,
      ← hM.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ]
    simp
  refine ⟨hint.integrableOn.congr_fun hon.symm hA, ?_⟩
  rw [setIntegral_congr_fun hA hon, setIntegral_congr_fun hA.compl hoff,
    integral_add_compl hA hint, hmean]

/-- Before the time of ruin the walk is at most the capital, so the integral of `exp (R Sₙ)` over
`{n < τ}` is at most `exp (R u / 2) mgf (Y 0) P (R / 2) ^ n`. -/
private theorem setIntegral_exp_mul_sum_lt_ruinTime_le (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hR : 0 ≤ R)
    (hmgf : mgf (Y 0) P R = 1) (u : ℝ) (n : ℕ) :
    ∫ ω in {ω | ruinTime Y u ω ≤ n}ᶜ, exp (R * ∑ i ∈ Finset.range n, Y i ω) ∂P ≤
      exp (R * u / 2) * mgf (Y 0) P (R / 2) ^ n := by
  have := hind.isProbabilityMeasure
  have hM := martingale_exp_mul_sum hY hind hident hmgf
  have hτ := isStoppingTime_ruinTime Y hY u
  -- The moment-generating function of `Sₙ` at `R / 2` is the `n`-th power of that of `Y 0`.
  have hpow : mgf (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) P (R / 2) =
      mgf (Y 0) P (R / 2) ^ n := by
    rw [← Finset.sum_fn, hind.mgf_sum hY, Finset.prod_congr rfl fun i _ ↦
      congrFun (mgf_congr_identDistrib (hident i)) _, Finset.prod_const, Finset.card_range]
  have hint : Integrable (fun ω ↦ exp (R / 2 * ∑ i ∈ Finset.range n, Y i ω)) P := by
    refine mgf_pos_iff.1 (hpow ▸ pow_pos (mgf_pos ?_) n)
    exact integrable_exp_mul_of_le_of_le (a := 0) (b := R) (by simp)
      (integrable_of_integral_eq_one hmgf) (by linarith) (by linarith)
  calc ∫ ω in {ω | ruinTime Y u ω ≤ n}ᶜ, exp (R * ∑ i ∈ Finset.range n, Y i ω) ∂P
      ≤ ∫ ω in {ω | ruinTime Y u ω ≤ n}ᶜ,
          exp (R * u / 2) * exp (R / 2 * ∑ i ∈ Finset.range n, Y i ω) ∂P := by
        refine setIntegral_mono_on (hM.integrable n).integrableOn
          (hint.const_mul _).integrableOn (Filtration.le _ n _ (hτ.measurableSet_le n)).compl
          fun ω hω ↦ ?_
        have hS := sum_le_of_lt_ruinTime (lt_of_not_ge hω)
        rw [← exp_add]
        exact exp_le_exp.2 (by nlinarith)
    _ ≤ ∫ ω, exp (R * u / 2) * exp (R / 2 * ∑ i ∈ Finset.range n, Y i ω) ∂P :=
        setIntegral_le_integral (hint.const_mul _) (ae_of_all _ fun _ ↦ by positivity)
    _ = exp (R * u / 2) * mgf (Y 0) P (R / 2) ^ n := by
        rw [integral_const_mul, ← hpow, mgf]

/-- **The overshoot identity.** For measurable, independent, identically distributed increments
that are not almost surely zero and an adjustment coefficient `R > 0`, the integral of
`exp (R ξ)` over the event of ruin, where `ξ = S_τ - u` is the overshoot of the capital `u` at the
time of ruin `τ`, is `exp (-(R u))`. -/
theorem setIntegral_exp_overshoot (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hne : ¬ Y 0 =ᵐ[P] 0) (hR : 0 < R)
    (hmgf : mgf (Y 0) P R = 1) (u : ℝ) :
    ∫ ω in {ω | ruinTime Y u ω ≠ ⊤},
      exp (R * (stoppedValue (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω) (ruinTime Y u) ω - u)) ∂P =
      exp (-(R * u)) := by
  have := hind.isProbabilityMeasure
  have hτ := isStoppingTime_ruinTime Y hY u
  set f : Ω → ℝ := fun ω ↦
    exp (R * stoppedValue (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω) (ruinTime Y u) ω)
  set A : ℕ → Set Ω := fun n ↦ {ω | ruinTime Y u ω ≤ n} with hA
  have hAm (n : ℕ) : MeasurableSet (A n) := Filtration.le _ n _ (hτ.measurableSet_le n)
  have hAmono : Monotone A := fun m n hmn ω (hω : ruinTime Y u ω ≤ m) ↦
    hω.trans (by exact_mod_cast hmn)
  have hAU : ⋃ n, A n = {ω | ruinTime Y u ω ≠ ⊤} := by
    ext ω
    simp only [hA, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ ne_top_of_le_ne_top (by simp) hn, fun h ↦ ?_⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h
    exact ⟨n, by simp [← hn]⟩
  have hsplit := setIntegral_exp_stoppedValue_add_setIntegral_compl hY hind hident hmgf u
  -- The integral over `{n < τ}` vanishes as `n → ∞`, because `mgf (Y 0) P (R / 2) < 1`.
  have htail : Tendsto (fun n : ℕ ↦ ∫ ω in (A n)ᶜ, exp (R * ∑ i ∈ Finset.range n, Y i ω) ∂P)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ setIntegral_nonneg (hAm n).compl fun _ _ ↦ (exp_pos _).le)
      (setIntegral_exp_mul_sum_lt_ruinTime_le hY hind hident hR.le hmgf u) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mgf_nonneg)
      (mgf_lt_one_of_mgf_eq_one hne (half_pos hR) (half_lt_self hR) hmgf)).const_mul
        (exp (R * u / 2))
  have hhead : Tendsto (fun n : ℕ ↦ ∫ ω in A n, f ω ∂P) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub htail
    rw [sub_zero] at h
    exact h.congr fun n ↦ by linarith [(hsplit n).2]
  -- By monotone convergence, `f` is integrable on the event of ruin.
  have hfm : Measurable f := measurable_exp.comp <| measurable_const.mul <|
    (measurable_stoppedValue (Filtration.stronglyAdapted_natural _
      ).isStronglyProgressive_of_discrete hτ).mono hτ.measurableSpace_le le_rfl
  have hint : IntegrableOn f (⋃ n, A n) P := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, setLIntegral_iUnion_of_directed _ hAmono.directed_le]
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) ENNReal.one_lt_top
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hsplit n).1, ENNReal.ofReal_le_one]
    simp only [norm_of_nonneg (exp_pos _).le]
    linarith [(hsplit n).2, setIntegral_nonneg (μ := P) (hAm n).compl fun ω _ ↦
      (exp_pos (R * ∑ i ∈ Finset.range n, Y i ω)).le]
  have h1 : ∫ ω in {ω | ruinTime Y u ω ≠ ⊤}, f ω ∂P = 1 :=
    hAU ▸ tendsto_nhds_unique (tendsto_setIntegral_of_monotone hAm hAmono hint) hhead
  simp_rw [mul_sub, sub_eq_add_neg, exp_add]
  rw [integral_mul_const, h1, one_mul]

/-- For measurable, independent, identically distributed increments that are not almost surely
zero and admit an adjustment coefficient, ruin has positive probability from every capital. -/
theorem ruinProb_pos (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hne : ¬ Y 0 =ᵐ[P] 0) (hR : 0 < R)
    (hmgf : mgf (Y 0) P R = 1) (u : ℝ) : 0 < ruinProb P Y u := by
  rw [ruinProb_eq_measure_ruinTime_ne_top, pos_iff_ne_zero]
  intro h
  have := setIntegral_exp_overshoot hY hind hident hne hR hmgf u
  rw [setIntegral_measure_zero _ h] at this
  exact (exp_pos _).ne' this.symm

/-- **The strict form of Lundberg's inequality.** For measurable, independent, identically
distributed increments that are not almost surely zero and an adjustment coefficient `R > 0`,
the ruin probability from capital `u` is strictly less than `exp (-(R u))`. -/
theorem ruinProb_lt_exp (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hne : ¬ Y 0 =ᵐ[P] 0) (hR : 0 < R)
    (hmgf : mgf (Y 0) P R = 1) (u : ℝ) : ruinProb P Y u < ENNReal.ofReal (exp (-(R * u))) := by
  have := hind.isProbabilityMeasure
  have hpos := ruinProb_pos hY hind hident hne hR hmgf u
  have h := setIntegral_exp_overshoot hY hind hident hne hR hmgf u
  rw [ruinProb_eq_measure_ruinTime_ne_top] at hpos ⊢
  set s := {ω | ruinTime Y u ω ≠ ⊤}
  set g : Ω → ℝ := fun ω ↦ exp (R * (stoppedValue (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω)
    (ruinTime Y u) ω - u))
  have hs : MeasurableSet s := by
    simpa only [s, ruinTime_ne_top_iff] using measurableSet_ruin Y hY u
  -- The overshoot is positive, so `g > 1` on the event of ruin.
  have hg (ω : Ω) (hω : ω ∈ s) : 1 < g ω :=
    one_lt_exp_iff.2 (mul_pos hR (sub_pos.2 (lt_stoppedValue_ruinTime hω)))
  have hgi : IntegrableOn g s P := Integrable.of_integral_ne_zero (h ▸ (exp_pos _).ne')
  have hlt : 0 < ∫ ω in s, (g ω - 1) ∂P := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hs).2 (ae_of_all _ fun ω hω ↦ sub_nonneg.2 (hg ω hω).le))
      (hgi.sub (integrableOn_const (measure_ne_top P s)))]
    rwa [Set.inter_eq_right.2 fun ω hω ↦ Function.mem_support.2 (sub_ne_zero.2 (hg ω hω).ne')]
  rw [integral_sub hgi (integrableOn_const (measure_ne_top P s)), h, setIntegral_const,
    smul_eq_mul, mul_one, sub_pos] at hlt
  rw [← ENNReal.ofReal_toReal (measure_ne_top P s)]
  exact (ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).2 hlt

/-- For measurable, independent, identically distributed increments that are not almost surely
zero and an adjustment coefficient `R > 0`, the ruin probability from capital `u` is
`exp (-(R u))` divided by the conditional mean of `exp (R ξ)` given ruin, where `ξ` is the
overshoot of `u` at the time of ruin. -/
theorem ruinProb_eq_exp_div_setAverage (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hne : ¬ Y 0 =ᵐ[P] 0) (hR : 0 < R)
    (hmgf : mgf (Y 0) P R = 1) (u : ℝ) :
    ruinProb P Y u = ENNReal.ofReal (exp (-(R * u)) /
      ⨍ ω in {ω | ruinTime Y u ω ≠ ⊤},
        exp (R * (stoppedValue (fun n ω ↦ ∑ i ∈ Finset.range n, Y i ω) (ruinTime Y u) ω - u))
          ∂P) := by
  have := hind.isProbabilityMeasure
  rw [ruinProb_eq_measure_ruinTime_ne_top, setAverage_eq,
    setIntegral_exp_overshoot hY hind hident hne hR hmgf u]
  simp [div_mul_cancel_right₀ (exp_pos _).ne', measureReal_def]

end TauCeti.Probability
