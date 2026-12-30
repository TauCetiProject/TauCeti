/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.StrongLaw
public import TauCeti.Probability.HasLaw
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.Sum
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Poisson.SizeBias
public import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Renewal processes with exponential increments

Let the increments `T 0, T 1, …` of a renewal process be independent with the exponential law of
rate `r`. Then the `n`-th arrival time has the gamma (Erlang) law of shape `n` and rate `r`,
and the count `N t` of arrivals in `[0, t]` has the Poisson law of mean `r * t`. Consequently the
renewal function is linear, `𝔼[N t] = r * t`. The long-run count per unit time converges
almost surely to `r`; this last assertion needs only pairwise independence of the increments.

The count law follows from the duality between gamma and Poisson laws. For `n ≥ 1`,
`n ≤ N t` holds exactly when the `n`-th arrival is at most `t`, so `P(n ≤ N t)` is the gamma cdf
`P(n, r * t)`, the regularized lower incomplete gamma function. This is also the mass that the
Poisson law of mean `r * t` gives to `{k | n ≤ k}`, and the upper tails determine a probability
law on `ℕ`. The exponential law has no atom at zero, so the process does not explode and the
natural-valued count `renewalCountNat` agrees almost surely with the extended count.

The increments are real-valued in the hypotheses through their coercions, because Mathlib's
exponential law `ProbabilityTheory.expMeasure` lives on `ℝ`. No separate positivity hypothesis on
the rate `r : ℝ≥0` is needed: `expMeasure 0` is the zero measure, which is not the law of a random
variable on a probability space. Under mutual independence (`iIndepFun`) this excludes `r = 0`.
Under pairwise independence alone, as in the almost sure rate theorem, `r = 0` forces `P = 0` and
the almost sure claim is vacuous, while `r > 0` makes `P` a probability measure.

Nonexplosion only needs the rates to be bounded, and no independence: if the `n`-th increment is
exponential of rate `ρ n ≤ M`, then for every `a > 0` the increments are below `a` from some index
on only with probability at most `1 - e^(-M a)`.

## Main results

* `TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure_of_le` — exponential increments
  with bounded rates do not explode.
* `TauCeti.Probability.hasLaw_arrival_gammaMeasure` — the `n`-th arrival time is
  `Gamma(n, r)`-distributed for `n ≠ 0`.
* `TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure` — the count at time `t` is
  Poisson with mean `r * t`.
* `TauCeti.Probability.lintegral_renewalCount_of_expMeasure`,
  `TauCeti.Probability.integral_renewalCountNat_of_expMeasure` — the renewal function is
  `t ↦ r * t`.
* `TauCeti.Probability.ae_tendsto_renewalCountNat_div_of_expMeasure` — the almost-sure
  long-run arrival rate is `r`, along the full nonnegative real time axis.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  2nd edition, Wiley, 1971, Chapter I, §4 and Chapter XI, §1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0}

/-- **Nonexplosion with bounded exponential rates.** If the `n`-th increment is exponential of
rate `ρ n`, where the rates are bounded by `M`, then almost surely the arrival times tend to
infinity. No independence is needed: the paths on which every increment from some index on is
below `a > 0` have probability at most `1 - e^(-M a)`, which tends to `0` with `a`. -/
theorem ae_tendsto_arrival_atTop_of_expMeasure_of_le {ρ : ℕ → ℝ≥0} {M : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (ρ n)) P) (hρ : ∀ n, ρ n ≤ M) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival T n ω) atTop atTop := by
  -- A single increment is below `a` with probability at most `1 - e^(-M a)`.
  have hsmall (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
      P {ω | (T n ω : ℝ) < a} ≤ ENNReal.ofReal (1 - Real.exp (-(M * a))) := by
    rw [(hlaw n).measure_eq measurableSet_Iio]
    rcases (show 0 ≤ ρ n from zero_le).eq_or_lt with h0 | hpos
    · simp [← h0]
    have hpos' : (0 : ℝ) < ρ n := NNReal.coe_pos.2 hpos
    have := isProbabilityMeasure_expMeasure hpos'
    calc expMeasure (ρ n) {x | x < a} ≤ expMeasure (ρ n) (Iic a) :=
          measure_mono fun x hx ↦ le_of_lt hx
      _ = ENNReal.ofReal (1 - Real.exp (-(ρ n * a))) := by
          rw [← ofReal_cdf, cdf_expMeasure_eq hpos', ite_eq_left ha]
      _ ≤ ENNReal.ofReal (1 - Real.exp (-(M * a))) := by
          gcongr
          exact_mod_cast hρ n
  -- So do the paths on which the increments are eventually below `a`, and the explosive paths.
  have hbad {a : ℝ} (ha : 0 < a) : P {ω | ¬Tendsto (fun n ↦ arrival T n ω) atTop atTop} ≤
      ENNReal.ofReal (1 - Real.exp (-(M * a))) := by
    have hsub : {ω | ¬Tendsto (fun n ↦ arrival T n ω) atTop atTop} ⊆
        ⋃ N, {ω | ∀ n, N ≤ n → (T n ω : ℝ) < a} := by
      intro ω hω
      have hfreq : ¬∃ᶠ n in atTop, a.toNNReal ≤ T n ω := fun h ↦
        hω (tendsto_arrival_atTop_of_frequently_le (Real.toNNReal_pos.2 ha) h)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 hfreq)
      exact mem_iUnion.2 ⟨N, fun n hn ↦ by
        simpa [Real.toNNReal_le_iff_le_coe] using hN n hn⟩
    refine (measure_mono hsub).trans ?_
    have hmono : Monotone fun N ↦ {ω | ∀ n, N ≤ n → (T n ω : ℝ) < a} :=
      fun _ _ hNN' _ hω n hn ↦ by
        rw [mem_ofPred_eq] at hω
        exact hω n (hNN'.trans hn)
    rw [hmono.measure_iUnion]
    refine iSup_le fun N ↦ (measure_mono fun ω hω ↦ ?_).trans (hsmall N ha.le)
    rw [mem_ofPred_eq] at hω ⊢
    exact hω N le_rfl
  have hlim : Tendsto (fun a : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-(M * a)))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun a : ℝ ↦ 1 - Real.exp (-(M * a)) := by fun_prop
    simpa [Function.comp_def] using
      ((ENNReal.continuous_ofReal.comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
  refine ae_iff.2 (le_antisymm (ge_of_tendsto hlim ?_) zero_le)
  filter_upwards [self_mem_nhdsWithin] with a ha using hbad ha

open scoped Fin.NatCast in
/-- For alternating exponential rates, the arrivals almost surely tend to infinity. -/
theorem _root_.ProbabilityTheory.iIndepFun.ae_tendsto_arrival_atTop_of_alternating_expMeasure
    {ρ : Fin 2 → ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (ρ n)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival T n ω) atTop atTop := by
  -- A summable sequence of gaps would have a summable even subsequence.
  have hi := mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0)
  have he (n : ℕ) : HasLaw (fun ω ↦ (T (2 * n) ω : ℝ)) (expMeasure (ρ 0)) P := by
    have h : ((2 * n : ℕ) : Fin 2) = 0 := Fin.natCast_eq_zero.mpr (dvd_mul_right _ _)
    simpa only [h] using hlaw (2 * n)
  filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure (hindep.precomp hi) he] with ω hω
  simp only [arrival_def, ← NNReal.not_summable_iff_tendsto_nat_atTop] at hω ⊢
  exact fun hs ↦ hω (NNReal.summable_comp_injective hs hi)

/-- **Erlang arrival times.** For independent exponential increments of rate `r`, the `n`-th
arrival time has the gamma law of shape `n` and rate `r` whenever `n ≠ 0`. -/
theorem hasLaw_arrival_gammaMeasure (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) {n : ℕ} (hn : n ≠ 0) :
    HasLaw (fun ω ↦ (arrival T n ω : ℝ)) (gammaMeasure n r) P := by
  have := hindep.isProbabilityMeasure
  have hr := pos_of_hasLaw_expMeasure (hlaw 0)
  have hindep' : iIndepFun (fun i ω ↦ (T i ω : ℝ)) P :=
    hindep.comp (fun _ x ↦ (x : ℝ)) fun _ ↦ measurable_coe_nnreal_real
  have h := hindep'.hasLaw_sum_gammaMeasure (s := Finset.range n) (a := fun _ ↦ 1)
    (by exact_mod_cast hr) (Finset.nonempty_range_iff.2 hn) (fun _ _ ↦ one_pos)
    (fun i _ ↦ hlaw i)
  simpa [arrival_def] using h

/-- For independent exponential increments of rate `r`, the count at time `t` reaches `n`
with probability `P(n, r * t)`, the regularized lower incomplete gamma function. -/
theorem measure_le_renewalCountNat_of_expMeasure (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) (t : ℝ≥0) {n : ℕ}
    (hn : n ≠ 0) :
    P {ω | n ≤ renewalCountNat T t ω} = ENNReal.ofReal (regularizedGamma n (r * t)) := by
  have := hindep.isProbabilityMeasure
  have hr := pos_of_hasLaw_expMeasure (hlaw 0)
  have hae : {ω | n ≤ renewalCountNat T t ω} =ᵐ[P] {ω | (arrival T n ω : ℝ) ≤ t} := by
    filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure_of_le hlaw fun _ ↦ le_rfl] with ω hω
    simp [le_renewalCountNat_iff hω]
  rw [measure_congr hae, ← ofReal_measureReal,
    measureReal_le_of_hasLaw_gammaMeasure (by exact_mod_cast Nat.pos_of_ne_zero hn)
      (by exact_mod_cast hr) (hasLaw_arrival_gammaMeasure hindep hlaw hn)]

/-- **Poisson counts.** For independent exponential increments of rate `r`, the number of
arrivals in `[0, t]` has the Poisson law of mean `r * t`. -/
theorem hasLaw_renewalCountNat_poissonMeasure (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) (t : ℝ≥0) :
    HasLaw (renewalCountNat T t) (poissonMeasure (r * t)) P := by
  have := hindep.isProbabilityMeasure
  have hm := aemeasurable_renewalCountNat
    (fun n ↦ ((hlaw n).identDistrib_nnreal (hlaw 0)).aemeasurable_fst) t
  refine ⟨hm, Measure.ext_of_Ici _ _ fun n ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Ici]
  cases n with
  | zero => simp
  | succ m =>
    have htail : (Ici (m + 1) : Set ℕ) = {k | m < k} := by
      ext k
      simp
    rw [← ofReal_measureReal (μ := poissonMeasure (r * t)), htail,
      poissonMeasure_tail_eq_regularizedGamma, ← htail, NNReal.coe_mul, ← Nat.cast_succ,
      ← measure_le_renewalCountNat_of_expMeasure hindep hlaw t m.succ_ne_zero]
    simp [preimage]

/-- If the first increment has an exponential law, then the count at time `0` vanishes almost
surely. -/
theorem ae_renewalCountNat_zero_eq_zero_of_expMeasure
    (hlaw : HasLaw (fun ω ↦ (T 0 ω : ℝ)) (expMeasure r) P) :
    ∀ᵐ ω ∂P, renewalCountNat T 0 ω = 0 := by
  filter_upwards [ae_pos_of_hasLaw_expMeasure hlaw] with ω hω
  have h0 : renewalCount T 0 ω = (0 : ℕ) :=
    renewalCount_eq_natCast_iff.2 ⟨by simp, by simpa [arrival_succ] using hω⟩
  exact Nat.le_zero.1 (by exact_mod_cast (natCast_renewalCountNat_le T 0 ω).trans h0.le)

/-- For independent exponential increments of rate `r`, the count at time `t` equals `n` with
the Poisson probability `exp (-(r * t)) * (r * t) ^ n / n!`. -/
theorem measureReal_renewalCountNat_eq_of_expMeasure (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) (t : ℝ≥0) (n : ℕ) :
    P.real {ω | renewalCountNat T t ω = n} =
      Real.exp (-(r * t)) * (r * t) ^ n / n.factorial := by
  rw [(hasLaw_renewalCountNat_poissonMeasure hindep hlaw t).measureReal_eq
    (p := fun k ↦ k = n) .of_discrete, ofPred_eq_eq_singleton, poissonMeasure_real_singleton]
  simp

/-- **The renewal function of exponential increments.** For independent exponential increments of
rate `r`, the expected number of arrivals in `[0, t]` is `r * t`. -/
theorem lintegral_renewalCount_of_expMeasure (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) (t : ℝ≥0) :
    ∫⁻ ω, renewalCount T t ω ∂P = r * t := by
  have hae : ∀ᵐ ω ∂P, (renewalCountNat T t ω : ℝ≥0∞) = renewalCount T t ω := by
    filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure_of_le hlaw fun _ ↦ le_rfl] with ω hω
    exact natCast_renewalCountNat hω t
  rw [← lintegral_congr_ae hae,
    (hasLaw_renewalCountNat_poissonMeasure hindep hlaw t).lintegral_comp
      (f := fun k : ℕ ↦ (k : ℝ≥0∞)) .of_discrete,
    lintegral_natCast_poissonMeasure]
  simp

/-- The real-valued form of `TauCeti.Probability.lintegral_renewalCount_of_expMeasure`: the
natural-valued count at time `t` has mean `r * t`. -/
theorem integral_renewalCountNat_of_expMeasure (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) (t : ℝ≥0) :
    ∫ ω, (renewalCountNat T t ω : ℝ) ∂P = r * t := by
  rw [← Function.comp_def (fun k : ℕ ↦ (k : ℝ)),
    (hasLaw_renewalCountNat_poissonMeasure hindep hlaw t).integral_comp
      .of_discrete,
    integral_natCast_poissonMeasure]
  simp

/-- **The long-run rate of exponential renewals.** For pairwise independent exponential
increments of rate `r`, the count per unit time converges almost surely to `r`. The convergence
holds along all nonnegative real times on one full-measure event, not just along integer
times. The law hypotheses supply a.e. measurability. For `r > 0` they force `P` to be a
probability measure; for `r = 0` they force `P = 0`, and the statement is vacuous. -/
theorem ae_tendsto_renewalCountNat_div_of_expMeasure
    (hindep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (renewalCountNat T t ω : ℝ) / (t : ℝ)) atTop
      (𝓝 (r : ℝ)) := by
  -- If `r = 0` then `expMeasure r = 0`, forcing `P = 0`; otherwise `P` is a probability measure.
  by_cases hr0 : 0 < r
  swap
  · have h0 : P = 0 := by
      rw [← Measure.map_eq_zero_iff (hlaw 0).aemeasurable, (hlaw 0).map_eq,
        expMeasure_of_nonpos (by exact_mod_cast not_lt.1 hr0)]
    simp [h0]
  have hr : 0 < (r : ℝ) := NNReal.coe_pos.2 hr0
  have : IsProbabilityMeasure P :=
    (hlaw 0).isProbabilityMeasure_iff.2 (isProbabilityMeasure_expMeasure hr)
  have hmean : (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P).toReal = (r : ℝ)⁻¹ := by
    have h := integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ (T 0 ω).coe_nonneg)
      (hlaw 0).aemeasurable.aestronglyMeasurable
    rw [(hlaw 0).integral_eq, integral_id_expMeasure hr] at h
    simpa only [ENNReal.ofReal_coe_nnreal] using h.symm
  simpa only [ENNReal.toReal_inv, hmean, inv_inv] using
    ae_tendsto_renewalCountNat_div hindep (fun n ↦ (hlaw n).identDistrib_nnreal (hlaw 0))

end TauCeti.Probability
