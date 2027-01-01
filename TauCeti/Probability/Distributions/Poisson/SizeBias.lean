/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.MeasureTheory.Measure.Weighted
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.SizeBias

/-!
# Size biasing the Poisson distribution

Weighting a Poisson law by the count gives its successor pushforward multiplied by the rate.
Consequently, at positive rate its normalized size-biased law is the law of one plus the original
count. At rate zero the total weight vanishes, so the normalized weighted measure is zero.
In terms of test functions, for a Poisson count `W` of positive rate `r`, the identity
`E[W f(W)] = r E[f(Y)]` holds for all bounded `f` exactly when `Y` has the law of `W + 1`
(`ProbabilityTheory.HasLaw.hasLaw_map_succ_poissonMeasure_iff_forall_bounded`).

The statements use the native natural-number carrier and `Measure.weighted`; no separate
size-biased probability structure is needed. The unnormalized identity also describes integration
of count-weighted observables, including at rate zero.

Pointwise, the identity is the recurrence `(n + 1) Po(r){n + 1} = r Po(r){n}` of the Poisson
masses. This recurrence characterizes the Poisson law among probability measures on `ℕ`. It
makes the masses log-concave, `Po(r){a} Po(r){b + 1} ≤ Po(r){a + 1} Po(r){b}` for `a ≤ b`, and
summed over `{0, …, m}` it gives `∑_{j ≤ m} (r - j) Po(r){j} = r Po(r){m}`.
Evaluated on a set `s`, the identity reads `∫_s n dPo(r) = r Po(r)(s - 1)`; comparing the count with
a constant on `s` gives `r Po(r)(s - 1) ≤ k Po(r)(s)` when `s` lies below `k` and
`k Po(r)(s) ≤ r Po(r)(s - 1)` when it lies above. These inequalities fix the signs in the
increment bound for the solution of the Poisson Stein equation.

## References

* R. Arratia, L. Goldstein, and F. Kochman, *Size bias for one and all*, Probability Surveys 16
  (2019), 1–61, §2, equations (5)–(6).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat

namespace TauCeti.Probability

/-- The recurrence of the Poisson masses, the pointwise form of the size-bias identity:
`(n + 1) Po(r){n + 1} = r Po(r){n}`. -/
theorem add_one_mul_poissonMeasure_real_singleton_add_one (r : ℝ≥0) (n : ℕ) :
    ((n : ℝ) + 1) * (poissonMeasure r).real {n + 1} = r * (poissonMeasure r).real {n} := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ,
    Nat.cast_mul, pow_succ]
  push_cast
  field_simp

/-- The Poisson masses are log-concave: `Po(r){a} Po(r){b + 1} ≤ Po(r){a + 1} Po(r){b}` for
`a ≤ b`. -/
theorem poissonMeasure_real_singleton_mul_le (r : ℝ≥0) {a b : ℕ} (hab : a ≤ b) :
    Po(r).real {a} * Po(r).real {b + 1} ≤ Po(r).real {a + 1} * Po(r).real {b} := by
  have ha := add_one_mul_poissonMeasure_real_singleton_add_one r a
  have hb := add_one_mul_poissonMeasure_real_singleton_add_one r b
  have hrab : 0 ≤ (r : ℝ) * Po(r).real {a} * Po(r).real {b} := by positivity
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.2 hab
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < ((a : ℝ) + 1) * ((b : ℝ) + 1))
  calc ((a : ℝ) + 1) * ((b : ℝ) + 1) * (Po(r).real {a} * Po(r).real {b + 1})
      = ((a : ℝ) + 1) * Po(r).real {a} * (((b : ℝ) + 1) * Po(r).real {b + 1}) := by ring
    _ = ((a : ℝ) + 1) * Po(r).real {a} * (r * Po(r).real {b}) := by rw [hb]
    _ ≤ ((b : ℝ) + 1) * Po(r).real {b} * (r * Po(r).real {a}) := by nlinarith
    _ = ((b : ℝ) + 1) * Po(r).real {b} * (((a : ℝ) + 1) * Po(r).real {a + 1}) := by rw [ha]
    _ = ((a : ℝ) + 1) * ((b : ℝ) + 1) * (Po(r).real {a + 1} * Po(r).real {b}) := by ring

/-- The recurrence summed over `{0, …, m}`, a truncated first moment identity:
`∑_{j ≤ m} (r - j) Po(r){j} = r Po(r){m}`. -/
theorem sum_range_sub_mul_poissonMeasure_real (r : ℝ≥0) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ((r : ℝ) - j) * Po(r).real {j} = r * Po(r).real {m} := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h := add_one_mul_poissonMeasure_real_singleton_add_one r m
    push_cast
    linarith

/-- The recurrence `(k + 1) μ{k + 1} = r μ{k}` characterizes the Poisson law among
probability measures on `ℕ`, including at rate zero. -/
theorem eq_poissonMeasure_iff_singleton_recurrence (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (r : ℝ≥0) :
    μ = poissonMeasure r ↔ ∀ k : ℕ, ((k : ℝ) + 1) * μ.real {k + 1} = r * μ.real {k} := by
  refine ⟨fun h ↦ h.symm ▸ add_one_mul_poissonMeasure_real_singleton_add_one r, fun h ↦ ?_⟩
  -- Compare the two mass functions up to a common factor, without dividing by the rate.
  let c := μ.real {0} / Po(r).real {0}
  have hmass (k : ℕ) : μ.real {k} = c * Po(r).real {k} := by
    induction k with
    | zero =>
      exact (div_mul_cancel₀ _ (by rw [poissonMeasure_real_singleton_zero]; positivity)).symm
    | succ k ih =>
      apply mul_left_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0)
      rw [h, ih, mul_left_comm ((k : ℝ) + 1), add_one_mul_poissonMeasure_real_singleton_add_one,
        mul_left_comm]
  have hsum : ∑' k : ℕ, μ.real {k} = 1 := by
    simpa using (integral_countable (μ := μ) (integrable_const (1 : ℝ))).symm
  simp_rw [hmass, poissonMeasure_real_singleton] at hsum
  rw [tsum_mul_left, (hasSum_one_poissonMeasure r).tsum_eq, mul_one] at hsum
  exact ext_iff_measureReal_singleton.mpr fun k ↦ by simpa [hsum] using hmass k

/-- Count weighting a Poisson measure gives its successor pushforward times the rate.
This unnormalized identity includes rate zero. -/
theorem withDensity_natCast_poissonMeasure (r : ℝ≥0) :
    (poissonMeasure r).withDensity (fun n : ℕ ↦ (n : ℝ≥0∞)) =
      (r : ℝ≥0∞) • (poissonMeasure r).map Nat.succ := by
  apply Measure.ext_of_singleton
  intro n
  rw [withDensity_apply _ (measurableSet_singleton n), lintegral_singleton,
    _root_.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) (measurableSet_singleton n)]
  cases n with
  | zero =>
    have hpre : Nat.succ ⁻¹' {0} = ∅ := by ext k; simp
    simp [hpre]
  | succ n =>
    have hpre : Nat.succ ⁻¹' {n + 1} = {n} := by ext k; simp
    rw [hpre, poissonMeasure_singleton, poissonMeasure_singleton]
    have hmass :
        ((n + 1 : ℕ) : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 1) / (n + 1)!) =
          r * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n !) := by
      simpa only [Nat.cast_add_one, poissonMeasure_real_singleton] using
        add_one_mul_poissonMeasure_real_singleton_add_one r n
    simpa only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ)),
      ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
      using congrArg ENNReal.ofReal hmass

/-- **The size-bias identity of the Poisson law** in integral form, for every function on `ℕ`:
`E[N f(N)] = r E[f(N + 1)]` for `N` Poisson of rate `r` and `f` with values in a real normed
space. If `n ↦ f (n + 1)` is not integrable then both sides are `0`. -/
theorem integral_natCast_smul_poissonMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ≥0) (f : ℕ → E) :
    ∫ n, (n : ℝ) • f n ∂poissonMeasure r = (r : ℝ) • ∫ n, f (n + 1) ∂poissonMeasure r := by
  have h := congrArg (fun ν : Measure ℕ ↦ ∫ k, f k ∂ν) (withDensity_natCast_poissonMeasure r)
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp),
    integral_smul_measure, integral_map (by fun_prop) .of_discrete] at h
  simpa using h

/-- The count weight of a set under a Poisson law is the rate times the mass of its preimage under
`Nat.succ`: `∑_{n ∈ s} n Po(r){n} = r Po(r)(s - 1)`. -/
theorem setLIntegral_natCast_poissonMeasure (r : ℝ≥0) (s : Set ℕ) :
    ∫⁻ n in s, (n : ℝ≥0∞) ∂poissonMeasure r = r * poissonMeasure r (Nat.succ ⁻¹' s) := by
  rw [← withDensity_apply _ .of_discrete, withDensity_natCast_poissonMeasure,
    _root_.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) .of_discrete]

/-- The total count weight under a Poisson law is its rate, as a nonnegative extended integral. -/
@[simp]
theorem lintegral_natCast_poissonMeasure (r : ℝ≥0) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure r = r := by
  simpa using setLIntegral_natCast_poissonMeasure r univ

/-- On a set of counts at most `k`, the size-bias identity gives
`r Po(r)(s - 1) ≤ k Po(r)(s)`. -/
theorem coe_mul_poissonMeasure_preimage_succ_le (r : ℝ≥0) {s : Set ℕ} {k : ℕ}
    (hs : ∀ n ∈ s, n ≤ k) :
    (r : ℝ≥0∞) * poissonMeasure r (Nat.succ ⁻¹' s) ≤ k * poissonMeasure r s := by
  rw [← setLIntegral_natCast_poissonMeasure, ← setLIntegral_const]
  exact setLIntegral_mono measurable_const fun n hn ↦ by exact_mod_cast hs n hn

/-- On a set of counts at least `k`, the size-bias identity gives
`k Po(r)(s) ≤ r Po(r)(s - 1)`. -/
theorem natCast_mul_poissonMeasure_le_coe_mul_preimage_succ (r : ℝ≥0) {s : Set ℕ} {k : ℕ}
    (hs : ∀ n ∈ s, k ≤ n) :
    (k : ℝ≥0∞) * poissonMeasure r s ≤ r * poissonMeasure r (Nat.succ ⁻¹' s) := by
  rw [← setLIntegral_natCast_poissonMeasure, ← setLIntegral_const]
  exact setLIntegral_mono .of_discrete fun n hn ↦ by exact_mod_cast hs n hn

/-- The size-bias inequality on `{1, …, k}`: `r Po(r)({0, …, k - 1}) ≤ k Po(r)({1, …, k})`. -/
theorem coe_mul_poissonMeasure_real_Iio_le (r : ℝ≥0) (k : ℕ) :
    (r : ℝ) * Po(r).real (Iio k) ≤ k * Po(r).real (Ioc 0 k) := by
  have h := coe_mul_poissonMeasure_preimage_succ_le r (s := Ioc 0 k) fun n hn ↦ hn.2
  rw [show Nat.succ ⁻¹' Ioc 0 k = Iio k by
    ext n; simp only [mem_preimage, mem_Ioc, mem_Iio]; omega] at h
  simpa [ENNReal.toReal_mul, measureReal_def] using ENNReal.toReal_mono (by finiteness) h

/-- The size-bias inequality on `{k + 1, k + 2, …}`: `k Po(r)({k + 1, …}) ≤ r Po(r)({k, …})`. -/
theorem natCast_mul_poissonMeasure_real_Ioi_le (r : ℝ≥0) (k : ℕ) :
    (k : ℝ) * Po(r).real (Ioi k) ≤ r * Po(r).real (Ici k) := by
  have h := natCast_mul_poissonMeasure_le_coe_mul_preimage_succ r (s := Ioi k) (k := k)
    fun n hn ↦ le_of_lt hn
  rw [show Nat.succ ⁻¹' Ioi k = Ici k by
    ext n; simp only [mem_preimage, mem_Ioi, mem_Ici]; omega] at h
  simpa [ENNReal.toReal_mul, measureReal_def] using ENNReal.toReal_mono (by finiteness) h

/-- At positive rate the size-biased Poisson law is the law of one plus a Poisson count.
At rate zero its total count weight vanishes and the normalized weighted law is zero. -/
@[simp]
theorem weighted_poissonMeasure (r : ℝ≥0) :
    (poissonMeasure r).weighted (fun n : ℕ ↦ (n : ℝ≥0)) =
      if r = 0 then 0 else (poissonMeasure r).map Nat.succ := by
  by_cases hr : r = 0
  · subst r
    simp
  rw [ite_eq_right hr, Measure.weighted_def]
  simp only [ENNReal.coe_natCast, lintegral_natCast_poissonMeasure,
    withDensity_natCast_poissonMeasure, smul_smul]
  rw [ENNReal.inv_mul_cancel (by exact_mod_cast hr) ENNReal.coe_ne_top, one_smul]

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

/-- Adding one to a Poisson variable realizes its size-biased law at positive rate. -/
theorem succ_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {r : ℝ≥0} (hX : HasLaw X (poissonMeasure r) P) (hr : r ≠ 0) :
    HasLaw (fun ω ↦ Nat.succ (X ω))
      ((poissonMeasure r).weighted (fun n : ℕ ↦ (n : ℝ≥0))) P := by
  rw [TauCeti.Probability.weighted_poissonMeasure, ite_eq_right hr]
  exact (hasLaw_map (by fun_prop : Measurable Nat.succ).aemeasurable).comp hX

/-- **The size-bias identity of a Poisson count.** For a Poisson count `W` with rate `r ≠ 0`, a
variable `Y` has the law of `W + 1` exactly when `E[W f(W)] = r E[f(Y)]` for every bounded
`f : ℕ → ℝ`. -/
theorem hasLaw_map_succ_poissonMeasure_iff_forall_bounded {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {W : Ω → ℕ} {Y : Ω' → ℕ} {r : ℝ≥0}
    (hW : HasLaw W (poissonMeasure r) P) (hr : r ≠ 0) :
    HasLaw Y ((poissonMeasure r).map Nat.succ) P' ↔ ∀ f : ℕ → ℝ, (∃ C, ∀ k, |f k| ≤ C) →
      ∫ ω, (W ω : ℝ) * f (W ω) ∂P = r * ∫ ω, f (Y ω) ∂P' := by
  have hmean := hW.integral_natCast_poissonMeasure
  have h := TauCeti.Probability.hasLaw_weighted_natCast_iff_forall_bounded (P' := P') (Y := Y)
    (hmean.trans_ne (NNReal.coe_ne_zero.2 hr))
  rwa [hW.map_eq, TauCeti.Probability.weighted_poissonMeasure, ite_eq_right hr, hmean] at h

end ProbabilityTheory.HasLaw
