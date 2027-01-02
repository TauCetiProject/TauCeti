/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Small-rate estimates for Poisson counts

Factorial moments bound the probability of at least `k` occurrences by `r ^ k / k!`.
In particular, two or more occurrences have probability at most `r² / 2`, whereas the
one-occurrence probability differs from `r` by at most `r²`. Both errors are therefore
of smaller order than the rate at zero, including the zero-rate boundary. Consequently the
expectation of a bounded function `g` of the count is `g 0 + r (g 1 - g 0)` up to `3 C r²`,
where `C` bounds `|g|`, and `t⁻¹ (∫ g dPo(r t) - g 0) → r (g 1 - g 0)` as `t ↓ 0`.

For a finite collection of counts the multiple-occurrence bound needs no independence.
Applied to `n` counts of rate `a / n`, it shows that the probability of any cell containing
multiple occurrences tends to zero. This is the subdivision estimate used in microscopic
characterizations of Poisson processes; no process construction is assumed here.

## References

* Vincent Tassion, *Applied Stochastic Processes*, ETH Zürich, Spring 2025, Chapter 6.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology NNReal Nat

namespace TauCeti.Probability

/-- The factorial-moment bound for the upper tail of a Poisson count. It also holds at `k = 0`
and at rate zero. -/
theorem poissonMeasure_real_Ici_le (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r).real (Set.Ici k) ≤ (r : ℝ) ^ k / k ! := by
  have hint : Integrable (fun n : ℕ => (n.descFactorial k : ℝ)) (poissonMeasure r) := by
    simpa only [mixedPoissonMeasure_dirac] using
      (integrable_descFactorial_mixedPoissonMeasure_iff
        (ρ := Measure.dirac r) k).2 (integrable_dirac (by simp))
  have hmoment : ∫ n : ℕ, (n.descFactorial k : ℝ) ∂poissonMeasure r = (r : ℝ) ^ k := by
    simpa only [mixedPoissonMeasure_dirac, integral_dirac] using
      integral_descFactorial_mixedPoissonMeasure (Measure.dirac r) k
  have hle := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun n : ℕ => Nat.cast_nonneg (n.descFactorial k)) hint (k ! : ℝ)
  rw [hmoment] at hle
  refine (le_div_iff₀ (by positivity : (0 : ℝ) < k !)).2 ?_
  calc
    (poissonMeasure r).real (Set.Ici k) * k ! ≤
        (poissonMeasure r).real {n : ℕ | (k ! : ℝ) ≤ n.descFactorial k} * k ! := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine measureReal_mono ?_
      intro n hn
      exact_mod_cast (Nat.descFactorial_self k ▸ Nat.descFactorial_le k hn)
    _ ≤ (r : ℝ) ^ k := by simpa only [mul_comm] using hle

/-- Two or more occurrences have probability at most half the squared rate. -/
theorem poissonMeasure_real_Ici_two_le (r : ℝ≥0) :
    (poissonMeasure r).real (Set.Ici 2) ≤ (r : ℝ) ^ 2 / 2 := by
  simpa using poissonMeasure_real_Ici_le r 2

/-- The error in replacing the one-occurrence probability by the rate is at most the
squared rate, uniformly for all nonnegative rates. -/
theorem abs_poissonMeasure_real_singleton_one_sub_le (r : ℝ≥0) :
    |(poissonMeasure r).real {1} - r| ≤ (r : ℝ) ^ 2 := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.coe_nonneg)
  have hl := Real.one_sub_le_exp_neg (r : ℝ)
  rw [poissonMeasure_real_singleton]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [abs_of_nonpos (by nlinarith [r.coe_nonneg])]
  nlinarith [mul_le_mul_of_nonneg_left hl r.coe_nonneg]

/-- The one-occurrence probability is `r + o(r)` as the nonnegative rate tends to zero. -/
theorem isLittleO_poissonMeasure_real_singleton_one_sub :
    (fun r : ℝ≥0 => (poissonMeasure r).real {1} - r) =o[𝓝 0] fun r => (r : ℝ) := by
  refine (isBigO_of_le (𝓝 0) (g := fun r : ℝ≥0 => (r : ℝ) ^ 2) fun r => ?_).trans_isLittleO
    ((isLittleO_pow_id one_lt_two).comp_tendsto
      (NNReal.continuous_coe.tendsto' 0 0 rfl))
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (r : ℝ))] using
    abs_poissonMeasure_real_singleton_one_sub_le r

/-- The multiple-occurrence probability is `o(r)` as the nonnegative rate tends to zero. -/
theorem isLittleO_poissonMeasure_real_Ici_two :
    (fun r : ℝ≥0 => (poissonMeasure r).real (Set.Ici 2)) =o[𝓝 0] fun r => (r : ℝ) := by
  refine (isBigO_of_le' (𝓝 0) (c := (1 / 2 : ℝ))
    (g := fun r : ℝ≥0 => (r : ℝ) ^ 2) fun r => ?_).trans_isLittleO
    ((isLittleO_pow_id one_lt_two).comp_tendsto
      (NNReal.continuous_coe.tendsto' 0 0 rfl))
  simpa [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
    abs_of_nonneg (sq_nonneg (r : ℝ)), div_eq_mul_inv, mul_comm] using
    poissonMeasure_real_Ici_two_le r

/-- **Expectations at a small rate.** If `|g n| ≤ C` for all `n`, then the expectation of `g`
under the Poisson law of rate `r` differs from its first-order expansion `g 0 + r (g 1 - g 0)` by
at most `3 C r²`. -/
theorem abs_integral_poissonMeasure_sub_le {g : ℕ → ℝ} {C : ℝ} (hg : ∀ n, |g n| ≤ C)
    (r : ℝ≥0) : |∫ n, g n ∂poissonMeasure r - (g 0 + r * (g 1 - g 0))| ≤ 3 * C * (r : ℝ) ^ 2 := by
  -- Recentre at `g 0`: the function `h = g - g 0` vanishes at `0` and is bounded by `2 C`.
  set h : ℕ → ℝ := fun n => g n - g 0 with h_def
  have hh (n : ℕ) : |h n| ≤ 2 * C := (abs_sub _ _).trans (by linarith [hg n, hg 0])
  have hint (s : Set ℕ) : Integrable (s.indicator h) (poissonMeasure r) :=
    (integrable_const (2 * C)).mono' .of_discrete (ae_of_all _ fun n => by
      rw [Real.norm_eq_abs]
      by_cases hn : n ∈ s
      · simpa [hn] using hh n
      · simpa [hn] using (abs_nonneg _).trans (hh n))
  -- Since `h 0 = 0`, `h` is the sum of its restrictions to `{1}` and to `[2, ∞)`.
  have hsplit : h = fun n => ({1} : Set ℕ).indicator h n + (Set.Ici 2).indicator h n := by
    funext n
    rcases n with _ | _ | n <;> simp [h_def]
  have hint_h : Integrable h (poissonMeasure r) := by
    rw [hsplit]
    exact (hint _).add (hint _)
  have hI : ∫ n, g n ∂poissonMeasure r =
      g 0 + (poissonMeasure r).real {1} * h 1 + ∫ n in Set.Ici 2, h n ∂poissonMeasure r := by
    have hg' : g = fun n => h n + g 0 := by funext n; simp [h_def]
    rw [hg', integral_add hint_h (integrable_const _), integral_const, probReal_univ, one_smul]
    conv_lhs => rw [hsplit]
    rw [integral_add (hint _) (hint _), integral_indicator (measurableSet_singleton 1),
      integral_singleton, integral_indicator measurableSet_Ici, smul_eq_mul]
    ring
  have h1 := abs_poissonMeasure_real_singleton_one_sub_le r
  have h2 : |∫ n in Set.Ici 2, h n ∂poissonMeasure r| ≤
      2 * C * (poissonMeasure r).real (Set.Ici 2) := by
    have := norm_setIntegral_le_of_norm_le_const (f := h)
      (measure_lt_top (poissonMeasure r) (Set.Ici 2)) fun n _ =>
        (Real.norm_eq_abs (h n)).le.trans (hh n)
    simpa only [Real.norm_eq_abs] using this
  have h3 := poissonMeasure_real_Ici_two_le r
  have hC : 0 ≤ C := (abs_nonneg _).trans (hg 0)
  rw [hI, show g 1 - g 0 = h 1 by simp [h_def]]
  calc |g 0 + (poissonMeasure r).real {1} * h 1 + ∫ n in Set.Ici 2, h n ∂poissonMeasure r -
        (g 0 + r * h 1)|
      = |((poissonMeasure r).real {1} - r) * h 1 + ∫ n in Set.Ici 2, h n ∂poissonMeasure r| := by
        congr 1; ring
    _ ≤ |(poissonMeasure r).real {1} - r| * |h 1| +
        |∫ n in Set.Ici 2, h n ∂poissonMeasure r| := by
        rw [← abs_mul]
        exact abs_add_le _ _
    _ ≤ (r : ℝ) ^ 2 * (2 * C) + 2 * C * ((r : ℝ) ^ 2 / 2) := by
        gcongr
        · exact hh 1
        · exact h2.trans (by gcongr)
    _ = 3 * C * (r : ℝ) ^ 2 := by ring

/-- **The derivative at rate zero.** For a bounded `g` and a rate `r`,
`t⁻¹ (∫ g dPo(r t) - g 0) → r (g 1 - g 0)` as `t ↓ 0`: at small times, a Poisson count of rate `r`
is `1` with probability about `r t`, and larger values are of smaller order. -/
theorem tendsto_integral_poissonMeasure_mul_sub_div {g : ℕ → ℝ} (hg : ∃ C, ∀ n, |g n| ≤ C)
    (r : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 => (∫ n, g n ∂poissonMeasure (r * t) - g 0) / t) (𝓝[>] 0)
      (𝓝 (r * (g 1 - g 0))) := by
  obtain ⟨C, hC⟩ := hg
  -- The error is at most `3 C r² t`, which tends to `0`.
  have hlim : Tendsto (fun t : ℝ≥0 => 3 * C * (r : ℝ) ^ 2 * t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using ((NNReal.continuous_coe.tendsto 0).const_mul (3 * C * (r : ℝ) ^ 2)))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ hlim)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have h := abs_integral_poissonMeasure_sub_le hC (r * t)
  rw [Real.norm_eq_abs, div_sub' ht'.ne', abs_div, abs_of_pos ht', div_le_iff₀ ht']
  calc |∫ n, g n ∂poissonMeasure (r * t) - g 0 - t * (r * (g 1 - g 0))|
      = |∫ n, g n ∂poissonMeasure (r * t) - (g 0 + ((r * t : ℝ≥0) : ℝ) * (g 1 - g 0))| := by
        push_cast
        congr 1; ring
    _ ≤ 3 * C * ((r * t : ℝ≥0) : ℝ) ^ 2 := h
    _ = 3 * C * (r : ℝ) ^ 2 * t * t := by
        push_cast
        ring

/-- A union bound for multiple occurrences in finitely many Poisson counts. Neither
independence nor equal rates are required. -/
theorem measureReal_exists_two_le_of_hasLaw_poissonMeasure {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℕ} {r : ι → ℝ≥0}
    (hX : ∀ i, HasLaw (X i) (poissonMeasure (r i)) P) :
    P.real {ω | ∃ i, 2 ≤ X i ω} ≤ ∑ i, (r i : ℝ) ^ 2 / 2 := by
  have hevent : {ω | ∃ i, 2 ≤ X i ω} = ⋃ i, {ω | 2 ≤ X i ω} := by ext; simp
  rw [hevent]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [(hX i).measureReal_eq (p := fun n => 2 ≤ n) .of_discrete]
  exact poissonMeasure_real_Ici_two_le (r i)

/-- With rate `a / n` in each of `n` cells, the probability of any multiple occurrence
vanishes as the subdivision is refined. The counts need not be independent. -/
theorem tendsto_measureReal_exists_two_le_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (a : ℝ≥0) {X : (n : ℕ) → Fin n → Ω → ℕ}
    (hX : ∀ n i, HasLaw (X n i) (poissonMeasure (a / n)) P) :
    Tendsto (fun n => P.real {ω | ∃ i, 2 ≤ X n i ω}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat ((a : ℝ) ^ 2 / 2))
  refine (measureReal_exists_two_le_of_hasLaw_poissonMeasure (hX n)).trans ?_
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_div, NNReal.coe_natCast]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    exact le_of_eq (by field_simp)

end TauCeti.Probability
