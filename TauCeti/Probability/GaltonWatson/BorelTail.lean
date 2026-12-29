/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.TotalProgeny
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.BinomialApproximation
import TauCeti.Analysis.SpecialFunctions.Log.Factorial
import TauCeti.Probability.Distributions.Binomial.ConvolutionPower
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.GaltonWatson.Duality
import TauCeti.Probability.GaltonWatson.PoissonExtinction
import TauCeti.Probability.GaltonWatson.ProgenyTail
import TauCeti.Probability.RandomWalk.SubcriticalExploration

/-!
# Exponential bounds for Borel's law

For a Galton–Watson process with Poisson offspring of mean `c > 0`, the total progeny `T` follows
Borel's law, `P(T = k) = e^{-ck} (ck)^{k-1} / k!` for `k ≥ 1`
(`MeasureTheory.Measure.IsGaltonWatson.measure_totalProgeny_eq_of_poissonMeasure`). Stirling's
bounds `√(2πk) (k / e)^k ≤ k! ≤ e √k (k / e)^k` turn it into two-sided bounds governed by the
Cramér rate `I_c = c - 1 - log c` of the Poisson law of mean `c` at `1`:

  `e^{-k I_c} / (e c k √k) ≤ P(T = k) ≤ e^{-k I_c} / (c k √(2πk))`.

The lower bound is an equality at `k = 1`. For `c ≠ 1` the rate `I_c` is positive, and summing
the upper bound over `j ≥ k` bounds the finite part of the upper tail:

  `P(k ≤ T < ∞) ≤ e^{-k I_c} / ((1 - e^{-I_c}) c k √(2πk))`.

These are the estimates on the Poisson progeny tail used for the size of the largest cluster of
the binomial random graph `G(n, c/n)`: in the subcritical phase `0 < c < 1` the lower bound shows
that clusters of `a log n` vertices with `a < 1 / I_c` occur, and in the supercritical phase the
finite part of the tail decays exponentially, so that a cluster of `K log n` vertices is
essentially as likely as survival.

For the binomial offspring law `Bin(m + 1, p)` with `p < 1`, Dwass's formula gives a lower bound of
the same shape. With `l = m p > 0` and `k ≥ 1`,

  `P(T = k) ≥ (1 - p)^{k (m + 1)} (l k)^{k-1} / k! ≥ e^{-k J} / (e l k √k)`,
  `J = (m + 1) p / (1 - p) - 1 - log l`,

and `J` is close to the rate `I_l` when `p` and `m p ^ 2` are small.

## Main results

* `MeasureTheory.Measure.IsGaltonWatson.le_measureReal_totalProgeny_eq_of_poissonMeasure`,
  `MeasureTheory.Measure.IsGaltonWatson.measureReal_totalProgeny_eq_le_of_poissonMeasure`: the
  two-sided bounds on `P(T = k)`;
* `MeasureTheory.Measure.IsGaltonWatson.le_measureReal_le_totalProgeny_of_poissonMeasure`: the
  lower bound on the tail `P(T ≥ k)`;
* `MeasureTheory.Measure.IsGaltonWatson.measureReal_le_totalProgeny_ne_top_le_of_poissonMeasure`:
  the upper bound on the finite part `P(k ≤ T < ∞)` of the tail;
* `MeasureTheory.Measure.IsGaltonWatson.measureReal_lt_totalProgeny_le_of_poissonMeasure`: the
  bound `P(T > t) ≤ 1 - q + q e^{-t I_c}` for every `c`, with `q` the extinction probability. It
  uses the duality principle instead of Stirling's formula;
* `MeasureTheory.Measure.IsGaltonWatson.measureReal_le_totalProgeny_eq_of_binomial`: the tail
  `P(T ≥ k)` for binomial offspring, as a finite sum;
* `MeasureTheory.Measure.IsGaltonWatson.pow_le_measureReal_totalProgeny_eq_of_binomial`,
  `MeasureTheory.Measure.IsGaltonWatson.le_measureReal_totalProgeny_eq_of_binomial`: the lower
  bounds on `P(T = k)` for binomial offspring.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks, Volume 1*, Cambridge University Press
  (2017), §4.3.3 (the Poisson progeny tail in the lower bound on the largest subcritical
  cluster).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω} {c : ℝ≥0}

/-- Borel's mass `e^{-ck} (ck)^{k-1} / k!` written through the rate `I_c = c - 1 - log c`, as
`e^{-k I_c} (k / e)^k / (c k k!)`: the factor `(k / e)^k / k!` is the one Stirling's formula
controls. -/
private lemma exp_neg_mul_mul_pow_div_factorial_eq {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    exp (-(k * c)) * (k * c) ^ (k - 1) / k.factorial =
      exp (-(k * (c - 1 - log c))) * ((k / exp 1) ^ k / (c * k * k.factorial)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hrate : exp (-((m + 1 : ℕ) * (c - 1 - log c))) =
      exp (-((m + 1 : ℕ) * c)) * exp 1 ^ (m + 1) * c ^ (m + 1) := by
    rw [show -((m + 1 : ℕ) * (c - 1 - log c)) =
        -((m + 1 : ℕ) * c) + (m + 1 : ℕ) * 1 + (m + 1 : ℕ) * log c by ring,
      exp_add, exp_add, exp_natCast_mul, exp_natCast_mul, exp_log hc]
  rw [hrate, Nat.add_sub_cancel, div_pow]
  field_simp
  ring

/-- The real Borel mass at `k ≥ 1`. -/
private lemma IsGaltonWatson.measureReal_totalProgeny_eq_of_poissonMeasure
    (h : IsGaltonWatson (poissonMeasure c) Z μ) (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    μ.real {ω | totalProgeny (fun n => Z n ω) = k} =
      exp (-(k * (c - 1 - log c))) * ((k / exp 1) ^ k / (c * k * k.factorial)) := by
  rw [measureReal_def, h.measure_totalProgeny_eq_of_poissonMeasure hk,
    ENNReal.toReal_ofReal (by positivity),
    exp_neg_mul_mul_pow_div_factorial_eq (NNReal.coe_pos.2 hc) hk]

/-- **Lower bound for Borel's law.** For a Galton–Watson process with Poisson offspring of mean
`c`, the total progeny equals `k` with probability at least `e^{-k I_c} / (e c k √k)`, where
`I_c = c - 1 - log c`. This is an equality at `k = 1`; for `k = 0` or `c = 0` the left side is
`0` by the convention `x / 0 = 0`. -/
theorem IsGaltonWatson.le_measureReal_totalProgeny_eq_of_poissonMeasure
    (h : IsGaltonWatson (poissonMeasure c) Z μ) (k : ℕ) :
    exp (-(k * (c - 1 - log c))) / (exp 1 * c * k * √k) ≤
      μ.real {ω | totalProgeny (fun n => Z n ω) = k} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  rw [h.measureReal_totalProgeny_eq_of_poissonMeasure hc hk]
  calc exp (-(k * (c - 1 - log c))) / (exp 1 * c * k * √k)
      = exp (-(k * (c - 1 - log c))) *
          ((k / exp 1) ^ k / (c * k * (exp 1 * √k * (k / exp 1) ^ k))) := by
        field_simp
    _ ≤ exp (-(k * (c - 1 - log c))) * ((k / exp 1) ^ k / (c * k * k.factorial)) := by
        gcongr
        exact TauCeti.factorial_le_exp_one_mul_sqrt_mul_pow hk.ne'

/-- **Upper bound for Borel's law.** For a Galton–Watson process with Poisson offspring of mean
`c > 0`, the total progeny equals `k` with probability at most `e^{-k I_c} / (c k √(2πk))`,
where `I_c = c - 1 - log c`. At `k = 0` both sides are `0`. -/
theorem IsGaltonWatson.measureReal_totalProgeny_eq_le_of_poissonMeasure
    (h : IsGaltonWatson (poissonMeasure c) Z μ) (hc : 0 < c) (k : ℕ) :
    μ.real {ω | totalProgeny (fun n => Z n ω) = k} ≤
      exp (-(k * (c - 1 - log c))) / (c * k * √(2 * π * k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- The total progeny is at least the initial generation `Z 0 = 1`.
    rw [measureReal_def, (isGaltonWatson_iff.1 h).measure_eq (measurableSet_totalProgeny_eq _),
      markovChainLaw_gwKernel_totalProgeny_eq_zero_of_lt zero_lt_one]
    simp
  rw [h.measureReal_totalProgeny_eq_of_poissonMeasure hc hk]
  calc exp (-(k * (c - 1 - log c))) * ((k / exp 1) ^ k / (c * k * k.factorial))
      ≤ exp (-(k * (c - 1 - log c))) *
          ((k / exp 1) ^ k / (c * k * (√(2 * π * k) * (k / exp 1) ^ k))) := by
        gcongr
        exact Stirling.le_factorial_stirling k
    _ = exp (-(k * (c - 1 - log c))) / (c * k * √(2 * π * k)) := by
        field_simp

/-- **Lower bound for the tail of Borel's law.** For a Galton–Watson process with Poisson
offspring of mean `c`, the total progeny is at least `k` with probability at least
`e^{-k I_c} / (e c k √k)`, where `I_c = c - 1 - log c`. -/
theorem IsGaltonWatson.le_measureReal_le_totalProgeny_of_poissonMeasure
    (h : IsGaltonWatson (poissonMeasure c) Z μ) (k : ℕ) :
    exp (-(k * (c - 1 - log c))) / (exp 1 * c * k * √k) ≤
      μ.real {ω | (k : ℕ∞) ≤ totalProgeny (fun n => Z n ω)} := by
  have := h.isProbabilityMeasure
  exact (h.le_measureReal_totalProgeny_eq_of_poissonMeasure k).trans
    (measureReal_mono fun _ hω => (Set.mem_ofPred.1 hω).ge)

/-- **Upper bound for the finite part of the tail of Borel's law.** For a Galton–Watson process
with Poisson offspring of mean `c > 0`, `c ≠ 1`, and `k ≥ 1`, the total progeny is finite and at
least `k` with probability at most `e^{-k I_c} / ((1 - e^{-I_c}) c k √(2πk))`, where
`I_c = c - 1 - log c > 0`. For `c < 1` the total progeny is almost surely finite, so this bounds
the whole tail; for `c > 1` the event of survival, of positive probability, is excluded. -/
theorem IsGaltonWatson.measureReal_le_totalProgeny_ne_top_le_of_poissonMeasure
    (h : IsGaltonWatson (poissonMeasure c) Z μ) (hc : 0 < c) (hc1 : c ≠ 1) {k : ℕ}
    (hk : 1 ≤ k) :
    μ.real {ω | (k : ℕ∞) ≤ totalProgeny (fun n => Z n ω) ∧ totalProgeny (fun n => Z n ω) ≠ ⊤} ≤
      exp (-(k * (c - 1 - log c))) /
        ((1 - exp (-(c - 1 - log c))) * (c * k * √(2 * π * k))) := by
  set I : ℝ := c - 1 - log c
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  have hIpos : 0 < I := by
    have := log_lt_sub_one_of_pos hc' (by exact_mod_cast hc1)
    linarith
  set r : ℝ := exp (-I)
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := exp_lt_one_iff.2 (neg_lt_zero.2 hIpos)
  set A : ℝ := exp (-(k * I)) / (c * k * √(2 * π * k))
  -- Each mass `P(T = k + i)` is at most `A r^i`.
  have hterm (i : ℕ) : μ {ω | totalProgeny (fun n => Z n ω) = (k + i : ℕ)} ≤
      ENNReal.ofReal A * ENNReal.ofReal r ^ i := by
    have := h.isProbabilityMeasure
    rw [← ofReal_measureReal, ← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal
      ((h.measureReal_totalProgeny_eq_le_of_poissonMeasure hc (k + i)).trans ?_)
    have hexp : exp (-((k + i : ℕ) * I)) = exp (-(k * I)) * r ^ i := by
      rw [← exp_natCast_mul, ← exp_add]
      push_cast
      ring_nf
    have hki : (k : ℝ) ≤ (k + i : ℕ) := by exact_mod_cast (by omega : k ≤ k + i)
    rw [hexp]
    calc exp (-(k * I)) * r ^ i / (c * (k + i : ℕ) * √(2 * π * (k + i : ℕ)))
        ≤ exp (-(k * I)) * r ^ i / (c * k * √(2 * π * k)) := by gcongr
      _ = A * r ^ i := by simp only [A]; ring
  -- The event is covered by the events `T = k + i`, so its mass is at most `A / (1 - r)`.
  have hcover : {ω | (k : ℕ∞) ≤ totalProgeny (fun n => Z n ω) ∧
      totalProgeny (fun n => Z n ω) ≠ ⊤} ⊆
      ⋃ i : ℕ, {ω | totalProgeny (fun n => Z n ω) = (k + i : ℕ)} := by
    rintro ω ⟨hkT, hT⟩
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hT
    rw [← hm, Nat.cast_le] at hkT
    exact Set.mem_iUnion.2 ⟨m - k, Set.mem_ofPred.2 (by rw [← hm, Nat.add_sub_cancel' hkT])⟩
  have hmeas := (measure_mono hcover).trans ((measure_iUnion_le _).trans
    (tsum_le_tsum hterm))
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ hr0, ← ENNReal.ofReal_inv_of_pos (by linarith),
    ← ENNReal.ofReal_mul (by positivity)] at hmeas
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas).trans_eq ?_
  rw [div_mul_eq_div_div_swap, div_eq_mul_inv]

/-- **The tail of Borel's law and the survival probability.** For a Galton–Watson process with
Poisson offspring of mean `c` and extinction probability `q`, the total progeny exceeds `t` with
probability at most `1 - q + q e^{-t I_c}`, where `I_c = c - 1 - log c`: the process survives, with
probability `1 - q`, or it dies out and is then a Poisson process with the same rate `I_c` and mean
`c q ≤ 1`, which is strictly below `1` unless `c = 1`. -/
theorem IsGaltonWatson.measureReal_lt_totalProgeny_le_of_poissonMeasure
    (h : IsGaltonWatson (poissonMeasure c) Z μ) (t : ℕ) :
    μ.real {ω | (t : ℕ∞) < totalProgeny (fun n => Z n ω)} ≤
      1 - (poissonMeasure c).extinctionProb +
        (poissonMeasure c).extinctionProb * exp (-(t * (c - 1 - log c))) := by
  have := h.isProbabilityMeasure
  set A := {ω | (t : ℕ∞) < totalProgeny (fun n => Z n ω)}
  set E := {ω | ∃ n, Z n ω = 0}
  have hE : μ.real E = (poissonMeasure c).extinctionProb := h.measureReal_exists_eq_zero
  have hq0 := extinctionProb_poissonMeasure_pos c
  have hcq : c * (poissonMeasure c).extinctionProb ≤ 1 := by
    rcases eq_or_ne c 1 with rfl | hc
    · simpa using extinctionProb_le_one (ν := poissonMeasure 1)
    · exact ((mul_extinctionProb_poissonMeasure_lt_one_iff c).2 hc).le
  have hEmeas : NullMeasurableSet E μ := by
    simp only [E, Set.ofPred_exists]
    exact .iUnion fun n =>
      (h.hasLaw n).aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 0)
  -- Conditioned on extinction, the offspring law is Poisson of mean `c q ≤ 1`.
  have hdual : μ[|E].real A ≤ exp (-(t * (c - 1 - log c))) := by
    have hd := h.cond_extinct_poissonMeasure
    rw [← mul_extinctionProb_poissonMeasure_sub_one_sub_log c]
    exact (ENNReal.toReal_mono (measure_ne_top _ _)
      (hd.measure_lt_totalProgeny_le_convolutionPower t)).trans
      (poissonMeasure_convolutionPower_real_Ici_le_exp_neg hcq
        (by simp [hq0.le]) t)
  have hinter : μ.real (E ∩ A) = (poissonMeasure c).extinctionProb * μ[|E].real A := by
    rw [cond_real_apply hEmeas, hE, mul_div_cancel₀ _ hq0.ne']
  calc μ.real A ≤ μ.real (Eᶜ ∪ E ∩ A) := measureReal_mono fun ω hω => by
        by_cases hωE : ω ∈ E
        · exact .inr ⟨hωE, hω⟩
        · exact .inl hωE
    _ ≤ μ.real Eᶜ + μ.real (E ∩ A) := measureReal_union_le _ _
    _ ≤ _ := by
        rw [probReal_compl_eq_one_sub₀ hEmeas, hE, hinter]
        gcongr

/-! ### Binomial offspring -/

variable {m k : ℕ} {p : unitInterval}

/-- **The tail of the total progeny for binomial offspring.** For a Galton–Watson process with
offspring law `Bin(m, p)`, the total progeny is at least `k` with probability
`1 - ∑_{1 ≤ j < k} C(j m, j - 1) p^{j-1} (1 - p)^{j m - (j - 1)} / j`. -/
theorem IsGaltonWatson.measureReal_le_totalProgeny_eq_of_binomial
    (h : IsGaltonWatson (binomial m p) Z μ) (k : ℕ) :
    μ.real {ω | (k : ℕ∞) ≤ totalProgeny (fun n => Z n ω)} =
      1 - ∑ j ∈ Finset.Ico 1 k, ((j * m).choose (j - 1) : ℝ) * (p : ℝ) ^ (j - 1) *
        (1 - p : ℝ) ^ (j * m - (j - 1)) / j := by
  simpa [binomial_convolutionPower, binomial_real_singleton] using
    h.measureReal_le_totalProgeny_eq_one_sub_sum k

/-- **A Borel-type lower bound for binomial offspring.** For a Galton–Watson process with offspring
law `Bin(m + 1, p)` and `k ≥ 1`, the total progeny equals `k` with probability at least
`(k m p)^{k-1} / k! · (1 - p)^{k (m + 1)}`. For small `p` this is close to Borel's mass
`(k l)^{k-1} / k! · e^{-k l}` with `l = m p`. -/
theorem IsGaltonWatson.pow_le_measureReal_totalProgeny_eq_of_binomial
    (h : IsGaltonWatson (binomial (m + 1) p) Z μ) (hk : 1 ≤ k) :
    (k * (m * p) : ℝ) ^ (k - 1) / k.factorial * (1 - p) ^ (k * (m + 1)) ≤
      μ.real {ω | totalProgeny (fun n => Z n ω) = k} := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have hq0 : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.property.2
  have hmul := congrArg ENNReal.toReal (h.natCast_mul_measure_totalProgeny_eq hk)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def, ← measureReal_def,
    binomial_convolutionPower, binomial_real_singleton, Nat.add_sub_cancel] at hmul
  -- `C(N, j) ≥ (N + 1 - j)^j / j!`, and `N + 1 - j ≥ (j + 1) m` for `N = (j + 1) (m + 1)`.
  have hchoose : (((j + 1 : ℕ) : ℝ) * m) ^ j / j.factorial ≤
      ((j + 1) * (m + 1)).choose j := by
    have h₁ : (j + 1) * m ≤ (j + 1) * (m + 1) + 1 - j := by
      rw [mul_add_one]
      omega
    refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) j ((j + 1) * (m + 1)))
    gcongr
    exact_mod_cast h₁
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (j + 1 : ℕ))
  rw [hmul, Nat.add_sub_cancel]
  calc ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) * (m * p)) ^ j / (j + 1).factorial *
        (1 - p) ^ ((j + 1) * (m + 1)))
      = (((j + 1 : ℕ) : ℝ) * m) ^ j / j.factorial * p ^ j *
          (1 - p) ^ ((j + 1) * (m + 1)) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        simp only [mul_pow]
        field_simp
    _ ≤ _ := by
        gcongr ?_ * _ * ?_
        exact pow_le_pow_of_le_one hq0 (sub_le_self 1 hp0) (Nat.sub_le _ _)

/-- **Exponential lower bound for binomial offspring.** Let `p < 1` and `l = m p`. For a
Galton–Watson process with offspring law `Bin(m + 1, p)`, the total progeny equals `k` with
probability at least `e^{-k J} / (e l k √k)`, where `J = (m + 1) p / (1 - p) - 1 - log l`. For
`k = 0` or `l = 0` the left side is `0` by the convention `x / 0 = 0`. -/
theorem IsGaltonWatson.le_measureReal_totalProgeny_eq_of_binomial
    (h : IsGaltonWatson (binomial (m + 1) p) Z μ) (hp : p < 1) (k : ℕ) :
    exp (-(k * ((m + 1) * p / (1 - p) - 1 - log (m * p)))) / (exp 1 * (m * p) * k * √k) ≤
      μ.real {ω | totalProgeny (fun n => Z n ω) = k} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  rcases (by positivity : (0 : ℝ) ≤ m * p).eq_or_lt with hl | hl
  · simp [← hl]
  have hpow : exp (-(k * ((m + 1) * p / (1 - p)))) ≤ (1 - p : ℝ) ^ (k * (m + 1)) := by
    simpa [mul_assoc, mul_div_assoc] using
      exp_neg_mul_div_one_sub_le_one_sub_pow (u := (p : ℝ)) hp (k * (m + 1))
  refine le_trans ?_ (h.pow_le_measureReal_totalProgeny_eq_of_binomial hk)
  -- Compare with Borel's law of mean `l`, whose lower bound contains Stirling's formula.
  have hborel := (isGaltonWatson_coord (ν := poissonMeasure (m * unitInterval.toNNReal p))
    ).le_measureReal_totalProgeny_eq_of_poissonMeasure k
  rw [measureReal_def, isGaltonWatson_coord.measure_totalProgeny_eq_of_poissonMeasure hk,
    ENNReal.toReal_ofReal (by positivity), NNReal.coe_mul, NNReal.coe_natCast,
    unitInterval.coe_toNNReal] at hborel
  calc exp (-(k * ((m + 1) * p / (1 - p) - 1 - log (m * p)))) / (exp 1 * (m * p) * k * √k)
      = exp (k * (m * p)) * (exp (-(k * (m * p - 1 - log (m * p)))) /
          (exp 1 * (m * p) * k * √k)) * exp (-(k * ((m + 1) * p / (1 - p)))) := by
        rw [mul_div_assoc', div_mul_eq_mul_div, ← exp_add, ← exp_add]
        ring_nf
    _ ≤ exp (k * (m * p)) * (exp (-(k * (m * p))) * (k * (m * p)) ^ (k - 1) / k.factorial) *
          (1 - p) ^ (k * (m + 1)) := by gcongr
    _ = _ := by
        rw [mul_div_assoc, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

end MeasureTheory.Measure
