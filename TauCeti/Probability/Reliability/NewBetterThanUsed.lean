/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# Measures on `ℕ` that are new better than used

A measure `μ` on `ℕ` is *new better than used* when its tails satisfy
`μ(ℕ) μ{n ≥ i + j} ≤ μ{n ≥ i} μ{n ≥ j}` for all `i, j`. For a probability measure this says
`P(X ≥ i + j) ≤ P(X ≥ i) P(X ≥ j)`: a lifetime that has survived to `i` is stochastically at most
a new one. This holds when the tails are log-concave, the discrete form of an increasing failure
rate. Log-concave masses, `μ{a} μ{a + d + e} ≤ μ{a + d} μ{a + e}`, make the tails log-concave, so
the part of such a measure above a threshold `n`, shifted to start at `0`, and the part below `n`,
reflected to start at `0`, are both new better than used.

The second moment of such a measure is controlled by the first: with `Y = X + 1/2`,
`E[Y²] ≤ 2 E[Y]²`, written below as `μ(ℕ) ∫ (2n + 1)² ≤ 2 (∫ (2n + 1))²` so that it makes sense
for every measure. Equivalently, `Var Y ≤ E[Y]²`. The half shift is needed: a Bernoulli variable
with success probability `s < 1/2` is new better than used, but `E[X²] = s > 2 s² = 2 E[X]²`. In
the continuous setting the inequality `E[X²] ≤ 2 E[X]²` for new better than used lifetimes is
classical; it is attained by the exponential law.

Writing `A k = μ{n ≥ k}`, the moments are tail sums, `∫ n = ∑_{k ≥ 1} A k` and
`∫ n (n - 1) = 2 ∑_k k A (k + 1)`, and the new better than used inequality bounds the second sum
by the square of the first through the Cauchy product.

## Main statements

* `TauCeti.Reliability.measure_univ_mul_measure_Ici_add_le`: log-concave tails make a measure
  on `ℕ` new better than used.
* `TauCeti.Reliability.measure_Ici_mul_measure_Ici_add_le`,
  `TauCeti.Reliability.measure_Iio_mul_measure_Iio_sub_le`: for a measure on `ℕ` with
  log-concave masses, the parts above and below a threshold are new better than used, as product
  inequalities between half-lines of the measure.
* `TauCeti.Reliability.map_sub_restrict_Ici_univ_mul_Ici_add_le`,
  `TauCeti.Reliability.map_sub_restrict_Iio_univ_mul_Ici_add_le`: the same for the two parts as
  measures shifted or reflected to start at `0`, the form that the moment bound takes.
* `TauCeti.Reliability.measure_univ_mul_lintegral_two_mul_add_one_sq_le`: the moment bound
  `μ(ℕ) ∫ (2n + 1)² ≤ 2 (∫ (2n + 1))²` for a measure that is new better than used.

## References

* R. E. Barlow and F. Proschan, *Statistical Theory of Reliability and Life Testing*, Holt,
  Rinehart and Winston, 1975, chapter 4 (classes of life distributions and their moments).
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace TauCeti.Reliability

/-- **Log-concave tails are new better than used.** If the tails `A k = μ{n ≥ k}` of a measure
on `ℕ` satisfy `A (i + k + 1) A i ≤ A (i + 1) A (i + k)`, so that the ratio
`A (i + 1) / A i` decreases, then `μ(ℕ) A (i + j) ≤ A i A j`. -/
theorem measure_univ_mul_measure_Ici_add_le {μ : Measure ℕ}
    (h : ∀ i k, μ (Ici (i + k + 1)) * μ (Ici i) ≤ μ (Ici (i + 1)) * μ (Ici (i + k)))
    (i j : ℕ) : μ univ * μ (Ici (i + j)) ≤ μ (Ici i) * μ (Ici j) := by
  simpa using ENNReal.apply_zero_mul_apply_add_le_mul (A := fun k ↦ μ (Ici k))
    (fun _ _ hab ↦ measure_mono (Set.Ici_subset_Ici.2 hab)) h i j

/-- The exchange inequality behind the log-concavity of the upper tails of a measure with
log-concave masses: `μ{t} μ{x ≥ t + k + 1} ≤ μ{t + k} μ{x ≥ t + 1}`. -/
private theorem measure_singleton_mul_measure_Ici_le {μ : Measure ℕ}
    (hμ : ∀ a d e, μ {a} * μ {a + d + e} ≤ μ {a + d} * μ {a + e}) (t k : ℕ) :
    μ {t} * μ (Ici (t + k + 1)) ≤ μ {t + k} * μ (Ici (t + 1)) := by
  rw [Measure.measure_Ici_eq_tsum, Measure.measure_Ici_eq_tsum, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun e ↦ ?_
  have h := hμ t k (e + 1)
  rwa [show t + k + (e + 1) = t + k + 1 + e by ring, show t + (e + 1) = t + 1 + e by ring] at h

/-- The exchange inequality behind the log-concavity of the lower tails of a measure with
log-concave masses: `μ{x < s} μ{s + c} ≤ μ{x < s + c} μ{s}`. -/
private theorem measure_Iio_mul_measure_singleton_le {μ : Measure ℕ}
    (hμ : ∀ a d e, μ {a} * μ {a + d + e} ≤ μ {a + d} * μ {a + e}) (s c : ℕ) :
    μ (Set.Iio s) * μ {s + c} ≤ μ (Set.Iio (s + c)) * μ {s} := by
  rw [← Finset.coe_range, ← Finset.coe_range, ← sum_measure_singleton, ← sum_measure_singleton,
    Finset.sum_mul, Finset.sum_mul, add_comm s c, Finset.sum_range_add]
  refine (Finset.sum_le_sum fun u hu ↦ ?_).trans le_add_self
  have hu : u < s := Finset.mem_range.1 hu
  have h := hμ u (s - u) c
  rwa [show u + (s - u) + c = c + s by omega, show u + (s - u) = s by omega, add_comm u c,
    mul_comm (μ {s})] at h

/-- **Log-concave masses make the part above a threshold new better than used.** If the masses
of a measure on `ℕ` are log-concave, `μ{a} μ{a + d + e} ≤ μ{a + d} μ{a + e}`, then
`μ{x ≥ n} μ{x ≥ n + (i + j)} ≤ μ{x ≥ n + i} μ{x ≥ n + j}`: the part of `μ` from `n` on, shifted
to start at `0`, is new better than used. -/
theorem measure_Ici_mul_measure_Ici_add_le {μ : Measure ℕ}
    (hμ : ∀ a d e, μ {a} * μ {a + d + e} ≤ μ {a + d} * μ {a + e}) (n i j : ℕ) :
    μ (Ici n) * μ (Ici (n + (i + j))) ≤ μ (Ici (n + i)) * μ (Ici (n + j)) := by
  have hstep (i k : ℕ) : μ (Ici (n + (i + k + 1))) * μ (Ici (n + i)) ≤
      μ (Ici (n + (i + 1))) * μ (Ici (n + (i + k))) := by
    rw [Measure.measure_Ici_eq_measure_singleton_add _ (n + i),
      Measure.measure_Ici_eq_measure_singleton_add _ (n + (i + k))]
    have h := measure_singleton_mul_measure_Ici_le hμ (n + i) k
    rw [show n + (i + k + 1) = n + i + k + 1 by ring, show n + (i + k) = n + i + k by ring,
      show n + (i + 1) = n + i + 1 by ring]
    calc μ (Ici (n + i + k + 1)) * (μ {n + i} + μ (Ici (n + i + 1)))
        = μ {n + i} * μ (Ici (n + i + k + 1)) +
            μ (Ici (n + i + 1)) * μ (Ici (n + i + k + 1)) := by ring
      _ ≤ μ {n + i + k} * μ (Ici (n + i + 1)) +
            μ (Ici (n + i + 1)) * μ (Ici (n + i + k + 1)) := by gcongr
      _ = μ (Ici (n + i + 1)) * (μ {n + i + k} + μ (Ici (n + i + k + 1))) := by ring
  simpa using ENNReal.apply_zero_mul_apply_add_le_mul (A := fun k ↦ μ (Ici (n + k)))
    (fun _ _ hab ↦ measure_mono (Set.Ici_subset_Ici.2 (by omega))) hstep i j

/-- **Log-concave masses make the part below a threshold new better than used.** If the masses
of a measure on `ℕ` are log-concave, `μ{a} μ{a + d + e} ≤ μ{a + d} μ{a + e}`, then
`μ{x < n} μ{x < n - (i + j)} ≤ μ{x < n - i} μ{x < n - j}`: the part of `μ` below `n`, reflected
by `x ↦ n - 1 - x`, is new better than used. -/
theorem measure_Iio_mul_measure_Iio_sub_le {μ : Measure ℕ}
    (hμ : ∀ a d e, μ {a} * μ {a + d + e} ≤ μ {a + d} * μ {a + e}) (n i j : ℕ) :
    μ (Set.Iio n) * μ (Set.Iio (n - (i + j))) ≤ μ (Set.Iio (n - i)) * μ (Set.Iio (n - j)) := by
  have hstep (i k : ℕ) : μ (Set.Iio (n - (i + k + 1))) * μ (Set.Iio (n - i)) ≤
      μ (Set.Iio (n - (i + 1))) * μ (Set.Iio (n - (i + k))) := by
    rcases le_or_gt (n - i) k with hk | hk
    · simp [show n - (i + k) = 0 by omega, show n - (i + k + 1) = 0 by omega]
    obtain ⟨s, hs⟩ : ∃ s, n - (i + k + 1) = s := ⟨_, rfl⟩
    rw [hs, show n - i = s + k + 1 by omega, show n - (i + 1) = s + k by omega,
      show n - (i + k) = s + 1 by omega, Measure.measure_Iio_add_one _ (s + k),
      Measure.measure_Iio_add_one _ s]
    have h := measure_Iio_mul_measure_singleton_le hμ s k
    calc μ (Set.Iio s) * (μ (Set.Iio (s + k)) + μ {s + k})
        = μ (Set.Iio s) * μ (Set.Iio (s + k)) + μ (Set.Iio s) * μ {s + k} := by ring
      _ ≤ μ (Set.Iio s) * μ (Set.Iio (s + k)) + μ (Set.Iio (s + k)) * μ {s} := by gcongr
      _ = μ (Set.Iio (s + k)) * (μ (Set.Iio s) + μ {s}) := by ring
  simpa using ENNReal.apply_zero_mul_apply_add_le_mul (A := fun k ↦ μ (Set.Iio (n - k)))
    (fun _ _ hab ↦ measure_mono (Set.Iio_subset_Iio (by omega))) hstep i j

/-- For a measure `μ` on `ℕ` with log-concave masses, the part of `μ` from `n` on, shifted by
`x ↦ x - n`, satisfies the new better than used inequality, the hypothesis of
`measure_univ_mul_lintegral_two_mul_add_one_sq_le`. -/
theorem map_sub_restrict_Ici_univ_mul_Ici_add_le {μ : Measure ℕ}
    (hμ : ∀ a d e, μ {a} * μ {a + d + e} ≤ μ {a + d} * μ {a + e}) (n i j : ℕ) :
    (μ.restrict (Ici n)).map (fun x ↦ x - n) univ *
        (μ.restrict (Ici n)).map (fun x ↦ x - n) (Ici (i + j)) ≤
      (μ.restrict (Ici n)).map (fun x ↦ x - n) (Ici i) *
        (μ.restrict (Ici n)).map (fun x ↦ x - n) (Ici j) := by
  rw [← Set.Ici_bot, bot_eq_zero]
  simpa only [Measure.map_sub_restrict_Ici_apply_Ici, add_zero] using
    measure_Ici_mul_measure_Ici_add_le hμ n i j

/-- For a measure `μ` on `ℕ` with log-concave masses, the part of `μ` below `n`, reflected by
`x ↦ n - 1 - x`, satisfies the new better than used inequality, the hypothesis of
`measure_univ_mul_lintegral_two_mul_add_one_sq_le`. -/
theorem map_sub_restrict_Iio_univ_mul_Ici_add_le {μ : Measure ℕ}
    (hμ : ∀ a d e, μ {a} * μ {a + d + e} ≤ μ {a + d} * μ {a + e}) (n i j : ℕ) :
    (μ.restrict (Set.Iio n)).map (fun x ↦ n - 1 - x) univ *
        (μ.restrict (Set.Iio n)).map (fun x ↦ n - 1 - x) (Ici (i + j)) ≤
      (μ.restrict (Set.Iio n)).map (fun x ↦ n - 1 - x) (Ici i) *
        (μ.restrict (Set.Iio n)).map (fun x ↦ n - 1 - x) (Ici j) := by
  rw [← Set.Ici_bot, bot_eq_zero]
  simpa only [Measure.map_sub_restrict_Iio_apply_Ici, Nat.sub_zero] using
    measure_Iio_mul_measure_Iio_sub_le hμ n i j

/-- The Cauchy product and the new better than used inequality: with `A k = μ{n ≥ k}`,
`A 0 ∑_k k A (k + 1) ≤ (∑_k A (k + 1))²`. -/
private theorem measure_univ_mul_tsum_le_sq {μ : Measure ℕ}
    (h : ∀ i j, μ univ * μ (Ici (i + j)) ≤ μ (Ici i) * μ (Ici j)) :
    μ univ * ∑' k : ℕ, (k : ℝ≥0∞) * μ (Ici (k + 1)) ≤ (∑' k : ℕ, μ (Ici (k + 1))) ^ 2 := by
  set A : ℕ → ℝ≥0∞ := fun k ↦ μ (Ici k)
  have hE' : ∑' k : ℕ, (k : ℝ≥0∞) * A (k + 1) = ∑' n : ℕ, ((n : ℝ≥0∞) + 1) * A (n + 2) := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp [add_assoc, one_add_one_eq_two]
  rw [hE', ← ENNReal.tsum_mul_left, sq, ← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← tsum_prod (f := fun a b ↦ A (a + 1) * A (b + 1)),
    ← CompleteLattice.summable.hasSum.sum_antidiagonal.tsum_eq]
  refine tsum_le_tsum fun n ↦ ?_
  calc μ univ * (((n : ℝ≥0∞) + 1) * A (n + 2))
      = ∑ kl ∈ antidiagonal n, μ univ * A (kl.1 + 1 + (kl.2 + 1)) := by
        rw [Finset.sum_congr rfl fun kl hkl ↦ by
          rw [show kl.1 + 1 + (kl.2 + 1) = n + 2 by rw [mem_antidiagonal] at hkl; omega]]
        rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ∑ kl ∈ antidiagonal n, A (kl.1 + 1) * A (kl.2 + 1) :=
        Finset.sum_le_sum fun kl _ ↦ h _ _

/-- **The moment bound for measures that are new better than used.** If
`μ(ℕ) μ{n ≥ i + j} ≤ μ{n ≥ i} μ{n ≥ j}` for all `i, j`, then
`μ(ℕ) ∫ (2n + 1)² dμ ≤ 2 (∫ (2n + 1) dμ)²`: the variable `X + 1/2` has variance at most the square
of its mean. -/
theorem measure_univ_mul_lintegral_two_mul_add_one_sq_le {μ : Measure ℕ}
    (h : ∀ i j, μ univ * μ (Ici (i + j)) ≤ μ (Ici i) * μ (Ici j)) :
    μ univ * ∫⁻ n, (2 * (n : ℝ≥0∞) + 1) ^ 2 ∂μ ≤ 2 * (∫⁻ n, (2 * (n : ℝ≥0∞) + 1) ∂μ) ^ 2 := by
  set A : ℕ → ℝ≥0∞ := fun k ↦ μ (Ici k)
  -- `T = ∑_{k ≥ 1} A k` is the first moment and `E = ∑_k k A (k + 1)` half the second factorial
  -- moment.
  set T := ∑' k : ℕ, A (k + 1)
  set E := ∑' k : ℕ, (k : ℝ≥0∞) * A (k + 1) with hEdef
  have hT : T = ∑' n : ℕ, (n : ℝ≥0∞) * μ {n} := by
    simpa using Measure.tsum_mul_measure_Ici_add_one μ fun _ ↦ 1
  have hE : 2 * E = ∑' n, ((n * (n - 1) : ℕ) : ℝ≥0∞) * μ {n} := by
    rw [hEdef, Measure.tsum_mul_measure_Ici_add_one μ fun k ↦ k, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← mul_assoc, ← sum_range_id_mul_two, Nat.cast_mul, Nat.cast_sum, mul_comm (2 : ℝ≥0∞)]
    norm_num
  have huniv : μ univ = ∑' n : ℕ, μ {n} := (Measure.tsum_apply_singleton μ).symm
  have hpair : μ univ * E ≤ T ^ 2 := measure_univ_mul_tsum_le_sq h
  -- The two moments in terms of `A 0 = μ(ℕ)`, `T` and `E`.
  have hfirst : ∫⁻ n, (2 * (n : ℝ≥0∞) + 1) ∂μ = μ univ + 2 * T := by
    rw [lintegral_countable', huniv, hT, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun n ↦ ?_
    ring
  have hsecond : ∫⁻ n, (2 * (n : ℝ≥0∞) + 1) ^ 2 ∂μ = μ univ + 8 * T + 4 * (2 * E) := by
    rw [lintegral_countable', huniv, hT, hE, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
      ← tsum_add, ← tsum_add]
    refine tsum_congr fun n ↦ ?_
    have hn : ((2 * n + 1) ^ 2 : ℕ) = 1 + 8 * n + 4 * (n * (n - 1)) := by
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel]
        ring
    have hn' : (2 * (n : ℝ≥0∞) + 1) ^ 2 = 1 + 8 * n + 4 * ((n * (n - 1) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hn
    rw [hn']
    ring
  rw [hfirst, hsecond]
  calc μ univ * (μ univ + 8 * T + 4 * (2 * E))
      = μ univ ^ 2 + 8 * (μ univ * T) + 8 * (μ univ * E) := by ring
    _ ≤ 2 * μ univ ^ 2 + 8 * (μ univ * T) + 8 * T ^ 2 := by
      gcongr
      · exact le_mul_of_one_le_left (by positivity) one_le_two
    _ = 2 * (μ univ + 2 * T) ^ 2 := by ring

end TauCeti.Reliability
