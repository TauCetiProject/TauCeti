/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Measures on `ℕ` that are new better than used

A measure `μ` on `ℕ` is *new better than used* when its tails satisfy
`μ(ℕ) μ{n ≥ i + j} ≤ μ{n ≥ i} μ{n ≥ j}` for all `i, j`. For a probability measure this says
`P(X ≥ i + j) ≤ P(X ≥ i) P(X ≥ j)`: a lifetime that has survived to `i` is stochastically at most
a new one. This holds when the tails are log-concave, the discrete form of an increasing failure
rate.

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

* `TauCeti.Reliability.measure_univ_mul_measure_Ici_add_le`: log-concave tails make a finite
  measure on `ℕ` new better than used.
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

/-- **Log-concave tails are new better than used.** If the tails `A k = μ{n ≥ k}` of a finite
measure on `ℕ` satisfy `A (i + k + 1) A i ≤ A (i + 1) A (i + k)`, so that the ratio
`A (i + 1) / A i` decreases, then `μ(ℕ) A (i + j) ≤ A i A j`. -/
theorem measure_univ_mul_measure_Ici_add_le {μ : Measure ℕ} [IsFiniteMeasure μ]
    (h : ∀ i k, μ (Ici (i + k + 1)) * μ (Ici i) ≤ μ (Ici (i + 1)) * μ (Ici (i + k)))
    (i j : ℕ) : μ univ * μ (Ici (i + j)) ≤ μ (Ici i) * μ (Ici j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rcases eq_or_ne (μ (Ici i)) 0 with h0 | h0
    · have : μ (Ici (i + 1 + j)) = 0 :=
        measure_mono_null (Ici_subset_Ici.2 (by omega)) h0
      simp [this]
    refine (ENNReal.mul_le_mul_iff_right h0 (measure_ne_top μ _)).1 ?_
    calc μ (Ici i) * (μ univ * μ (Ici (i + 1 + j)))
        = μ univ * (μ (Ici (i + j + 1)) * μ (Ici i)) := by
          rw [show i + 1 + j = i + j + 1 by omega]; ring
      _ ≤ μ univ * (μ (Ici (i + 1)) * μ (Ici (i + j))) := mul_le_mul' le_rfl (h i j)
      _ = μ (Ici (i + 1)) * (μ univ * μ (Ici (i + j))) := by ring
      _ ≤ μ (Ici (i + 1)) * (μ (Ici i) * μ (Ici j)) := by gcongr
      _ = μ (Ici i) * (μ (Ici (i + 1)) * μ (Ici j)) := by ring

/-- A sum over the tails of a measure on `ℕ` against weights `c k` is the sum over the points of
the masses against the partial sums `∑_{k < n} c k`. -/
private theorem tsum_mul_measure_Ici_add_one (μ : Measure ℕ) (c : ℕ → ℝ≥0∞) :
    ∑' k, c k * μ (Ici (k + 1)) = ∑' n, (∑ k ∈ range n, c k) * μ {n} := by
  have hA : ∀ k, μ (Ici (k + 1)) = ∑' n, (Ici (k + 1)).indicator (fun n ↦ μ {n}) n := fun k ↦
    (Measure.tsum_indicator_apply_singleton μ _ measurableSet_Ici).symm
  simp_rw [hA, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun n ↦ ?_
  rw [Finset.sum_mul, tsum_eq_sum (s := range n) fun k hk ↦ ?_]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [indicator_of_mem (Set.mem_Ici.2 (by simpa using hk))]
  · rw [indicator_of_notMem (by simpa using hk), mul_zero]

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
    ← (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq, tsum_sigma']
  simp only [tsum_fintype, HasAntidiagonal.sigmaAntidiagonalEquivProd, Equiv.coe_fn_mk]
  simp only [Finset.sum_coe_sort (antidiagonal _) fun kl ↦ A (kl.1 + 1) * A (kl.2 + 1)]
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
    simpa using tsum_mul_measure_Ici_add_one μ fun _ ↦ 1
  have hE : 2 * E = ∑' n, ((n * (n - 1) : ℕ) : ℝ≥0∞) * μ {n} := by
    rw [hEdef, tsum_mul_measure_Ici_add_one μ fun k ↦ k, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← mul_assoc, ← sum_range_id_mul_two, Nat.cast_mul, Nat.cast_sum, mul_comm (2 : ℝ≥0∞)]
    norm_num
  have huniv : μ univ = ∑' n : ℕ, μ {n} := by
    simpa using lintegral_countable' (μ := μ) fun _ ↦ 1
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
