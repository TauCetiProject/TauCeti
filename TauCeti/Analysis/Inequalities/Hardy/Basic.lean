/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Inequalities.Hardy.WeightedSeries

/-!
# Hardy's inequality for finite sections and series

For `p > 1`, real numbers `aₙ ≥ 0` and every `N`, the averages `αₙ = (a₀ + ⋯ + aₙ) / (n + 1)`
satisfy

`∑_{n < N} αₙ ^ p ≤ (p / (p - 1)) ^ p ∑_{n < N} aₙ ^ p`.

Only the terms `aₙ` with `n < N` enter, so nonnegativity is needed only for them.
For a nonzero nonnegative sequence with finite `∑ₙ aₙ ^ p`, the series `∑ₙ αₙ ^ p` is finite
and strictly less than `(p / (p - 1)) ^ p ∑ₙ aₙ ^ p`. The real form is
`TauCeti.tsum_hardy_lt_real` and the extended nonnegative real form is `TauCeti.tsum_hardy_lt`.
That the constant `(p / (p - 1)) ^ p` is best possible is proved in
`TauCeti.Analysis.Inequalities.Hardy.BestConstant`.

## Main results

* `TauCeti.sum_range_hardy_rpow_le_mul_sum`: Elliott's telescoped inequality
  `(p - 1) ∑_{n < N} αₙ ^ p ≤ p ∑_{n < N} aₙ αₙ ^ (p - 1)` for `p ≥ 0` when `aₙ ≥ 0` for `n < N`.
* `TauCeti.sum_range_hardy_le`: Hardy's inequality for finite sections, for `a` nonnegative.
* `TauCeti.sum_range_hardy_le_of_forall_mem_range`: the same inequality when `aₙ ≥ 0` only for
  `n < N`.
* `TauCeti.tsum_hardy_lt_real`: summability and the strict Hardy bound for real series.
* `TauCeti.tsum_hardy_lt`: strict Hardy inequality for nonzero sequences in `ℝ≥0∞` whose
  `p`-th powers have finite sum.
* `TauCeti.rpow_tsum_hardy_lt`: strict Hardy inequality in norm form for conjugate exponents.
* `TauCeti.tsum_hardy_le`: Hardy's inequality for every sequence in `ℝ≥0∞`.

## Proof route

The finite sections are the case `wₙ = 1` of Elliott's proof with weights,
`TauCeti.sum_range_hardy_weighted_rpow_le_mul_sum` and `TauCeti.sum_range_hardy_weighted_le`.
For the strict inequality for series, normalize `α` by `p / (p - 1)`. The normalized average is
strictly below `a` at its first nonzero term, making Young's inequality
(`Real.young_inequality_of_nonneg`) strict there.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  equation (9.8.4), p. 241, in Elliott's proof of Theorem 326, pp. 240–241.
-/

public section

open Finset
open scoped ENNReal

namespace TauCeti

/-- **Elliott's telescoped inequality.** For `p ≥ 0`, every `N` and real numbers `aₙ` with `aₙ ≥ 0`
for `n < N`, the averages `αₙ = (a₀ + ⋯ + aₙ) / (n + 1)` satisfy
`(p - 1) ∑_{n < N} αₙ ^ p ≤ p ∑_{n < N} aₙ αₙ ^ (p - 1)`. -/
theorem sum_range_hardy_rpow_le_mul_sum {p : ℝ} (hp : 0 ≤ p) {a : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n ∈ range N, 0 ≤ a n) :
    (p - 1) * ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p ≤
      p * ∑ n ∈ range N, a n * ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ (p - 1) := by
  -- The weighted inequality with all weights `1`.
  simpa only [one_mul, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    using sum_range_hardy_weighted_rpow_le_mul_sum hp (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) ha

/-- **Hardy's inequality for finite sections, local form.** For `p > 1`, every `N` and real
numbers `aₙ` with `aₙ ≥ 0` for `n < N`,
`∑_{n < N} ((a₀ + ⋯ + aₙ) / (n + 1)) ^ p ≤ (p / (p - 1)) ^ p ∑_{n < N} aₙ ^ p`. -/
theorem sum_range_hardy_le_of_forall_mem_range {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n ∈ range N, 0 ≤ a n) :
    ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p ≤
      (p / (p - 1)) ^ p * ∑ n ∈ range N, a n ^ p := by
  -- The weighted inequality with all weights `1`.
  simpa only [one_mul, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    using sum_range_hardy_weighted_le hp (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) ha

/-- **Hardy's inequality for finite sections.** For `p > 1`, real numbers `aₙ ≥ 0` and every `N`,
`∑_{n < N} ((a₀ + ⋯ + aₙ) / (n + 1)) ^ p ≤ (p / (p - 1)) ^ p ∑_{n < N} aₙ ^ p`. -/
theorem sum_range_hardy_le {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p ≤
      (p / (p - 1)) ^ p * ∑ n ∈ range N, a n ^ p :=
  sum_range_hardy_le_of_forall_mem_range hp fun n _ ↦ ha n

/-- For `p > 1`, the Hardy averages of a nonzero nonnegative real sequence with summable
`p`-th powers also have summable `p`-th powers and satisfy the strict Hardy bound. -/
theorem tsum_hardy_lt_real {p : ℝ} (hp : 1 < p)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hne : a ≠ 0) (hs : Summable (fun n ↦ a n ^ p)) :
    Summable (fun n ↦ ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p) ∧
    (∑' n, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p) <
      (p / (p - 1)) ^ p * ∑' n, a n ^ p := by
  obtain ⟨m, hm⟩ : ∃ m, a m ≠ 0 := Function.ne_iff.mp hne
  simpa only [one_mul, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_succ] using
    tsum_hardy_weighted_lt_real hp (w := fun _ ↦ 1) (fun _ ↦ zero_le_one) ha
      ⟨m, one_pos, (ha m).lt_of_ne hm.symm⟩ (by simpa only [one_mul] using hs)

/-- **Strict Hardy inequality for series.** For `p > 1`, a nonzero sequence in `ℝ≥0∞` with
finite sum of `p`-th powers satisfies the strict Hardy bound. See Hardy–Littlewood–Pólya,
*Inequalities*, Theorem 326. -/
theorem tsum_hardy_lt {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ≥0∞} (hne : a ≠ 0)
    (hs : (∑' n, a n ^ p) ≠ ⊤) :
    (∑' n : ℕ, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ≥0∞) + 1)) ^ p) <
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' n, a n ^ p := by
  have hz : (∑' n, a n ^ p) ≠ 0 := by
    intro h
    exact hne (funext fun n ↦ (ENNReal.rpow_eq_zero_iff_of_pos (zero_lt_one.trans hp)).mp
      (tsum_eq_zero_iff.mp h n))
  simpa only [one_mul, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_succ] using
    tsum_hardy_weighted_lt hp (w := fun _ ↦ 1) (a := a)
      (by simpa only [one_mul] using hz) (by simpa only [one_mul] using hs)

/-- Strict Hardy inequality in norm form for the conjugate exponent `q` of `p`: for `u ≠ 0` with
`∑ₙ uₙ ^ q < ∞`, the Hardy averages satisfy `‖H u‖_q < p ‖u‖_q`. -/
theorem rpow_tsum_hardy_lt {p q : ℝ} (hpq : p.HolderConjugate q) {u : ℕ → ℝ≥0∞}
    (hu0 : u ≠ 0) (hu : ∑' n, u n ^ q ≠ ⊤) :
    (∑' n : ℕ, ((∑ k ∈ range (n + 1), u k) / ((n : ℝ≥0∞) + 1)) ^ q) ^ (1 / q) <
      ENNReal.ofReal p * (∑' n, u n ^ q) ^ (1 / q) := by
  have hq0 : 0 < 1 / q := hpq.symm.one_div_pos
  have h := tsum_hardy_lt hpq.symm.lt hu0 hu
  rw [← hpq.symm.conjugate_eq] at h
  calc _ < (ENNReal.ofReal (p ^ q) * ∑' n, u n ^ q) ^ (1 / q) := ENNReal.rpow_lt_rpow h hq0
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg
          (Real.rpow_nonneg hpq.nonneg q) hq0.le, one_div,
          Real.rpow_rpow_inv hpq.nonneg hpq.symm.ne_zero]

/-- **Hardy's inequality for series.** For `p > 1` and every sequence in `ℝ≥0∞`,
`∑ₙ ((a₀ + ⋯ + aₙ) / (n + 1)) ^ p ≤ (p / (p - 1)) ^ p ∑ₙ aₙ ^ p`. -/
theorem tsum_hardy_le {p : ℝ} (hp : 1 < p) (a : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ≥0∞) + 1)) ^ p) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' n, a n ^ p := by
  simpa only [one_mul, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_succ] using
    tsum_hardy_weighted_le hp (fun _ ↦ 1) a

end TauCeti
