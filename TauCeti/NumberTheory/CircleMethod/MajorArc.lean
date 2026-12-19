/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.NumberTheory.CircleMethod.PrimeExpSum
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Normed.Module.Basic

/-!
# Summation by parts on a major arc

Near a reduced fraction `a / q`, the exponential sum over primes
`S(α) = ∑_{n=1}^N Λ(n) e(nα)` (`TauCeti.primeExpSum`) is compared with `(μ(q) / φ(q)) T(β)`,
where `β = α - a / q` and `T(β) = ∑_{n=1}^N e(nβ)` is the geometric sum. The major-arc
approximation passes from an estimate at `β = 0` to every `β` by Abel summation in `β`.

* `TauCeti.norm_primeExpSum_add_sub_le_of_prefix`: if every prefix sum `S_m(a / q)` with `m ≤ N`
  is within `E` of `(μ(q) / φ(q)) m`, then for every real `β`,
  `‖S(a / q + β) - (μ(q) / φ(q)) T(β)‖ ≤ (1 + 2 π |β| N) E`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chapter 26.
* R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics 125,
  1997, Chapter 3.
-/

public section

noncomputable section

open Complex Finset
open scoped Real ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace TauCeti

/-- **Summation-by-parts transfer on a major arc.** If the prefix sums at `a / q` satisfy
`‖S_m(a / q) - (μ(q) / φ(q)) m‖ ≤ E` for every `m ≤ N`, then for every real `β`,
`‖S_N(a / q + β) - (μ(q) / φ(q)) ∑_{n=1}^N e(nβ)‖ ≤ (1 + 2 π |β| N) E`. -/
theorem norm_primeExpSum_add_sub_le_of_prefix {N q : ℕ} {a : ℤ} {β E : ℝ}
    (hE : ∀ m ≤ N, ‖primeExpSum m (a / q) - (μ q : ℂ) / q.totient * m‖ ≤ E) :
    ‖primeExpSum N (a / q + β) -
        (μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤
      (1 + 2 * π * |β| * N) * E := by
  -- Abel summation with weights `w i = e((i + 1) β)` against the increments `c i` of the
  -- prefix error `S_m(a / q) - (μ(q) / φ(q)) m`. Sums over `Icc 1 k` are reindexed to `range k`
  -- by `Finset.sum_Icc_one_eq_sum_range`, the additive form of `Finset.prod_Icc_one_eq_prod_range`.
  set c : ℕ → ℂ := fun i ↦
    (Λ (i + 1) : ℂ) * expTwoPiI ((i + 1 : ℕ) * (a / q)) - (μ q : ℂ) / q.totient with hc
  set w : ℕ → ℂ := fun i ↦ expTwoPiI ((i + 1 : ℕ) * β) with hw
  have hprefix (k : ℕ) (hk : k ≤ N) : ‖∑ i ∈ range k, c i‖ ≤ E := by
    have hsum : ∑ i ∈ range k, c i = primeExpSum k (a / q) - (μ q : ℂ) / q.totient * k := by
      simp only [hc, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm (k : ℂ),
        primeExpSum_def, sum_Icc_one_eq_sum_range]
    rw [hsum]
    exact hE k hk
  have hsplit : primeExpSum N (a / q + β) -
      (μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β) = ∑ i ∈ range N, w i • c i := by
    simp only [primeExpSum_def, sum_Icc_one_eq_sum_range, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [hc, hw, smul_eq_mul, mul_add, expTwoPiI_add]
    ring
  -- Consecutive weights differ by `w i (e(β) - 1)`, of norm at most `2π|β|`.
  have hstep (i : ℕ) : ‖w (i + 1) - w i‖ ≤ 2 * π * |β| := by
    have hcast : ((i + 1 + 1 : ℕ) : ℝ) * β = ((i + 1 : ℕ) : ℝ) * β + β := by push_cast; ring
    have hdiff : w (i + 1) - w i = w i * (expTwoPiI β - 1) := by
      simp only [hw, hcast, expTwoPiI_add]
      ring
    rw [hdiff, norm_mul, hw, norm_expTwoPiI, one_mul]
    exact norm_expTwoPiI_sub_one_le β
  have hvar : ∑ i ∈ range (N - 1), ‖w (i + 1) - w i‖ ≤ N * (2 * π * |β|) := by
    refine (sum_le_card_nsmul _ _ _ fun i _ ↦ hstep i).trans ?_
    rw [card_range, nsmul_eq_mul]
    gcongr
    exact_mod_cast Nat.sub_le N 1
  rw [hsplit]
  refine (norm_sum_range_smul_le_of_bounded_prefix hprefix).trans ?_
  rw [hw, norm_expTwoPiI]
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hprefix 0 (Nat.zero_le N))
  nlinarith [mul_le_mul_of_nonneg_left hvar hE0]

end TauCeti
