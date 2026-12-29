/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Plancherel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.Combinatorics.Young.Content.Sum
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Eigenvalue
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-!
# The Diaconis–Shahshahani upper bound for random transpositions

Let `P = randomTransposition n` be the law of a random transposition of `n` cards and `U` the
uniform law on the permutations. We prove that there is a constant `A`, independent of `n`, such
that at every time `k = (n/2)(log n + c)` with `c ≥ 0`

`‖P^{*k} - U‖₁ ≤ (n! ∑_σ (P^{*k}(σ) - 1/n!)²)^(1/2) ≤ A e^(-c)`.

By Plancherel's identity
(`TauCeti.Probability.factorial_mul_sum_sq_mconvolutionPower_randomTransposition_sub_inv_eq`) the
square of the middle term is `∑_{μ ≠ (n)} (χ^μ(1))² r_μ^(2k)`, a sum over the partitions `μ` of `n`,
where `r_μ = 1/n + 2 C(μ) / n²` and `C(μ)` is the sum of the contents of the cells of `μ`.

## Outline of the proof

Let `j` be the number of cells of `μ` below its first row. Grouping the partitions by `j`, the
bounds for `r_μ`, the bound for the dimensions and the use of conjugate partitions for negative
`r_μ` follow Diaconis and Shahshahani; the argument is written out in Chapter 3, Section D of
Diaconis's book. The estimate used below for the terms with `4 j > n` and the constants were worked
out for this file.

* The bounds for content sums in `TauCeti.Combinatorics.Young.Content.Sum` show that `r_μ` is at
  most `1 - j/n` and at most `1 - 2 j (n - j + 1) / n²`. Since `r_μ = 2/n - r_ν` for the conjugate
  partition `ν`, a negative `r_μ` is bounded in the same way through the first column of `μ`.
* The partitions with a given `j` satisfy `∑ (χ^μ(1))² ≤ (n choose j)² j! ≤ n^(2j) / j!`
  (`Nat.sum_sq_standardCount_rowLen_eq_le`).
* For `4 j ≤ n` the second bound for `r_μ` shows that these partitions contribute at most `e^(-2c)`
  times a summable function of `j` alone.
* For `4 j > n` the two bounds together give `r_μ ≤ exp (-(j/n + 1/8))`. Compared with `n^(-2j)`,
  half of the decay in `j` is lost, which is made up by `1/j!` and by a factor `n^(-n/8)`: the
  contributions add up to at most `e^(-2c)` times `e^n n^(-n/8)`, which is bounded in `n`.

The constant that this gives is far from optimal, and we do not record its value.

## Main statements

* `TauCeti.Probability.randomTranspositionEigenvalue_le_one_sub_div` and
  `TauCeti.Probability.randomTranspositionEigenvalue_le_one_sub_mul_div_sq`: the two bounds for
  `r_μ`.
* `TauCeti.Probability.exists_tvDist_mconvolutionPower_randomTransposition_le`: the
  **Diaconis–Shahshahani bound**.

## References

* P. Diaconis and M. Shahshahani, *Generating a random permutation with random transpositions*,
  Z. Wahrsch. Verw. Gebiete 57 (1981), 159–179.
* P. Diaconis, *Group representations in probability and statistics*, IMS Lecture Notes–Monograph
  Series 11, Institute of Mathematical Statistics, 1988: Chapter 3, Section D, Theorem 5.
* L. Saloff-Coste, *Random walks on finite groups*, in H. Kesten (ed.), *Probability on discrete
  structures*, Encyclopaedia Math. Sci. 110, Springer, 2004, pp. 263–346: Theorem 9.2, p. 327.
-/

public section

open Finset MeasureTheory Equiv YoungDiagram
open scoped Nat

namespace TauCeti.Probability

variable {n : ℕ}

/-! ### Bounds for the eigenvalues -/

/-- If `j` is the number of cells of `μ` below the first row, then the eigenvalue `r_μ` is at most
`1 - j / n`. -/
theorem randomTranspositionEigenvalue_le_one_sub_div (μ : n.Partition) {j : ℕ}
    (hj : (ofPartition μ).rowLen 0 + j = n) : randomTranspositionEigenvalue μ ≤ 1 - j / n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [randomTranspositionEigenvalue_def]
  have hj' : ((ofPartition μ).rowLen 0 : ℝ) + j = n := by exact_mod_cast hj
  have h : (n : ℝ) + 2 * ((∑ c ∈ (ofPartition μ).cells, cellContent c : ℤ) : ℝ) ≤ (n - j) * n := by
    have := (ofPartition μ).mul_card_add_two_mul_jackContentSum_le_mul_rowLen_zero_mul_card
      (zero_le_one (α := ℝ))
    rw [jackContentSum_one, card_ofPartition, one_mul, one_mul, Nat.cast_mul] at this
    rwa [← hj', add_sub_cancel_right, hj']
  have hn0 : (0 : ℝ) < n := by positivity
  rw [randomTranspositionEigenvalue_def, ← sub_nonneg]
  field_simp
  linarith

/-- If `j` is the number of cells of `μ` below the first row, then the eigenvalue `r_μ` is at most
`1 - 2 j (n - j + 1) / n²`. -/
theorem randomTranspositionEigenvalue_le_one_sub_mul_div_sq (μ : n.Partition) {j : ℕ}
    (hj : (ofPartition μ).rowLen 0 + j = n) :
    randomTranspositionEigenvalue μ ≤ 1 - 2 * j * (n - j + 1) / n ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [randomTranspositionEigenvalue_def]
  have hj' : ((ofPartition μ).rowLen 0 : ℝ) + j = n := by exact_mod_cast hj
  have h : (n : ℝ) + 2 * ((∑ c ∈ (ofPartition μ).cells, cellContent c : ℤ) : ℝ) ≤
      (n - j) ^ 2 + j ^ 2 - 2 * j := by
    have hdrop : ((ofPartition μ).dropRows 1).card = j := by
      have := (ofPartition μ).card_eq_sum_range_rowLen_add_card_dropRows 1
      rw [card_ofPartition, sum_range_one] at this
      omega
    have := (ofPartition μ).mul_card_add_two_mul_jackContentSum_le_mul_sq_add_sq_sub
      (zero_le_one (α := ℝ))
    rw [jackContentSum_one, card_ofPartition, hdrop, one_mul, one_mul, Nat.cast_add, Nat.cast_pow,
      Nat.cast_pow] at this
    rwa [← hj', add_sub_cancel_right, hj']
  have hn0 : (0 : ℝ) < n := by positivity
  rw [randomTranspositionEigenvalue_def, ← sub_nonneg]
  field_simp
  linarith

/-! ### The weights of the character sum

If `0 ≤ r ≤ min (1 - j/n) (1 - 2 j (n - j + 1) / n²)` with `1 ≤ j ≤ n`, and `N = n (log n + c)` is a
natural number, then `r ^ N ≤ exp (-2 c) n ^ (-e(j))` for an explicit exponent `e(j)`, and the sum
`∑ⱼ (n choose j)² j! n ^ (-e(j))` is bounded independently of `n`. -/

/-- The exponent `e(j)` of `1/n` that the `n log n` part of the time contributes to the decay of the
term of a partition with `j` cells below its first row. -/
private noncomputable def decayExponent (n j : ℕ) : ℝ :=
  if 4 * j ≤ n then 2 * j - 2 * j * (j - 1) / n else j + n / 8

/-- If `r` is at most `exp (-u)` and at most `exp (-v)`, use the first bound on the part `a` of the
exponent `N = a + b` and the second on the part `b`. -/
private theorem pow_le_exp_mul_exp {r u v a b : ℝ} {N : ℕ} (hr : 0 ≤ r) (hu : r ≤ Real.exp (-u))
    (hv : r ≤ Real.exp (-v)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hN : (N : ℝ) = a + b) :
    r ^ N ≤ Real.exp (-(b * v)) * Real.exp (-(a * u)) := by
  have h1 : r ^ a ≤ Real.exp (-(a * u)) := by
    refine (Real.rpow_le_rpow hr hu ha).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    ring
  have h2 : r ^ b ≤ Real.exp (-(b * v)) := by
    refine (Real.rpow_le_rpow hr hv hb).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [← Real.rpow_natCast, hN, Real.rpow_add_of_nonneg hr ha hb, mul_comm]
  gcongr

/-- On `[1/4, 1]` the smaller of `1 - x` and `1 - 2 x (1 - x)` is at most `exp (-(x + 1/8))`. -/
private theorem le_exp_neg_add_of_le {r x : ℝ} (hx : 1 / 4 ≤ x) (hx1 : x ≤ 1) (h1 : r ≤ 1 - x)
    (h2 : r ≤ 1 - 2 * x * (1 - x)) : r ≤ Real.exp (-(x + 1 / 8)) := by
  -- The tangent at `x = 3/8`, with `exp (-1/2) ≥ 3/5`.
  have hhalf : (3 / 5 : ℝ) ≤ Real.exp (-(1 / 2)) := by linarith [Real.exp_neg_half_gt_d8]
  have htan : (3 / 5 : ℝ) * (11 / 8 - x) ≤ Real.exp (-(x + 1 / 8)) := by
    have hadd : Real.exp (-(x + 1 / 8)) = Real.exp (-(1 / 2)) * Real.exp (3 / 8 - x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hadd]
    exact mul_le_mul hhalf (by linarith [Real.add_one_le_exp (3 / 8 - x)]) (by linarith)
      (Real.exp_pos _).le
  refine le_trans ?_ htan
  rcases le_total x (1 / 2) with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 h)]
  · linarith

/-- A number `r ≥ 0` below the two bounds for the eigenvalue of a partition with `j ≥ 1` cells below
its first row satisfies `r ^ N ≤ exp (-2 c) n ^ (-e(j))` for `N = n (log n + c)`. -/
private theorem pow_le_exp_mul_exp_decayExponent {j N : ℕ} {r c : ℝ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (hc : 0 ≤ c) (hN : (N : ℝ) = n * (Real.log n + c)) (hr : 0 ≤ r) (h1 : r ≤ 1 - j / n)
    (h2 : r ≤ 1 - 2 * j * (n - j + 1) / n ^ 2) :
    r ^ N ≤ Real.exp (-2 * c) * Real.exp (-(Real.log n * decayExponent n j)) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  set s : ℝ := 2 * j * (n - j + 1) / n ^ 2 with hs
  have hns : n * s = 2 * j - 2 * j * (j - 1) / n := by
    rw [hs]
    field_simp
    ring
  have hexp : r ≤ Real.exp (-s) := h2.trans (Real.one_sub_le_exp_neg s)
  -- `(j - 1) (n - j) ≥ 0`
  have hns2 : 2 ≤ n * s := by
    rw [hs, ← sub_nonneg]
    have : (n * (2 * j * (n - j + 1) / n ^ 2) - 2 : ℝ) = 2 * ((j - 1) * (n - j)) / n := by
      field_simp
      ring
    rw [this]
    have := mul_nonneg (sub_nonneg.2 hj') (sub_nonneg.2 hjn')
    positivity
  have hcs : Real.exp (-(n * c * s)) ≤ Real.exp (-2 * c) := by
    rw [Real.exp_le_exp]
    nlinarith
  obtain ⟨u, hu, hnu⟩ : ∃ u, r ≤ Real.exp (-u) ∧ n * u = decayExponent n j := by
    by_cases h4 : 4 * j ≤ n
    · exact ⟨s, hexp, by rw [decayExponent, ite_eq_left h4, hns]⟩
    · refine ⟨j / n + 1 / 8, le_exp_neg_add_of_le ?_ ((div_le_one hn0).2 hjn') h1 (h2.trans ?_), ?_⟩
      · rw [div_le_div_iff₀ (by norm_num) hn0]
        have : (n : ℝ) < 4 * j := by exact_mod_cast not_le.1 h4
        linarith
      · rw [← sub_nonneg]
        have : (1 - 2 * (j / n) * (1 - j / n) - (1 - 2 * j * (n - j + 1) / n ^ 2) : ℝ) =
            2 * j / n ^ 2 := by
          field_simp
          ring
        rw [this]
        positivity
      · rw [decayExponent, ite_eq_right h4]
        field_simp
  refine (pow_le_exp_mul_exp hr hu hexp (mul_nonneg hn0.le hL) (mul_nonneg hn0.le hc)
    (by rw [hN]; ring)).trans ?_
  rw [← hnu, show Real.log n * (n * u) = n * Real.log n * u by ring]
  gcongr

/-- The terms with `4 j ≤ n` are dominated by a summable sequence that does not depend on `n`. -/
private theorem exp_mul_log_div_factorial_le {j : ℕ} (hj : 4 * j ≤ n) :
    Real.exp (2 * j * (j - 1) / n * Real.log n) / j ! ≤
      ((16 * Real.exp 1) ^ j / j ! + (1 / 4) ^ j) / 2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hjn : (4 * j : ℝ) ≤ n := by exact_mod_cast hj
  have he : Real.exp 1 ≤ 4 * j := by linarith [Real.exp_one_lt_three]
  have hfac : (0 : ℝ) < j ! := by positivity
  -- `log n / n ≤ log (4 j) / (4 j)`
  have hlog : Real.log n / n ≤ Real.log (4 * j) / (4 * j) :=
    Real.log_div_self_antitoneOn he (he.trans hjn) hjn
  have hlog0 : 0 ≤ Real.log (4 * j) := Real.log_nonneg (by linarith)
  have hle : 2 * j * (j - 1) / n * Real.log n ≤ j / 2 * Real.log (4 * j) := by
    calc 2 * j * (j - 1) / n * Real.log n = 2 * j * (j - 1) * (Real.log n / n) := by ring
      _ ≤ 2 * j * (j - 1) * (Real.log (4 * j) / (4 * j)) :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg (by positivity) (by linarith))
      _ = (j - 1) / 2 * Real.log (4 * j) := by field_simp; ring
      _ ≤ j / 2 * Real.log (4 * j) := by gcongr; linarith
  -- The square of the bound is `(4 j) ^ j`, and `j ^ j ≤ exp j * j !`.
  have hsq : Real.exp (j / 2 * Real.log (4 * j)) ^ 2 = (4 * j) ^ j := by
    rw [← Real.exp_natCast_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
    congr 1
    push_cast
    ring
  have hjj : (j : ℝ) ^ j ≤ Real.exp 1 ^ j * j ! := by
    rw [← Real.exp_natCast_mul, mul_one, ← div_le_iff₀ hfac]
    exact Real.pow_div_factorial_le_exp (j : ℝ) j.cast_nonneg j
  refine (div_le_div_of_nonneg_right (Real.exp_le_exp.2 hle) hfac.le).trans ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (Real.exp (j / 2 * Real.log (4 * j)) / j !) ^ 2 = 4 ^ j * j ^ j / j ! ^ 2 := by
        rw [div_pow, hsq, mul_pow]
    _ ≤ 4 ^ j * (Real.exp 1 ^ j * j !) / j ! ^ 2 := by gcongr
    _ = (16 * Real.exp 1) ^ j / j ! * (1 / 4) ^ j := by
        rw [mul_pow, show (16 : ℝ) = 4 * 4 by norm_num, mul_pow, div_pow, one_pow]
        field_simp
    _ ≤ (((16 * Real.exp 1) ^ j / j ! + (1 / 4) ^ j) / 2) ^ 2 := by
        linarith [sq_nonneg ((16 * Real.exp 1) ^ j / (j ! : ℝ) - (1 / 4) ^ j)]

/-- One term of the sum over `j`: the first summand on the right bounds the terms with `4 j ≤ n`,
the second those with `4 j > n`. -/
private theorem choose_sq_mul_factorial_mul_exp_le [NeZero n] (j : ℕ) :
    (n.choose j : ℝ) ^ 2 * j ! * Real.exp (-(Real.log n * decayExponent n j)) ≤
      ((16 * Real.exp 1) ^ j / j ! + (1 / 4) ^ j) / 2 +
        n ^ j / j ! * Real.exp (-(n * Real.log n / 8)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hpow (m : ℕ) : (n : ℝ) ^ m = Real.exp (m * Real.log n) := by
    rw [Real.exp_natCast_mul, Real.exp_log hn0]
  have hchoose : (n.choose j : ℝ) ^ 2 * (j ! : ℝ) ≤ (n : ℝ) ^ (2 * j) / (j ! : ℝ) := by
    calc (n.choose j : ℝ) ^ 2 * (j ! : ℝ) ≤ ((n : ℝ) ^ j / (j ! : ℝ)) ^ 2 * (j ! : ℝ) := by
          gcongr
          exact Nat.choose_le_pow_div j n
      _ = (n : ℝ) ^ (2 * j) / (j ! : ℝ) := by
          rw [pow_mul']
          field_simp
  refine (mul_le_mul_of_nonneg_right hchoose (Real.exp_pos _).le).trans ?_
  by_cases h4 : 4 * j ≤ n
  · refine le_add_of_le_of_nonneg (le_trans (le_of_eq ?_) (exp_mul_log_div_factorial_le h4))
      (by positivity)
    rw [decayExponent, ite_eq_left h4, hpow, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
    rw [decayExponent, ite_eq_right h4, hpow, hpow, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- The constant bounding the sum over `j`. -/
private noncomputable def weightBound : ℝ :=
  (Real.exp (16 * Real.exp 1) + 4 / 3) / 2 + Real.exp (Real.exp 7 / 8)

private theorem weightBound_nonneg : 0 ≤ weightBound := by
  unfold weightBound
  positivity

/-- The sum over `j` is bounded independently of `n`. -/
private theorem sum_choose_sq_mul_factorial_mul_exp_le (n : ℕ) [NeZero n] :
    ∑ j ∈ range (n + 1),
        (n.choose j : ℝ) ^ 2 * j ! * Real.exp (-(Real.log n * decayExponent n j)) ≤
      weightBound := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  refine (sum_le_sum fun j _ ↦ choose_sq_mul_factorial_mul_exp_le j).trans ?_
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, ← sum_mul, weightBound]
  have hexp := Real.sum_le_exp_of_nonneg (x := 16 * Real.exp 1) (by positivity) (n + 1)
  have hgeom : ∑ j ∈ range (n + 1), (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) < (1 / 4) ^ (n + 1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  have hlarge : (∑ j ∈ range (n + 1), (n : ℝ) ^ j / j !) * Real.exp (-(n * Real.log n / 8)) ≤
      Real.exp (Real.exp 7 / 8) := by
    refine (mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg hn0.le _)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    -- `n (8 - log n) ≤ exp 7`, from `log (exp 7 / n) ≤ exp 7 / n - 1`
    have hlog := Real.log_le_sub_one_of_pos (show 0 < Real.exp 7 / n by positivity)
    rw [Real.log_div (Real.exp_pos 7).ne' hn0.ne', Real.log_exp] at hlog
    have := mul_le_mul_of_nonneg_left hlog hn0.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hn0.ne'] at this
    linarith
  gcongr

/-! ### The Diaconis–Shahshahani bound -/

/-- The sum of the weights `n ^ (-e(n - ℓ(μ)))` against `(f^μ)²`, for a statistic `ℓ` of partitions
that obeys the dimension bound known for the length of the first row and that of the first
column. -/
private theorem sum_sq_standardCount_mul_le [NeZero n] (ℓ : n.Partition → ℕ) (hℓ : ∀ μ, ℓ μ ≤ n)
    (h : ∀ r, ∑ μ : n.Partition with ℓ μ = r, standardCount (ofPartition μ) ^ 2 ≤
      n.choose (n - r) ^ 2 * (n - r)!) :
    ∑ μ : n.Partition, (standardCount (ofPartition μ) : ℝ) ^ 2 *
        Real.exp (-(Real.log n * decayExponent n (n - ℓ μ))) ≤ weightBound := by
  refine le_trans ?_ (sum_choose_sq_mul_factorial_mul_exp_le n)
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (n + 1)) (g := fun μ ↦ n - ℓ μ)
    fun μ _ ↦ mem_range.2 (by omega)]
  refine sum_le_sum fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hfilter : univ.filter (fun μ ↦ n - ℓ μ = j) = univ.filter fun μ ↦ ℓ μ = n - j :=
    filter_congr fun μ _ ↦ by have := hℓ μ; omega
  have hsum := h (n - j)
  rw [Nat.sub_sub_self hjn, ← hfilter] at hsum
  calc _ = (∑ μ with n - ℓ μ = j, (standardCount (ofPartition μ) : ℝ) ^ 2) *
        Real.exp (-(Real.log n * decayExponent n j)) := by
        rw [sum_mul]
        exact sum_congr rfl fun μ hμ ↦ by rw [(mem_filter.1 hμ).2]
    _ ≤ _ := by
        gcongr
        exact_mod_cast hsum

/-- The decay of the term of a partition `μ ≠ (n)` with `r_μ ≥ 0`. -/
private theorem randomTranspositionEigenvalue_pow_le_of_nonneg {μ : n.Partition}
    (hμ : μ ≠ Nat.Partition.indiscrete n) {c : ℝ} (hc : 0 ≤ c) {N : ℕ}
    (hN : (N : ℝ) = n * (Real.log n + c)) (hr : 0 ≤ randomTranspositionEigenvalue μ) :
    randomTranspositionEigenvalue μ ^ N ≤ Real.exp (-2 * c) *
      Real.exp (-(Real.log n * decayExponent n (n - (ofPartition μ).rowLen 0))) := by
  have hle : (ofPartition μ).rowLen 0 ≤ n := by
    simpa only [card_ofPartition] using (ofPartition μ).rowLen_le_card 0
  -- A diagram whose first row has all `n` cells has a single row.
  have hj : (ofPartition μ).rowLen 0 ≠ n := by
    intro h
    have hcard := (ofPartition μ).rowLen_zero_add_colLen_zero_le
    rw [card_ofPartition, h, colLen_zero_ofPartition] at hcard
    exact hμ (μ.card_parts_le_one_iff.1 (by omega))
  exact pow_le_exp_mul_exp_decayExponent (by omega) (Nat.sub_le _ _) hc hN hr
    (randomTranspositionEigenvalue_le_one_sub_div μ (by omega))
    (randomTranspositionEigenvalue_le_one_sub_mul_div_sq μ (by omega))

/-- The decay of the term of a partition `μ` with `r_μ ≤ 0`, through `-r_μ = r_ν - 2/n` for the
conjugate partition `ν`. -/
private theorem neg_randomTranspositionEigenvalue_pow_le [NeZero n] {μ : n.Partition} {c : ℝ}
    (hc : 0 ≤ c) {N : ℕ} (hN : (N : ℝ) = n * (Real.log n + c))
    (hr : randomTranspositionEigenvalue μ ≤ 0) :
    (-randomTranspositionEigenvalue μ) ^ N ≤ Real.exp (-2 * c) *
      Real.exp (-(Real.log n * decayExponent n (n - (ofPartition μ.conjugate).rowLen 0))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have h2n : (0 : ℝ) < 2 / n := by positivity
  have hneg : -randomTranspositionEigenvalue μ =
      randomTranspositionEigenvalue μ.conjugate - 2 / n := by
    rw [Nat.Partition.randomTranspositionEigenvalue_conjugate]
    ring
  have hr' : 0 ≤ -randomTranspositionEigenvalue μ := neg_nonneg.2 hr
  have hle : (ofPartition μ.conjugate).rowLen 0 ≤ n := by
    simpa only [card_ofPartition] using (ofPartition μ.conjugate).rowLen_le_card 0
  have h1 := randomTranspositionEigenvalue_le_one_sub_div μ.conjugate (Nat.add_sub_cancel' hle)
  have h2 := randomTranspositionEigenvalue_le_one_sub_mul_div_sq μ.conjugate
    (Nat.add_sub_cancel' hle)
  rcases Nat.eq_zero_or_pos (n - (ofPartition μ.conjugate).rowLen 0) with hj | hj
  · -- Here `μ = (1ⁿ)`, and `|r_μ| = 1 - 2/n` suffices.
    rw [hj, Nat.cast_zero, zero_div, sub_zero] at h1
    have hexp : -randomTranspositionEigenvalue μ ≤ Real.exp (-(2 / n)) := by
      linarith [Real.one_sub_le_exp_neg (2 / n)]
    have hL : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    refine (pow_le_exp_mul_exp hr' hexp hexp (mul_nonneg hn0.le hL) (mul_nonneg hn0.le hc)
      (by rw [hN]; ring)).trans ?_
    rw [hj, decayExponent, ite_eq_left (by omega)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_zero, neg_zero, Real.exp_zero]
    gcongr
    · field_simp
      linarith
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  · exact pow_le_exp_mul_exp_decayExponent hj (Nat.sub_le _ _) hc hN hr' (by linarith)
      (by linarith)

/-- The decay of the term of the partition `μ ≠ (n)`: positive eigenvalues are compared through the
first row, negative ones through the first column. -/
private theorem randomTranspositionEigenvalue_pow_le [NeZero n] {μ : n.Partition}
    (hμ : μ ≠ Nat.Partition.indiscrete n) {c : ℝ} (hc : 0 ≤ c) {t : ℕ}
    (ht : (t : ℝ) = n / 2 * (Real.log n + c)) :
    randomTranspositionEigenvalue μ ^ (2 * t) ≤ Real.exp (-2 * c) *
      (Real.exp (-(Real.log n * decayExponent n (n - (ofPartition μ).rowLen 0))) +
        Real.exp (-(Real.log n * decayExponent n (n - (ofPartition μ).colLen 0)))) := by
  have hN : ((2 * t : ℕ) : ℝ) = n * (Real.log n + c) := by
    push_cast
    rw [ht]
    ring
  rw [mul_add]
  rcases le_total 0 (randomTranspositionEigenvalue μ) with hr | hr
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact randomTranspositionEigenvalue_pow_le_of_nonneg hμ hc hN hr
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← (even_two_mul t).neg_pow, ← rowLen_transpose, ← ofPartition_conjugate]
    exact neg_randomTranspositionEigenvalue_pow_le hc hN hr

/-- The character sum of the upper bound lemma at the time `t = (n/2)(log n + c)` is at most a
constant times `exp (-2 c)`. -/
private theorem sum_sq_spechtChar_mul_randomTranspositionEigenvalue_pow_le [NeZero n] {c : ℝ}
    (hc : 0 ≤ c) {t : ℕ} (ht : (t : ℝ) = n / 2 * (Real.log n + c)) :
    ∑ μ with μ ≠ Nat.Partition.indiscrete n,
        (spechtChar μ 1 : ℝ) ^ 2 * randomTranspositionEigenvalue μ ^ (2 * t) ≤
      2 * weightBound * Real.exp (-2 * c) := by
  have hdim (μ : n.Partition) : (spechtChar μ 1 : ℝ) = standardCount (ofPartition μ) := by
    rw [spechtChar_one, finrank_spechtModule, Int.cast_natCast]
  have hrow := sum_sq_standardCount_mul_le (fun μ : n.Partition ↦ (ofPartition μ).rowLen 0)
    (fun μ ↦ by simpa only [card_ofPartition] using (ofPartition μ).rowLen_le_card 0)
    (Nat.sum_sq_standardCount_rowLen_eq_le n)
  have hcol := sum_sq_standardCount_mul_le (fun μ : n.Partition ↦ (ofPartition μ).colLen 0)
    (fun μ ↦ by simpa only [card_ofPartition] using (ofPartition μ).colLen_le_card 0)
    (Nat.sum_sq_standardCount_colLen_eq_le n)
  set R : n.Partition → ℝ := fun μ ↦
    Real.exp (-(Real.log n * decayExponent n (n - (ofPartition μ).rowLen 0)))
  set S : n.Partition → ℝ := fun μ ↦
    Real.exp (-(Real.log n * decayExponent n (n - (ofPartition μ).colLen 0)))
  calc _ ≤ ∑ μ with μ ≠ Nat.Partition.indiscrete n,
        (standardCount (ofPartition μ) : ℝ) ^ 2 * (Real.exp (-2 * c) * (R μ + S μ)) := by
        refine sum_le_sum fun μ hμ ↦ ?_
        rw [hdim]
        gcongr
        exact randomTranspositionEigenvalue_pow_le (mem_filter.1 hμ).2 hc ht
    _ ≤ ∑ μ : n.Partition,
        (standardCount (ofPartition μ) : ℝ) ^ 2 * (Real.exp (-2 * c) * (R μ + S μ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun μ _ _ ↦ by positivity
    _ = (∑ μ : n.Partition, (standardCount (ofPartition μ) : ℝ) ^ 2 * R μ +
          ∑ μ : n.Partition, (standardCount (ofPartition μ) : ℝ) ^ 2 * S μ) *
        Real.exp (-2 * c) := by
        rw [← sum_add_distrib, sum_mul]
        exact sum_congr rfl fun μ _ ↦ by ring
    _ ≤ 2 * weightBound * Real.exp (-2 * c) := by
        gcongr
        linarith

/-- **The Diaconis–Shahshahani bound for random transpositions.** There is a constant `A` such that
for every `n`, every `c ≥ 0` and every time `k` with `k = (n/2)(log n + c)`, the law `P^{*k}` of the
random transposition walk on the permutations of `n` cards after `k` steps satisfies

`tvDist P^{*k} U ≤ A e^(-c)` and `n! ∑_σ (P^{*k}(σ) - 1/n!)² ≤ (A e^(-c))²`,

where `U` is the uniform law. Here `tvDist` is the total mass of the difference, which is twice the
total variation distance normalized to lie in `[0, 1]`.

Every time `k ≥ (n/2) log n` is of this form for `n ≥ 1`, with `c = 2 k / n - log n`. The hypothesis
`c ≥ 0` cannot be dropped: at `k = 0`, that is `c = -log n`, the left side of the second bound is
`n! - 1`, while the right side is `A² n²`. -/
theorem exists_tvDist_mconvolutionPower_randomTransposition_le :
    ∃ A : ℝ, ∀ (n : ℕ) [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
      (c : ℝ) (k : ℕ), 0 ≤ c → (k : ℝ) = n / 2 * (Real.log n + c) →
        tvDist ((randomTransposition n).mconvolutionPower k) (Measure.uniformOfFinset univ) ≤
            A * Real.exp (-c) ∧
        (n ! : ℝ) * ∑ σ, (((randomTransposition n).mconvolutionPower k).real {σ} -
            (n ! : ℝ)⁻¹) ^ 2 ≤ (A * Real.exp (-c)) ^ 2 := by
  refine ⟨√(2 * weightBound), fun n _ _ c k hc hk ↦ ?_⟩
  have hA : (√(2 * weightBound) * Real.exp (-c)) ^ 2 = 2 * weightBound * Real.exp (-2 * c) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two weightBound_nonneg), ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- The group is trivial and `k = 0`.
    obtain rfl : k = 0 := by simpa using hk
    have hU : Measure.uniformOfFinset (univ : Finset (Perm (Fin 0))) = Measure.dirac 1 :=
      Measure.eq_dirac_of_subsingleton _ 1
    rw [Measure.mconvolutionPower_zero, hU, tvDist_self]
    refine ⟨by positivity, le_trans (le_of_eq ?_) (sq_nonneg _)⟩
    simp [Subsingleton.elim default (1 : Perm (Fin 0))]
  have : NeZero n := ⟨hn.ne'⟩
  have hsum := sum_sq_spechtChar_mul_randomTranspositionEigenvalue_pow_le hc hk
  rw [← hA] at hsum
  constructor
  · refine le_of_sq_le_sq (le_trans (le_of_eq ?_)
      ((four_mul_sq_tvDist_mconvolutionPower_randomTransposition_div_two_le k).trans hsum))
      (by positivity)
    ring
  · rwa [factorial_mul_sum_sq_mconvolutionPower_randomTransposition_sub_inv_eq]

end TauCeti.Probability
