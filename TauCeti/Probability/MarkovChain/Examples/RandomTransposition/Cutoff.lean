/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Basic
public import TauCeti.Probability.MarkovChain.Mixing
public import TauCeti.Probability.MarkovChain.RandomWalk
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import TauCeti.Combinatorics.Young.Partitions.Dominance
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Eigenvalue
import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.LowerBound
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-!
# Cutoff for random transpositions

Let `P = randomTransposition n` be the law of a random transposition of `n` cards and `U` the
uniform law on the permutations of `Fin n`. We prove the theorem of Diaconis and Shahshahani that
`(1/2) n log n + (c/2) n` steps of the shuffle bring its law within `A exp (-c)` of `U`, with a
constant `A` that depends on neither `n` nor `c`. Together with the lower bound
`TauCeti.Probability.ceil_le_mixingTime_randomTransposition` through the fixed points, this gives
the cutoff of the shuffle at `(1/2) n log n`, with a window of order `n`.

By Plancherel's identity
(`TauCeti.Probability.factorial_mul_sum_sq_mconvolutionPower_randomTransposition_sub_inv_eq`), the
squared distance after `k` steps is the sum of `d_μ² r_μ ^ (2 k)` over the partitions `μ ≠ (n)` of
`n`, where `d_μ` is the degree of the Specht character of shape `μ` and `r_μ` the eigenvalue of the
shuffle. For `2 k ≥ n log n + c n`:

* since `|r_μ| ≤ 1 - 2/n`, the part `c n` of the exponent contributes a factor `exp (-2 c)`, and it
  remains to bound the sum of `d_μ² |r_μ| ^ (n log n)` independently of `n`;
* conjugating the partition reduces the negative eigenvalues to the positive ones;
* the partitions whose first row has length `n - j` have `∑ d_μ² ≤ (n.choose j)² j!`. For `4 j ≤ n`
  their eigenvalues are at most `1 - 2 j (n - j + 1) / n²`, and their share of the sum is bounded by
  the `j`-th term of a convergent series. For `4 j ≥ n` the eigenvalues are at most `1 - j / n`, and
  the share is at most `4 ^ n * exp (-(n log n) / 64)`.

## Main results

* `TauCeti.Probability.exists_tvDist_mconvolutionPower_randomTransposition_le_of_le`: the
  **Diaconis–Shahshahani bound** for `n ≥ 1` and every time `k ≥ (n/2) (log n + c)`.
* `TauCeti.Probability.exists_tvDist_mconvolutionPower_randomTransposition_le`: the bound at the
  time `k = (n/2) (log n + c)`, for every `n`.
* `TauCeti.Probability.mixingTime_randomTransposition_window`: **cutoff**: for `0 < ε < 1` the
  mixing time `t_mix(ε)` is `(1/2) n log n` up to a bounded multiple of `n`.

## References

* P. Diaconis and M. Shahshahani, *Generating a random permutation with random transpositions*,
  Z. Wahrsch. Verw. Gebiete 57 (1981), 159–179.
* P. Diaconis, *Group representations in probability and statistics*, IMS Lecture Notes 11 (1988),
  Chapter 3.
* L. Saloff-Coste, *Random walks on finite groups*, in H. Kesten (ed.), *Probability on discrete
  structures*, Encyclopaedia Math. Sci. 110, Springer, 2004, Theorem 9.2, p. 327.
-/

public section

open Equiv Finset MeasureTheory ProbabilityTheory YoungDiagram
open scoped Nat

namespace TauCeti.Probability

/-! ### The share of the shapes with a given first row -/

/-- For `4 j ≤ n`, the bound `1 - 2 j (n - j + 1) / n²` for the eigenvalues, raised to the power
`n log n`, is at most `n ^ (-2 j) * (4 j) ^ (j / 2)`. -/
private theorem rpow_mul_log_le_of_four_mul_le {n j : ℕ} (hj : 1 ≤ j) (hjn : 4 * j ≤ n) {x : ℝ}
    (hx₀ : 0 ≤ x) (hx : x ≤ 1 - 2 * j * (n - j + 1) / (n : ℝ) ^ 2) :
    x ^ (n * Real.log n) ≤ ((n : ℝ) ^ (2 * j))⁻¹ * √((4 * j) ^ j) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjn' : (4 : ℝ) * j ≤ n := by exact_mod_cast hjn
  have hlog : Real.log n / n ≤ Real.log (4 * j) / (4 * j) := by
    have he : Real.exp 1 ≤ 4 * j := by linarith [Real.exp_one_lt_d9]
    exact Real.log_div_self_antitoneOn he (he.trans hjn') hjn'
  have hsqrt : √((4 * j : ℝ) ^ j) = Real.exp (j / 2 * Real.log (4 * j)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity),
      Real.rpow_def_of_pos (by positivity)]
    ring_nf
  have hninv : ((n : ℝ) ^ (2 * j))⁻¹ = Real.exp (-(2 * j * Real.log n)) := by
    rw [Real.exp_neg, show 2 * j * Real.log n = (2 * j : ℕ) * Real.log n by push_cast; ring,
      Real.exp_natCast_mul, Real.exp_log hn]
  calc x ^ (n * Real.log n)
      ≤ Real.exp (-(2 * j * (n - j + 1) / (n : ℝ) ^ 2)) ^ (n * Real.log n) := by
        refine Real.rpow_le_rpow hx₀ (hx.trans ?_) (by positivity)
        linarith [Real.add_one_le_exp (-(2 * j * (n - j + 1) / (n : ℝ) ^ 2))]
    _ = Real.exp (-(2 * j * Real.log n) + 2 * j * (j - 1) * (Real.log n / n)) := by
        rw [← Real.exp_mul]
        congr 1
        field_simp
        ring
    _ ≤ Real.exp (-(2 * j * Real.log n) + j / 2 * Real.log (4 * j)) := by
        refine Real.exp_le_exp.2 (add_le_add_right ?_ _)
        calc 2 * j * (j - 1) * (Real.log n / n) ≤ 2 * j * j * (Real.log n / n) := by
              gcongr; linarith
          _ ≤ 2 * j * j * (Real.log (4 * j) / (4 * j)) := by gcongr
          _ = j / 2 * Real.log (4 * j) := by field_simp; norm_num
    _ = _ := by rw [Real.exp_add, hninv, hsqrt]

/-- The bound for the shapes with a long first row, of length `n - j` with `4 j ≤ n`: the `j`-th
term of a convergent series that does not depend on `n`. -/
private theorem choose_sq_mul_factorial_mul_rpow_le_of_four_mul_le {n j : ℕ} (hj : 1 ≤ j)
    (hjn : 4 * j ≤ n) {x : ℝ} (hx₀ : 0 ≤ x)
    (hx : x ≤ 1 - 2 * j * (n - j + 1) / (n : ℝ) ^ 2) :
    (n.choose j : ℝ) ^ 2 * j ! * x ^ (n * Real.log n) ≤
      ((16 * Real.exp 1) ^ j / j ! + (1 / 4) ^ j) / 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpow := rpow_mul_log_le_of_four_mul_le hj hjn hx₀ hx
  -- The binomial factor cancels the power of `n`.
  have hchoose : (n.choose j : ℝ) ^ 2 * j ! ≤ (n : ℝ) ^ (2 * j) / j ! := by
    calc (n.choose j : ℝ) ^ 2 * j ! ≤ ((n : ℝ) ^ j / j !) ^ 2 * j ! := by
          gcongr; exact Nat.choose_le_pow_div j n
      _ = _ := by field_simp; ring
  have hterm : (n.choose j : ℝ) ^ 2 * j ! * x ^ (n * Real.log n) ≤ √((4 * j) ^ j) / j ! := by
    calc _ ≤ (n : ℝ) ^ (2 * j) / j ! * (((n : ℝ) ^ (2 * j))⁻¹ * √((4 * j) ^ j)) := by gcongr
      _ = _ := by field_simp
  -- The square of the result is at most the product of the two terms on the right.
  have hsq : (√((4 * j : ℝ) ^ j) / j !) ^ 2 ≤ (16 * Real.exp 1) ^ j / j ! * (1 / 4) ^ j := by
    have hexp : (j : ℝ) ^ j / j ! ≤ Real.exp 1 ^ j := by
      rw [← Real.exp_natCast_mul, mul_one]
      exact Real.pow_div_factorial_le_exp j (by positivity) j
    calc (√((4 * j : ℝ) ^ j) / j !) ^ 2 = 4 ^ j / j ! * ((j : ℝ) ^ j / j !) := by
          rw [div_pow, Real.sq_sqrt (by positivity), mul_pow]; field_simp
      _ ≤ 4 ^ j / j ! * Real.exp 1 ^ j := by gcongr
      _ = _ := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_pow, ← mul_pow]
          ring_nf
  refine hterm.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith [sq_nonneg ((16 * Real.exp 1) ^ j / (j ! : ℝ) - (1 / 4 : ℝ) ^ j)]

/-- The bound for the shapes with a short first row, of length `n - j` with `n ≤ 4 j`. -/
private theorem choose_sq_mul_factorial_mul_rpow_le_of_le_four_mul {n j : ℕ} (hn : 1 ≤ n)
    (hj : j ≤ n) (hjn : n ≤ 4 * j) {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 1 - j / n) :
    (n.choose j : ℝ) ^ 2 * j ! * x ^ (n * Real.log n) ≤
      4 ^ n * Real.exp (-(n * Real.log n / 64)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set y : ℝ := j / n with hy
  have hy₁ : y ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) hn'.le
  have hy₄ : 1 / 4 ≤ y := by
    rw [hy, div_le_div_iff₀ (by norm_num) hn']
    exact_mod_cast (by omega : 1 * n ≤ j * 4)
  -- `1 - y ≤ (1 - y / 2) ^ 2 * (1 - y ^ 2 / 4) ≤ exp (-y - y ^ 2 / 4)`.
  have hx' : x ≤ Real.exp (-(y + 1 / 64)) := by
    have h₁ : 1 - y / 2 ≤ Real.exp (-(y / 2)) := by linarith [Real.add_one_le_exp (-(y / 2))]
    have h₂ : 1 - y ^ 2 / 4 ≤ Real.exp (-(y ^ 2 / 4)) := by
      linarith [Real.add_one_le_exp (-(y ^ 2 / 4))]
    calc x ≤ (1 - y / 2) ^ 2 * (1 - y ^ 2 / 4) := by
          nlinarith [mul_nonneg (sq_nonneg y) (by nlinarith [hy₁] : 0 ≤ 1 - (1 - y / 2) ^ 2)]
      _ ≤ Real.exp (-(y / 2)) ^ 2 * Real.exp (-(y ^ 2 / 4)) := by
          gcongr
          · nlinarith
          · linarith
      _ = Real.exp (-(y + y ^ 2 / 4)) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  have hfact : (j ! : ℝ) ≤ Real.exp (j * Real.log n) := by
    rw [Real.exp_natCast_mul, Real.exp_log hn']
    exact_mod_cast (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left hj j)
  have hchoose : (n.choose j : ℝ) ^ 2 ≤ 4 ^ n := by
    calc (n.choose j : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := by
          gcongr; exact_mod_cast Nat.choose_le_two_pow n j
      _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc _ ≤ 4 ^ n * Real.exp (j * Real.log n) *
        Real.exp (-(y + 1 / 64)) ^ (n * Real.log n) := by gcongr
    _ = _ := by
      rw [← Real.exp_mul, mul_assoc, ← Real.exp_add]
      congr 2
      rw [hy]
      field_simp
      ring

/-- The shares of the shapes with a first row of length `n - j`, for `1 ≤ j ≤ n`, have a sum that is
bounded independently of `n`. -/
private theorem exists_sum_choose_sq_mul_factorial_mul_rpow_le :
    ∃ B : ℝ, ∀ (n : ℕ) (x : ℕ → ℝ), 1 ≤ n → (∀ j ∈ Icc 1 n, 0 ≤ x j) →
      (∀ j ∈ Icc 1 n, x j ≤ 1 - 2 * j * (n - j + 1) / (n : ℝ) ^ 2) →
      (∀ j ∈ Icc 1 n, x j ≤ 1 - j / n) →
      ∑ j ∈ Icc 1 n, (n.choose j : ℝ) ^ 2 * j ! * x j ^ (n * Real.log n) ≤ B := by
  set a : ℕ → ℝ := fun j ↦ ((16 * Real.exp 1) ^ j / j ! + (1 / 4) ^ j) / 2
  have ha : Summable a :=
    ((Real.summable_pow_div_factorial _).add
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).div_const 2
  have ha₀ (j : ℕ) : 0 ≤ a j := by positivity
  set K := 64 * Real.log 8 with hK
  refine ⟨∑' j, a j + Real.exp (Real.exp K / 64), fun n x hn hx₀ hx₁ hx₂ ↦ ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set b : ℝ := 4 ^ n * Real.exp (-(n * Real.log n / 64))
  have hterm : ∀ j ∈ Icc 1 n,
      (n.choose j : ℝ) ^ 2 * j ! * x j ^ (n * Real.log n) ≤ a j + b := fun j hj ↦ by
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.1 hj
    rcases le_total (4 * j) n with h | h
    · exact (choose_sq_mul_factorial_mul_rpow_le_of_four_mul_le hj₁ h (hx₀ j hj)
        (hx₁ j hj)).trans (le_add_of_nonneg_right (by positivity))
    · exact (choose_sq_mul_factorial_mul_rpow_le_of_le_four_mul hn hj₂ h (hx₀ j hj)
        (hx₂ j hj)).trans (le_add_of_nonneg_left (ha₀ j))
  -- The `n` terms `b` add up to at most `exp (n (K - log n) / 64)`, and `n (K - log n) ≤ exp K`.
  have hb : n * b ≤ Real.exp (Real.exp K / 64) := by
    calc n * b ≤ 2 ^ n * b := by gcongr; exact_mod_cast n.lt_two_pow_self.le
      _ = Real.exp (n * (K - Real.log n) / 64) := by
          rw [← mul_assoc, ← mul_pow, show (2 * 4 : ℝ) = Real.exp (Real.log 8) by
            rw [Real.exp_log (by norm_num)]; norm_num, ← Real.exp_natCast_mul, ← Real.exp_add, hK]
          congr 1
          ring
      _ ≤ _ := by
          gcongr
          calc n * (K - Real.log n) ≤ n * Real.exp (K - Real.log n) := by
                gcongr; linarith [Real.add_one_le_exp (K - Real.log n)]
            _ = Real.exp K := by rw [Real.exp_sub, Real.exp_log hn']; field_simp
  calc _ ≤ ∑ j ∈ Icc 1 n, (a j + b) := sum_le_sum hterm
    _ = ∑ j ∈ Icc 1 n, a j + n * b := by simp [sum_add_distrib]
    _ ≤ _ := add_le_add (ha.sum_le_tsum _ fun j _ ↦ ha₀ j) hb

/-! ### The character sum -/

/-- The sum of `d_μ² max(r_μ, 0) ^ (n log n)` over the shapes `μ ≠ (n)` is bounded independently of
`n`, by grouping the shapes according to their first rows. -/
private theorem exists_sum_standardCount_sq_mul_max_rpow_le :
    ∃ B : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∑ μ : n.Partition with μ ≠ Nat.Partition.indiscrete n,
        (standardCount (ofPartition μ) : ℝ) ^ 2 *
          max (randomTranspositionEigenvalue μ) 0 ^ (n * Real.log n) ≤ B := by
  obtain ⟨B, hB⟩ := exists_sum_choose_sq_mul_factorial_mul_rpow_le
  refine ⟨B, fun n hn ↦ ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- The bound for the eigenvalues at the shapes with a first row of length `n - j`.
  set x : ℕ → ℝ := fun j ↦ min (1 - 2 * j * (n - j + 1) / (n : ℝ) ^ 2) (1 - j / n) with hx
  have hx₀ : ∀ j ∈ Icc 1 n, 0 ≤ x j := fun j hj ↦ by
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hj).2
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
    refine le_min (sub_nonneg.2 ?_) (sub_nonneg.2 (div_le_one_of_le₀ hj' hn'.le))
    rw [div_le_one (by positivity)]
    rcases hn.eq_or_lt with rfl | hn₃
    · obtain rfl | rfl : j = 1 ∨ j = 2 := by have := mem_Icc.1 hj; omega
      all_goals norm_num
    · have hn₃' : (3 : ℝ) ≤ n := by exact_mod_cast hn₃
      nlinarith [sq_nonneg ((n : ℝ) + 1 - 2 * j)]
  refine le_trans ?_ (hB n x (by omega) hx₀ (fun j _ ↦ min_le_left _ _) fun j _ ↦ min_le_right _ _)
  have hmaps : ∀ μ ∈ univ.filter fun μ : n.Partition ↦ μ ≠ Nat.Partition.indiscrete n,
      n - (ofPartition μ).rowLen 0 ∈ Icc 1 n := fun μ hμ ↦ by
    have := Nat.Partition.rowLen_zero_ofPartition_lt_iff.2 (mem_filter.1 hμ).2
    exact mem_Icc.2 ⟨by omega, Nat.sub_le _ _⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun j hj ↦ ?_
  obtain ⟨-, hj₂⟩ := mem_Icc.1 hj
  have hsq : ∑ μ : n.Partition with (ofPartition μ).rowLen 0 = n - j,
      (standardCount (ofPartition μ) : ℝ) ^ 2 ≤ (n.choose j : ℝ) ^ 2 * j ! := by
    have := Nat.sum_sq_standardCount_rowLen_eq_le n (n - j)
    rw [Nat.sub_sub_self hj₂] at this
    exact_mod_cast this
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (hx₀ j hj) _))
  rw [sum_mul, filter_filter]
  refine (sum_le_sum (g := fun μ ↦ (standardCount (ofPartition μ) : ℝ) ^ 2 *
    x j ^ (n * Real.log n)) fun μ hμ ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (fun μ hμ ↦ ?_) fun μ _ _ ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hx₀ j hj) _))
  · obtain ⟨-, hμ₁, hμ₂⟩ := mem_filter.1 hμ
    have hl := Nat.Partition.rowLen_zero_ofPartition_lt_iff.2 hμ₁
    have hl' : ((ofPartition μ).rowLen 0 : ℝ) = n - j := by
      rw [← hμ₂, Nat.cast_sub hl.le]; ring
    have h₁ := μ.randomTranspositionEigenvalue_le_one_sub
    have h₂ := μ.randomTranspositionEigenvalue_le_rowLen_div
    rw [hl', sub_sub_cancel] at h₁
    rw [hl', sub_div, div_self hn'.ne'] at h₂
    have hL : 0 ≤ n * Real.log n := mul_nonneg hn'.le (Real.log_natCast_nonneg n)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_right _ _) (max_le (le_min h₁ h₂) (hx₀ j hj)) hL) (sq_nonneg _)
  · obtain ⟨-, hμ₁, hμ₂⟩ := mem_filter.1 hμ
    have hl := Nat.Partition.rowLen_zero_ofPartition_lt_iff.2 hμ₁
    exact mem_filter.2 ⟨mem_univ _, by omega⟩

/-- The positive part of the eigenvalue at a shape and that of the eigenvalue at the conjugate
shape, shifted by `2 / n`, together control the absolute value of the eigenvalue. -/
private theorem abs_randomTranspositionEigenvalue_rpow_le {n : ℕ} (μ : n.Partition) (L : ℝ) :
    |randomTranspositionEigenvalue μ| ^ L ≤ max (randomTranspositionEigenvalue μ) 0 ^ L +
      max (randomTranspositionEigenvalue μ.conjugate - 2 / n) 0 ^ L := by
  rw [Nat.Partition.randomTranspositionEigenvalue_conjugate]
  rcases le_total 0 (randomTranspositionEigenvalue μ) with h | h
  · rw [abs_of_nonneg h, max_eq_left h]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (le_max_right _ _) _)
  · rw [abs_of_nonpos h, sub_sub_cancel_left, max_eq_left (neg_nonneg.2 h)]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (le_max_right _ _) _)

/-- The sum of `d_μ² |r_μ| ^ (n log n)` over the shapes `μ ≠ (n)` is bounded independently of `n`:
the negative eigenvalues are, up to the sign, smaller than the eigenvalues of the conjugate
shapes. -/
private theorem exists_sum_spechtChar_sq_mul_abs_rpow_le :
    ∃ B : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∑ μ : n.Partition with μ ≠ Nat.Partition.indiscrete n,
        (spechtChar μ 1 : ℝ) ^ 2 * |randomTranspositionEigenvalue μ| ^ (n * Real.log n) ≤ B := by
  obtain ⟨B, hB⟩ := exists_sum_standardCount_sq_mul_max_rpow_le
  refine ⟨B + (1 + B), fun n hn ↦ ?_⟩
  have : NeZero n := ⟨by omega⟩
  have hL : 0 ≤ n * Real.log n := mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg n)
  set L := n * Real.log n
  set d : n.Partition → ℝ := fun μ ↦ standardCount (ofPartition μ)
  -- The shifted eigenvalue `r_μ - 2 / n` is `-r_μ'` for the conjugate shape `μ'`.
  set g : n.Partition → ℝ := fun μ ↦
    d μ ^ 2 * max (randomTranspositionEigenvalue μ - 2 / n) 0 ^ L with hg
  have hg₀ (μ : n.Partition) : 0 ≤ g μ :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_max_right _ _) _)
  have hterm (μ : n.Partition) :
      (spechtChar μ 1 : ℝ) ^ 2 * |randomTranspositionEigenvalue μ| ^ L ≤
        d μ ^ 2 * max (randomTranspositionEigenvalue μ) 0 ^ L + g μ.conjugate := by
    have hd : (spechtChar μ 1 : ℝ) = d μ := by
      rw [spechtChar_one, finrank_spechtModule, Int.cast_natCast]
    have hd' : d μ.conjugate = d μ := by
      simp only [d, ofPartition_conjugate, standardCount_transpose]
    simp only [hg]
    rw [hd, hd', ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_randomTranspositionEigenvalue_rpow_le μ L) (sq_nonneg _)
  have hsum : ∑ μ : n.Partition with μ ≠ Nat.Partition.indiscrete n, g μ.conjugate ≤ 1 + B := by
    have hinv : Function.Involutive (@Nat.Partition.conjugate n) :=
      Nat.Partition.conjugate_conjugate
    calc _ ≤ ∑ μ : n.Partition, g μ.conjugate :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun μ _ _ ↦ hg₀ _
      _ = ∑ μ, g μ := Equiv.sum_comp (hinv.toPerm _) g
      _ = g (Nat.Partition.indiscrete n) + ∑ μ with μ ≠ Nat.Partition.indiscrete n, g μ := by
          rw [filter_ne', add_sum_erase _ _ (mem_univ _)]
      _ ≤ 1 + ∑ μ with μ ≠ Nat.Partition.indiscrete n,
            d μ ^ 2 * max (randomTranspositionEigenvalue μ) 0 ^ L := by
          refine add_le_add ?_ (sum_le_sum fun μ _ ↦ ?_)
          · have hd : d (Nat.Partition.indiscrete n) = 1 := by
              simp only [d, standardCount_eq_one_of_colLen_le_one
                (colLen_ofPartition_indiscrete_le_one n), Nat.cast_one]
            simp only [hg]
            rw [hd, one_pow, one_mul, randomTranspositionEigenvalue_indiscrete]
            refine Real.rpow_le_one (le_max_right _ _) (max_le ?_ zero_le_one) hL
            linarith [show (0 : ℝ) ≤ 2 / n by positivity]
          · simp only [hg]
            gcongr
            linarith [show (0 : ℝ) ≤ 2 / n by positivity]
      _ ≤ 1 + B := by gcongr; exact hB n hn
  calc _ ≤ ∑ μ : n.Partition with μ ≠ Nat.Partition.indiscrete n,
        (d μ ^ 2 * max (randomTranspositionEigenvalue μ) 0 ^ L + g μ.conjugate) :=
        sum_le_sum fun μ _ ↦ hterm μ
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add (hB n hn) hsum

/-- After `k ≥ (n/2) (log n + c)` steps, an eigenvalue `r` of the shuffle at a shape other than
`(n)` contributes at most `exp (-2 c) |r| ^ (n log n)`. -/
private theorem randomTranspositionEigenvalue_pow_le {n : ℕ} {μ : n.Partition}
    (hμ : μ ≠ Nat.Partition.indiscrete n) {c : ℝ} (hc : 0 ≤ c) {k : ℕ}
    (hk : n / 2 * (Real.log n + c) ≤ k) :
    randomTranspositionEigenvalue μ ^ (2 * k) ≤
      Real.exp (-c) ^ 2 * |randomTranspositionEigenvalue μ| ^ (n * Real.log n) := by
  have hn : (0 : ℝ) < n := by
    have := Nat.Partition.rowLen_zero_ofPartition_lt_iff.2 hμ
    exact_mod_cast (by omega : 0 < n)
  have hL : 0 ≤ n * Real.log n := mul_nonneg hn.le (Real.log_natCast_nonneg n)
  have hr : |randomTranspositionEigenvalue μ| ≤ Real.exp (-(2 / n)) := by
    linarith [Nat.Partition.abs_randomTranspositionEigenvalue_le hμ,
      Real.add_one_le_exp (-(2 / n : ℝ))]
  have hr₁ : |randomTranspositionEigenvalue μ| ≤ 1 :=
    hr.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  calc randomTranspositionEigenvalue μ ^ (2 * k)
      = |randomTranspositionEigenvalue μ| ^ ((2 * k : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, (even_two_mul k).pow_abs]
    _ ≤ |randomTranspositionEigenvalue μ| ^ (n * c + n * Real.log n) := by
        refine Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hr₁ (by positivity) ?_
        push_cast
        linarith
    _ = |randomTranspositionEigenvalue μ| ^ (n * c) *
          |randomTranspositionEigenvalue μ| ^ (n * Real.log n) :=
        Real.rpow_add_of_nonneg (abs_nonneg _) (by positivity) hL
    _ ≤ Real.exp (-(2 / n)) ^ (n * c) *
          |randomTranspositionEigenvalue μ| ^ (n * Real.log n) := by gcongr
    _ = _ := by
        rw [← Real.exp_mul, ← Real.exp_natCast_mul]
        congr 2
        field_simp
        push_cast
        ring

/-! ### The Diaconis–Shahshahani bound -/

/-- **The Diaconis–Shahshahani bound for random transpositions.** There is a constant `A` such that,
for every `n ≥ 1`, every `c ≥ 0` and every time `k ≥ (n/2) (log n + c)`, the law `P^{*k}` of the
random transposition shuffle of `n` cards after `k` steps satisfies `2 ‖P^{*k} - U‖ ≤ A exp (-c)`
and `n! ∑_σ (P^{*k}(σ) - 1/n!)² ≤ (A exp (-c))²`, where `U` is the uniform law and
`‖P^{*k} - U‖ = tvDist P^{*k} U / 2` is the total variation distance normalized to lie in
`[0, 1]`. -/
theorem exists_tvDist_mconvolutionPower_randomTransposition_le_of_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) [NeZero n] [MeasurableSpace (Perm (Fin n))]
      [MeasurableSingletonClass (Perm (Fin n))] (c : ℝ) (k : ℕ), 0 ≤ c →
      n / 2 * (Real.log n + c) ≤ k →
        2 * (tvDist ((randomTransposition n).mconvolutionPower k)
            (Measure.uniformOfFinset univ) / 2) ≤ A * Real.exp (-c) ∧
          (n ! : ℝ) * ∑ σ, (((randomTransposition n).mconvolutionPower k).real {σ} -
            (n ! : ℝ)⁻¹) ^ 2 ≤ (A * Real.exp (-c)) ^ 2 := by
  obtain ⟨B, hB⟩ := exists_sum_spechtChar_sq_mul_abs_rpow_le
  refine ⟨√|B|, Real.sqrt_nonneg _, fun n _ _ _ c k hc hk ↦ ?_⟩
  have hsum : ∑ μ : n.Partition with μ ≠ Nat.Partition.indiscrete n,
      (spechtChar μ 1 : ℝ) ^ 2 * randomTranspositionEigenvalue μ ^ (2 * k) ≤
        (√|B| * Real.exp (-c)) ^ 2 := by
    rcases (NeZero.one_le (n := n)).eq_or_lt with rfl | hn
    · rw [filter_false_of_mem fun μ _ ↦ not_not.2 (Subsingleton.elim _ _), sum_empty]
      positivity
    calc _ ≤ ∑ μ : n.Partition with μ ≠ Nat.Partition.indiscrete n, Real.exp (-c) ^ 2 *
          ((spechtChar μ 1 : ℝ) ^ 2 * |randomTranspositionEigenvalue μ| ^ (n * Real.log n)) := by
          refine sum_le_sum fun μ hμ ↦ ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left
            (randomTranspositionEigenvalue_pow_le (mem_filter.1 hμ).2 hc hk) (sq_nonneg _)
      _ ≤ Real.exp (-c) ^ 2 * |B| := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left ((hB n hn).trans (le_abs_self B)) (sq_nonneg _)
      _ = _ := by rw [mul_pow, Real.sq_sqrt (abs_nonneg B), mul_comm]
  refine ⟨le_of_sq_le_sq ?_ (by positivity), ?_⟩
  · have := four_mul_sq_tvDist_mconvolutionPower_randomTransposition_div_two_le (n := n) k
    rw [mul_pow]
    linarith
  · rwa [factorial_mul_sum_sq_mconvolutionPower_randomTransposition_sub_inv_eq]

/-- **The Diaconis–Shahshahani bound at the time `k = (n/2) (log n + c)`.** There is a constant `A`
such that, for every `n`, every `c > 0` and every `k` with `k = (n/2) (log n + c)`, the law `P^{*k}`
of the random transposition shuffle of `n` cards after `k` steps satisfies
`2 ‖P^{*k} - U‖ ≤ A exp (-c)` and `n! ∑_σ (P^{*k}(σ) - 1/n!)² ≤ (A exp (-c))²`. For `n ≥ 1`,
`TauCeti.Probability.exists_tvDist_mconvolutionPower_randomTransposition_le_of_le` is more general;
for `n = 0` the shuffle has the zero measure as its law, and only the time `k = 0` is allowed. -/
theorem exists_tvDist_mconvolutionPower_randomTransposition_le :
    ∃ A : ℝ, ∀ (n : ℕ) [MeasurableSpace (Perm (Fin n))]
      [MeasurableSingletonClass (Perm (Fin n))] (c : ℝ) (k : ℕ), 0 < c →
      k = n / 2 * (Real.log n + c) →
        2 * (tvDist ((randomTransposition n).mconvolutionPower k)
            (Measure.uniformOfFinset univ) / 2) ≤ A * Real.exp (-c) ∧
          (n ! : ℝ) * ∑ σ, (((randomTransposition n).mconvolutionPower k).real {σ} -
            (n ! : ℝ)⁻¹) ^ 2 ≤ (A * Real.exp (-c)) ^ 2 := by
  obtain ⟨A, hA₀, hA⟩ := exists_tvDist_mconvolutionPower_randomTransposition_le_of_le
  refine ⟨A, fun n _ _ c k hc hk ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : k = 0 := by simpa using hk
    have hU : Measure.uniformOfFinset univ = Measure.dirac (1 : Perm (Fin 0)) := by
      rw [← uniformOn_coe_finset_eq_uniformOfFinset, coe_univ]
      exact Measure.eq_dirac_of_subsingleton _ _
    rw [Measure.mconvolutionPower_zero, hU, tvDist_self, Fintype.sum_eq_zero _ fun σ ↦ by
      rw [Subsingleton.elim σ 1]; simp, zero_div, mul_zero, mul_zero]
    exact ⟨by positivity, by positivity⟩
  · have : NeZero n := ⟨hn⟩
    exact hA n c k hc.le hk.ge

/-! ### Cutoff -/

/-- The lower bound of `TauCeti.Probability.ceil_le_mixingTime_randomTransposition` is
`(1/2) n log n` up to a multiple of `n`. -/
private theorem half_mul_log_sub_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {n : ℕ} (hn : 1 ≤ n) :
    n / 2 * Real.log n - (1 + Real.log (6 / (1 - ε))) / 2 * n ≤
      (n - 1 : ℝ) / 2 * Real.log ((1 - ε) * n / 6) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hε : 0 < 1 - ε := by linarith
  have hD : 0 ≤ Real.log (6 / (1 - ε)) := Real.log_nonneg ((one_le_div hε).2 (by linarith))
  have hlog : Real.log ((1 - ε) * n / 6) = Real.log n - Real.log (6 / (1 - ε)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
  rw [hlog]
  linarith

/-- **Cutoff for random transpositions.** For `0 < ε < 1` the mixing time `t_mix(ε)` of the random
transposition shuffle of `n` cards is `(1/2) n log n` up to an error of at most `C n`, where `C`
depends only on `ε`. -/
theorem mixingTime_randomTransposition_window {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C : ℝ, ∀ (n : ℕ) [MeasurableSpace (Perm (Fin n))]
      [MeasurableSingletonClass (Perm (Fin n))],
      (⌈n / 2 * Real.log n - C * n⌉₊ : ℕ∞) ≤
          (randomTransposition n).multiplicativeWalk.mixingTime
            (Measure.uniformOfFinset univ) ε ∧
        (randomTransposition n).multiplicativeWalk.mixingTime (Measure.uniformOfFinset univ) ε ≤
          ⌈n / 2 * Real.log n + C * n⌉₊ := by
  obtain ⟨A, hA₀, hA⟩ := exists_tvDist_mconvolutionPower_randomTransposition_le_of_le
  -- `a` makes the upper bound `A * exp (-2 a)` at most `2 ε`, and `b` is the loss in the lower one.
  set a := A / (4 * ε)
  set b := (1 + Real.log (6 / (1 - ε))) / 2
  have ha₀ : 0 ≤ a := by positivity
  refine ⟨max a b, fun n _ _ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (randomTransposition 0).multiplicativeWalk.mixingTime
        (Measure.uniformOfFinset univ) ε ≤ (0 : ℕ) := by
      refine Kernel.mixingTime_le_of_tvToStationary_le ?_
      rw [← uniformOn_coe_finset_eq_uniformOfFinset, coe_univ, Kernel.tvToStationary_zero]
      simpa [uniformOn_univ_real_singleton] using hε₀.le
    simpa using h0
  have : NeZero n := ⟨hn.ne'⟩
  constructor
  · refine le_trans (Nat.cast_le.2 (Nat.ceil_mono ?_))
      (ceil_le_mixingTime_randomTransposition n hε₁)
    refine le_trans ?_ (half_mul_log_sub_le hε₀ hε₁ hn)
    gcongr
    exact le_max_right a b
  · refine Kernel.mixingTime_le_of_tvToStationary_le ?_
    have hk : n / 2 * (Real.log n + 2 * a) ≤ (⌈n / 2 * Real.log n + max a b * n⌉₊ : ℝ) := by
      calc n / 2 * (Real.log n + 2 * a) = n / 2 * Real.log n + a * n := by ring
        _ ≤ n / 2 * Real.log n + max a b * n := by gcongr; exact le_max_left a b
        _ ≤ _ := Nat.le_ceil _
    have h := (hA n (2 * a) _ (mul_nonneg zero_le_two ha₀) hk).1
    have hexp : A * Real.exp (-(2 * a)) ≤ 2 * ε := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      calc A = 2 * ε * (2 * a) := by simp only [a]; field_simp; norm_num
        _ ≤ 2 * ε * Real.exp (2 * a) := by
            gcongr; linarith [Real.add_one_le_exp (2 * a)]
    rw [Measure.tvToStationary_multiplicativeWalk]
    linarith

end TauCeti.Probability
