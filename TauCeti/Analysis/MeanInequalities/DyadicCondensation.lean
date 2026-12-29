/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.Analysis.PSeries
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Dyadic condensation of weighted `ℓ_q` norms of antitone sequences

Cauchy's condensation test compares the sum of an antitone sequence `a` with the sum of
`2^k a_{2^k}`. This file proves the weighted `ℓ_q` form of this comparison for every exponent
`0 < q ≤ ∞` and every real weight exponent `s`: for antitone `a : ℕ → ℝ≥0∞`, the two quantities

`‖((n + 1)^{s - 1/q} a_n)_{n ≥ 0}‖_{ℓ_q}` and `a_0 + ‖(2^{ks} a_{2^k})_{k ≥ 0}‖_{ℓ_q}`

are each bounded by a constant times the other, the constant depending only on `s` and `q`.
For `q = ∞` the weight is `(n + 1)^s`, since `1 / q = 0`. The `ℓ_q` quasi-norm of a sequence is
its `L^q` seminorm `eLpNorm · q count` for the counting measure.

For the sequence `a_n = E_n(f)` of errors of best approximation of an approximation scheme, the
first quantity is Pietsch's approximation quasi-norm of `f` and the second its dyadic
quasi-norm, so the comparison says that both define the same approximation spaces.

## Main results

* `TauCeti.exists_eLpNorm_add_one_rpow_mul_le_of_antitone`: the weighted `ℓ_q` norm is
  controlled by its dyadic condensation.
* `TauCeti.exists_add_eLpNorm_two_rpow_mul_le_of_antitone`: the dyadic condensation is
  controlled by the weighted `ℓ_q` norm, for `q ≠ 0`.
* `Antitone.sum_range_two_pow_mul_rpow_le` (every real `p`) and
  `Antitone.sum_range_rpow_le_sum_range_two_pow_mul` (`0 ≤ p`): finite forms with explicit
  constants for `p`-th powers, sampling the block starts `a (2 ^ k - 1)`, so that the blocks
  `[2 ^ k - 1, 2 ^ (k + 1) - 1)` start at index zero.

## Implementation notes

On the dyadic block `2^k ≤ n < 2^{k+1}` the weight `(n + 1)^t` lies within a factor `2^{|t|}`
of `2^{tk}`, and `a_{2^{k+1}} ≤ a_n ≤ a_{2^k}`. For finite `q = r` the block has `2^k` terms, and
`2^k · 2^{(s - 1/r) k r} = 2^{skr}`, so the `r`-th power of the block sum is comparable to
`(2^{ks} a_{2^k})^r`; for `q = ∞` the supremum over the block is comparable to `2^{ks} a_{2^k}`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer,
  1993, Chapter 7.
* A. Pietsch, *Approximation spaces*, J. Approx. Theory 32 (1981), 115–134.
-/

public section

open MeasureTheory Measure Filter
open scoped ENNReal NNReal

namespace TauCeti

/-- The bounds `2^k ≤ n + 1 ≤ 2^{k+1}` on the dyadic block `2^k ≤ n < 2^{k+1}`. -/
private theorem two_pow_le_natCast_add_one {n k : ℕ} (h₁ : 2 ^ k ≤ n) (h₂ : n < 2 ^ (k + 1)) :
    (2 : ℝ≥0∞) ^ k ≤ n + 1 ∧ (n : ℝ≥0∞) + 1 ≤ 2 ^ (k + 1) := by
  constructor <;> exact_mod_cast (by omega)

variable {s r t : ℝ} {a : ℕ → ℝ≥0∞}

/-- The exponent identity `2^k · 2^{tkr} = 2^{skr}` for `t r = s r - 1`, which holds for
`t = s - 1/r`. -/
private theorem two_pow_mul_two_rpow (htr : t * r = s * r - 1) (k : ℕ) :
    (2 : ℝ≥0∞) ^ k * 2 ^ (t * k * r) = 2 ^ (s * k * r) := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  linear_combination (k : ℝ) * htr

private theorem sub_one_div_mul (hr : 0 < r) : (s - 1 / r) * r = s * r - 1 := by
  field_simp

/-- For `t r = s r - 1`, summing `(2^{tk} x)^r` over the `2^k` terms of the dyadic block
`[2^k, 2^{k+1})` gives `(2^{sk} x)^r`. -/
private theorem sum_Ico_two_pow_const_rpow (hr : 0 < r) (htr : t * r = s * r - 1) (k : ℕ)
    (x : ℝ≥0∞) :
    ∑ _n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((2 : ℝ≥0∞) ^ (t * k) * x) ^ r =
      ((2 : ℝ≥0∞) ^ (s * k) * x) ^ r := by
  rw [Finset.sum_const, Nat.card_Ico_two_pow, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul]
  rw [← mul_assoc, two_pow_mul_two_rpow htr k]

/-- The `r`-th power sum of the weighted sequence is at most `a_0^r` plus a constant times that
of its dyadic condensation. -/
private theorem tsum_rpow_le (hr : 0 < r) (ha : Antitone a) :
    ∑' n : ℕ, (((n : ℝ≥0∞) + 1) ^ (s - 1 / r) * a n) ^ r ≤
      a 0 ^ r + 2 ^ (|s - 1 / r| * r) * ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (s * k) * a (2 ^ k)) ^ r := by
  set t := s - 1 / r
  have htr : t * r = s * r - 1 := sub_one_div_mul hr
  rw [tsum_eq_add_tsum_sum_Ico_two_pow, ← ENNReal.tsum_mul_left]
  simp only [CharP.cast_eq_zero, zero_add, ENNReal.one_rpow, one_mul]
  gcongr with k
  calc ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((((n : ℕ) : ℝ≥0∞) + 1) ^ t * a n) ^ r
      ≤ ∑ _n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          ((2 : ℝ≥0∞) ^ |t| * (2 : ℝ≥0∞) ^ (t * k) * a (2 ^ k)) ^ r :=
        Finset.sum_le_sum fun n hn ↦ by
          obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.1 hn
          obtain ⟨hy₁, hy₂⟩ := two_pow_le_natCast_add_one h₁ h₂
          gcongr
          · exact ENNReal.rpow_le_two_rpow_abs_mul_two_rpow_mul hy₁ hy₂ t
          · exact ha h₁
    _ = 2 ^ (|t| * r) * ∑ _n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          ((2 : ℝ≥0∞) ^ (t * k) * a (2 ^ k)) ^ r := by
        rw [Finset.mul_sum, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul]
    _ = 2 ^ (|t| * r) * ((2 : ℝ≥0∞) ^ (s * k) * a (2 ^ k)) ^ r := by
        rw [sum_Ico_two_pow_const_rpow hr htr]

/-- The `r`-th power sum of the dyadic condensation is at most a constant times that of the
weighted sequence. -/
private theorem tsum_two_rpow_rpow_le (hr : 0 < r) (ha : Antitone a) :
    ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (s * k) * a (2 ^ k)) ^ r ≤
      (1 + 2 ^ (s * r) * 2 ^ (|s - 1 / r| * r)) *
        ∑' n : ℕ, (((n : ℝ≥0∞) + 1) ^ (s - 1 / r) * a n) ^ r := by
  set t := s - 1 / r
  have htr : t * r = s * r - 1 := sub_one_div_mul hr
  set u : ℕ → ℝ≥0∞ := fun n ↦ (((n : ℝ≥0∞) + 1) ^ t * a n) ^ r
  have hblock (k : ℕ) : ((2 : ℝ≥0∞) ^ (s * (k + 1 : ℕ)) * a (2 ^ (k + 1))) ^ r ≤
      2 ^ (s * r) * 2 ^ (|t| * r) * ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), u n := by
    calc ((2 : ℝ≥0∞) ^ (s * (k + 1 : ℕ)) * a (2 ^ (k + 1))) ^ r
        = 2 ^ (s * r) * ∑ _n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
            ((2 : ℝ≥0∞) ^ (t * k) * a (2 ^ (k + 1))) ^ r := by
          rw [sum_Ico_two_pow_const_rpow hr htr, mul_comm s, ENNReal.rpow_natCast_mul,
            ENNReal.two_pow_succ_rpow, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
            ← ENNReal.rpow_mul]
      _ ≤ 2 ^ (s * r) * ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), 2 ^ (|t| * r) * u n := by
          gcongr with n hn
          obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.1 hn
          obtain ⟨hy₁, hy₂⟩ := two_pow_le_natCast_add_one h₁ h₂
          calc ((2 : ℝ≥0∞) ^ (t * k) * a (2 ^ (k + 1))) ^ r
              ≤ ((2 : ℝ≥0∞) ^ |t| * (((n : ℕ) : ℝ≥0∞) + 1) ^ t * a n) ^ r := by
                gcongr
                · exact ENNReal.two_rpow_mul_le_two_rpow_abs_mul_rpow hy₁ hy₂ t
                · exact ha h₂.le
            _ = 2 ^ (|t| * r) * u n := by
                rw [mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul]
      _ = 2 ^ (s * r) * 2 ^ (|t| * r) * ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), u n := by
          rw [← Finset.mul_sum, mul_assoc]
  have hu0 : a 1 ^ r ≤ u 0 := by
    simpa [u] using ENNReal.rpow_le_rpow (ha zero_le_one) hr.le
  rw [tsum_eq_zero_add' CompleteLattice.summable, add_mul, one_mul]
  simp only [CharP.cast_eq_zero, mul_zero, ENNReal.rpow_zero, one_mul, pow_zero]
  gcongr
  · exact hu0.trans (le_tsum _ 0)
  · calc ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (s * (k + 1 : ℕ)) * a (2 ^ (k + 1))) ^ r
        ≤ ∑' k, 2 ^ (s * r) * 2 ^ (|t| * r) * ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), u n :=
          tsum_le_tsum hblock
      _ ≤ 2 ^ (s * r) * 2 ^ (|t| * r) * ∑' n, u n := by
          rw [ENNReal.tsum_mul_left, tsum_eq_add_tsum_sum_Ico_two_pow u]
          gcongr
          exact le_add_self

/-- For `q = ∞`: the supremum of the weighted sequence is at most `2^{|s|}` times `a_0` plus the
supremum of its dyadic condensation. -/
private theorem iSup_add_one_rpow_mul_le (ha : Antitone a) :
    ⨆ n : ℕ, ((n : ℝ≥0∞) + 1) ^ s * a n ≤
      2 ^ |s| * (a 0 + ⨆ k : ℕ, (2 : ℝ≥0∞) ^ (s * k) * a (2 ^ k)) := by
  refine iSup_le fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, zero_add, ENNReal.one_rpow, one_mul]
    exact le_self_add.trans (le_mul_of_one_le_left' (by
      simpa using ENNReal.rpow_le_rpow_of_exponent_le one_le_two (abs_nonneg s)))
  -- `n` lies in the dyadic block of `k = log₂ n`
  set k := Nat.log 2 n
  have h₁ : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have h₂ : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  obtain ⟨hy₁, hy₂⟩ := two_pow_le_natCast_add_one h₁ h₂
  calc ((n : ℝ≥0∞) + 1) ^ s * a n ≤ 2 ^ |s| * 2 ^ (s * k) * a (2 ^ k) := by
        gcongr
        · exact ENNReal.rpow_le_two_rpow_abs_mul_two_rpow_mul hy₁ hy₂ s
        · exact ha h₁
    _ ≤ 2 ^ |s| * (a 0 + ⨆ k : ℕ, 2 ^ (s * k) * a (2 ^ k)) := by
        rw [mul_assoc]
        gcongr
        exact (le_iSup (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * a (2 ^ k)) k).trans le_add_self

/-- For `q = ∞`: the supremum of the dyadic condensation is at most `2^{|s|}` times that of the
weighted sequence, by comparing `2^{ks} a_{2^k}` with the term `n = 2^k`. -/
private theorem iSup_two_rpow_mul_le (a : ℕ → ℝ≥0∞) :
    ⨆ k : ℕ, (2 : ℝ≥0∞) ^ (s * k) * a (2 ^ k) ≤
      2 ^ |s| * ⨆ n : ℕ, ((n : ℝ≥0∞) + 1) ^ s * a n := by
  refine iSup_le fun k ↦ ?_
  obtain ⟨hy₁, hy₂⟩ :=
    two_pow_le_natCast_add_one (le_refl (2 ^ k)) (Nat.pow_lt_pow_succ one_lt_two)
  calc (2 : ℝ≥0∞) ^ (s * k) * a (2 ^ k)
      ≤ 2 ^ |s| * ((((2 ^ k : ℕ) : ℝ≥0∞) + 1) ^ s * a (2 ^ k)) := by
        rw [← mul_assoc]
        gcongr
        exact ENNReal.two_rpow_mul_le_two_rpow_abs_mul_rpow hy₁ hy₂ s
    _ ≤ 2 ^ |s| * ⨆ n : ℕ, ((n : ℝ≥0∞) + 1) ^ s * a n := by
        gcongr
        exact le_iSup (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1) ^ s * a n) (2 ^ k)

/-- For `r > 0`, `(x^r + c S)^{1/r} ≤ (1 + c)^{1/r} (x + S^{1/r})`. -/
private theorem rpow_add_mul_le (hr : 0 < r) (x S c : ℝ≥0∞) :
    (x ^ r + c * S) ^ (1 / r) ≤ (1 + c) ^ (1 / r) * (x + S ^ (1 / r)) := by
  have h : x ^ r + c * S ≤ (1 + c) * (x + S ^ (1 / r)) ^ r := by
    rw [add_mul, one_mul]
    gcongr
    · exact le_self_add
    · calc S = (S ^ (1 / r)) ^ r := by rw [one_div, ENNReal.rpow_inv_rpow hr.ne']
        _ ≤ (x + S ^ (1 / r)) ^ r := by gcongr; exact le_add_self
  calc (x ^ r + c * S) ^ (1 / r) ≤ ((1 + c) * (x + S ^ (1 / r)) ^ r) ^ (1 / r) := by gcongr
    _ = (1 + c) ^ (1 / r) * (x + S ^ (1 / r)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
          ENNReal.rpow_rpow_inv hr.ne']

/-- `2 ^ x` is finite, so it is the coercion of a nonnegative real. -/
private theorem exists_coe_eq_two_rpow (x : ℝ) : ∃ C : ℝ≥0, (C : ℝ≥0∞) = 2 ^ x :=
  ⟨_, ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg' two_pos ENNReal.ofNat_ne_top)⟩

/-- **Dyadic condensation, upper bound.** For every real `s` and every exponent `q` there is a
constant `C` such that every antitone `a : ℕ → ℝ≥0∞` satisfies
`‖((n + 1)^{s - 1/q} a_n)_n‖_{ℓ_q} ≤ C (a_0 + ‖(2^{ks} a_{2^k})_k‖_{ℓ_q})`. -/
theorem exists_eLpNorm_add_one_rpow_mul_le_of_antitone (s : ℝ) (q : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ a : ℕ → ℝ≥0∞, Antitone a →
      eLpNorm (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * a n) q count ≤
        C * (a 0 + eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * a (2 ^ k)) q count) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact ⟨0, fun a _ ↦ by rw [eLpNorm_exponent_zero .of_discrete]; exact bot_le⟩
  rcases eq_or_ne q ∞ with rfl | hq
  · obtain ⟨C, hC⟩ := exists_coe_eq_two_rpow |s|
    refine ⟨C, fun a ha ↦ ?_⟩
    simp only [eLpNorm_count_top, eNorm_eq_self, ENNReal.toReal_top, div_zero, sub_zero, hC]
    exact iSup_add_one_rpow_mul_le ha
  · -- finite `q = r`: compare the `r`-th power sums
    have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    obtain ⟨c, hc⟩ := exists_coe_eq_two_rpow (|s - 1 / q.toReal| * q.toReal)
    refine ⟨(1 + c) ^ (1 / q.toReal), fun a ha ↦ ?_⟩
    simp only [eLpNorm_count_eq_tsum hq0 hq, eNorm_eq_self]
    rw [ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.coe_add, ENNReal.coe_one]
    calc (∑' n : ℕ, (((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * a n) ^ q.toReal) ^ (1 / q.toReal)
        ≤ (a 0 ^ q.toReal + c * ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (s * k) * a (2 ^ k)) ^ q.toReal) ^
            (1 / q.toReal) := by
          rw [hc]
          gcongr
          exact tsum_rpow_le hr ha
      _ ≤ _ := rpow_add_mul_le hr _ _ _

/-- **Dyadic condensation, lower bound.** For every real `s` and every exponent `q ≠ 0` there is
a constant `C` such that every antitone `a : ℕ → ℝ≥0∞` satisfies
`a_0 + ‖(2^{ks} a_{2^k})_k‖_{ℓ_q} ≤ C ‖((n + 1)^{s - 1/q} a_n)_n‖_{ℓ_q}`. -/
theorem exists_add_eLpNorm_two_rpow_mul_le_of_antitone (s : ℝ) {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    ∃ C : ℝ≥0, ∀ a : ℕ → ℝ≥0∞, Antitone a →
      a 0 + eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * a (2 ^ k)) q count ≤
        C * eLpNorm (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * a n) q count := by
  -- the first term `a 0` is the term `n = 0` of the weighted sequence; it remains to bound
  -- the condensation by `C'` times the weighted norm, with `C = 1 + C'`
  suffices h : ∃ C : ℝ≥0, ∀ a : ℕ → ℝ≥0∞, Antitone a →
      eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * a (2 ^ k)) q count ≤
        C * eLpNorm (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * a n) q count by
    obtain ⟨C, hC⟩ := h
    refine ⟨1 + C, fun a ha ↦ ?_⟩
    rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    refine add_le_add ?_ (hC a ha)
    simpa using eNorm_le_eLpNorm_count
      (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * a n) 0 hq0
  rcases eq_or_ne q ∞ with rfl | hq
  · obtain ⟨C, hC⟩ := exists_coe_eq_two_rpow |s|
    refine ⟨C, fun a _ ↦ ?_⟩
    simp only [eLpNorm_count_top, eNorm_eq_self, ENNReal.toReal_top, div_zero, sub_zero, hC]
    exact iSup_two_rpow_mul_le a
  · -- finite `q = r`: compare the `r`-th power sums
    have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    obtain ⟨c₁, hc₁⟩ := exists_coe_eq_two_rpow (s * q.toReal)
    obtain ⟨c₂, hc₂⟩ := exists_coe_eq_two_rpow (|s - 1 / q.toReal| * q.toReal)
    refine ⟨(1 + c₁ * c₂) ^ (1 / q.toReal), fun a ha ↦ ?_⟩
    simp only [eLpNorm_count_eq_tsum hq0 hq, eNorm_eq_self]
    rw [ENNReal.coe_rpow_of_nonneg _ (by positivity), ← ENNReal.mul_rpow_of_nonneg _ _
      (by positivity)]
    gcongr
    push_cast
    rw [hc₁, hc₂]
    exact tsum_two_rpow_rpow_le hr ha

end TauCeti

namespace Antitone

open Finset

variable {a : ℕ → ℝ≥0∞}

/-- **Finite Cauchy condensation, upper bound**, reindexed for a decreasing sequence starting at
index zero: for every real `p`, the dyadic samples `a (2 ^ k - 1)`, weighted by the block lengths
`2 ^ k`, carry at most twice the total `p`-th power mass. -/
theorem sum_range_two_pow_mul_rpow_le (ha : Antitone a) {p : ℝ} (N : ℕ) :
    ∑ k ∈ range N, 2 ^ k * a (2 ^ k - 1) ^ p ≤ 2 * ∑ i ∈ range (2 ^ N), a i ^ p := by
  rcases le_total 0 p with hp | hp
  · have hf : ∀ ⦃m n : ℕ⦄, 1 < m → m ≤ n → a (n - 1) ^ p ≤ a (m - 1) ^ p :=
      fun m n _ hmn ↦ ENNReal.rpow_le_rpow (ha (by omega)) hp
    have hshift : ∑ j ∈ Ico 2 (2 ^ N + 1), a (j - 1) ^ p = ∑ i ∈ Ico 1 (2 ^ N), a i ^ p := by
      simpa using (sum_Ico_add' (fun j ↦ a (j - 1) ^ p) 1 (2 ^ N) 1).symm
    calc
      _ ≤ ∑ k ∈ range (N + 1), 2 ^ k • a (2 ^ k - 1) ^ p := by
        simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact sum_le_sum_of_subset (range_subset_range.mpr N.le_succ)
      _ ≤ a 0 ^ p + 2 • ∑ i ∈ Ico 1 (2 ^ N), a i ^ p := by
        simpa [hshift] using sum_condensed_le (f := fun j ↦ a (j - 1) ^ p) hf N
      _ ≤ 2 * (a 0 ^ p + ∑ i ∈ Ico 1 (2 ^ N), a i ^ p) := by
        rw [nsmul_eq_mul, Nat.cast_ofNat, mul_add]
        gcongr
        exact le_mul_of_one_le_left' one_le_two
      _ = 2 * ∑ i ∈ range (2 ^ N), a i ^ p := by
        rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.two_pow_pos N)]
  · -- For `p ≤ 0` the powers increase, so each block start is the least term of the next block.
    have hf : Monotone fun i ↦ a i ^ p := fun i j hij ↦ ENNReal.rpow_le_rpow_of_nonpos (ha hij) hp
    refine le_trans ?_ (le_mul_of_one_le_left' one_le_two)
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, pow_succ, mul_two, ← sum_range_add_sum_Ico _ (Nat.le_add_right _ _)]
      gcongr
      calc
        (2 : ℝ≥0∞) ^ N * a (2 ^ N - 1) ^ p =
            ∑ _i ∈ Ico (2 ^ N) (2 ^ N + 2 ^ N), a (2 ^ N - 1) ^ p := by
          simp
        _ ≤ _ := sum_le_sum fun i hi ↦ hf (by simp only [mem_Ico] at hi; omega)

/-- **Finite Cauchy condensation, lower bound**, reindexed for a decreasing sequence starting at
index zero: the `p`-th power mass of the first `2 ^ N - 1` terms is at most the sum of the
dyadic samples `a (2 ^ k - 1)` weighted by the block lengths `2 ^ k`. -/
theorem sum_range_rpow_le_sum_range_two_pow_mul (ha : Antitone a) {p : ℝ} (hp : 0 ≤ p)
    (N : ℕ) :
    ∑ i ∈ range (2 ^ N - 1), a i ^ p ≤ ∑ k ∈ range N, 2 ^ k * a (2 ^ k - 1) ^ p := by
  have hf : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → a (n - 1) ^ p ≤ a (m - 1) ^ p :=
    fun m n _ hmn ↦ ENNReal.rpow_le_rpow (ha (by omega)) hp
  simpa [sum_Ico_eq_sum_range] using le_sum_condensed' (f := fun j ↦ a (j - 1) ^ p) hf N

end Antitone
