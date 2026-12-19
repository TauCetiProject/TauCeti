/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.OfDigits
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Group.Indicator
import TauCeti.Analysis.SpecificLimits.HalfPowSucc

/-!
# Comparing base-`b` expansions

Mathlib's `Real.ofDigits a` is the real number `0.a₀a₁a₂…` in base `b`. This file notes that the
all-zero digit sequence has value `0`, bounds `Real.ofDigits a` by its finite partial sums, and
deduces the lexicographic comparison of expansions: if the digits of the first sequence are at
most those of the second before position `n` (for instance, if the two agree there) and the first
has the smaller digit at `n`, then its value is at most that of the second, and strictly smaller
when the two digits at `n` differ by at least two. The strict form says, for example, that
ternary expansions using only the digits `0` and `2` are ordered lexicographically, which is how
the Cantor function is shown to take the dyadic value `0.s₀s₁…` (in base `2`) at the Cantor
point `0.(2s₀)(2s₁)…` (in base `3`).

For subsets `A : Set ℕ`, the file also defines the binary dyadic truncations `A.dyadicNum k` and
`A.dyadicApprox k = A.dyadicNum k / 2 ^ k`, establishes their fast-Cauchy modulus, and shows that
`A.dyadicApprox k` approximates `Real.ofDigits (A.indicator (1 : ℕ → Fin 2))` within `2 ^ (-k)`.

## Main definitions

* `Set.dyadicNum`: the `k`-bit binary numerator `∑_{j < k, j ∈ A} 2 ^ (k - 1 - j)`.
* `Set.dyadicApprox`: the `k`-th dyadic prefix sum
  `A.dyadicNum k / 2 ^ k = ∑_{j < k, j ∈ A} 2 ^ (-(j + 1))`.

## Main results

* `Real.ofDigits_const_zero`: the all-zero digit sequence has value `0`.
* `Real.sum_ofDigitsTerm_le_ofDigits`, `Real.ofDigits_le_sum_ofDigitsTerm_add`: the value of a
  digit sequence lies between its `n`-th partial sum and that partial sum plus `b⁻ⁿ`.
* `Real.ofDigits_add_le_ofDigits`: quantitative lexicographic comparison of `Real.ofDigits`.
* `Real.ofDigits_le_ofDigits_of_lt`: lexicographic monotonicity of `Real.ofDigits`.
* `Real.ofDigits_lt_ofDigits_of_add_one_lt`: strict lexicographic monotonicity when the first
  differing digits are at least two apart.
* `Set.dyadicApprox_eq_sum`: `A.dyadicApprox k` as a partial sum of `A`-indicated powers of `1 / 2`.
* `Set.abs_dyadicApprox_sub_le`: fast-Cauchy modulus `|A.dyadicApprox k - A.dyadicApprox (k + i)| ≤
  (1 / 2 : ℚ) ^ k`.
* `Set.abs_ofDigits_indicator_sub_dyadicApprox_le`: `A.dyadicApprox k` approximates
  `Real.ofDigits (A.indicator (1 : ℕ → Fin 2))` within `(1 / 2 : ℝ) ^ k`.
-/

public section

namespace Real

variable {b : ℕ}

/-- The all-zero digit sequence has value `0`. -/
@[simp]
theorem ofDigits_const_zero [NeZero b] : ofDigits (fun _ ↦ (0 : Fin b)) = 0 := by
  simp [ofDigits, ofDigitsTerm]

/-- A partial sum of the digit terms is a lower bound for the value of the digit sequence. -/
theorem sum_ofDigitsTerm_le_ofDigits (a : ℕ → Fin b) (n : ℕ) :
    ∑ i ∈ Finset.range n, ofDigitsTerm a i ≤ ofDigits a :=
  summable_ofDigitsTerm.sum_le_tsum _ fun _ _ ↦ ofDigitsTerm_nonneg

/-- The value of a digit sequence exceeds its `n`-th partial sum by at most `b⁻ⁿ`. -/
theorem ofDigits_le_sum_ofDigitsTerm_add (a : ℕ → Fin b) (n : ℕ) :
    ofDigits a ≤ ∑ i ∈ Finset.range n, ofDigitsTerm a i + ((b : ℝ) ^ n)⁻¹ := by
  rw [ofDigits_eq_sum_add_ofDigits a n]
  exact add_le_add_right (mul_le_of_le_one_right (by positivity) (ofDigits_le_one _)) _

/-- If the digits of `a` are at most those of `a'` before position `n`, the value of `a'`
exceeds that of `a` by at least `(a' n - a n - 1) b⁻⁽ⁿ⁺¹⁾`. -/
theorem ofDigits_add_le_ofDigits {a a' : ℕ → Fin b} {n : ℕ} (h : ∀ i < n, a i ≤ a' i) :
    ofDigits a + ((a' n : ℝ) - a n - 1) * ((b : ℝ) ^ (n + 1))⁻¹ ≤ ofDigits a' := by
  have hsum : ∑ i ∈ Finset.range n, ofDigitsTerm a i ≤
      ∑ i ∈ Finset.range n, ofDigitsTerm a' i :=
    Finset.sum_le_sum fun i hi ↦ by
      unfold ofDigitsTerm
      gcongr
      exact h i (Finset.mem_range.mp hi)
  have h₁ := ofDigits_le_sum_ofDigitsTerm_add a (n + 1)
  have h₂ := sum_ofDigitsTerm_le_ofDigits a' (n + 1)
  rw [Finset.sum_range_succ] at h₁ h₂
  simp only [ofDigitsTerm] at h₁ h₂ hsum
  linarith

/-- *Lexicographic monotonicity*: if the digits of `a` are at most those of `a'` before position
`n` (for instance, if the two sequences agree there) and `a n < a' n`, then the value of `a` is
at most that of `a'`. -/
theorem ofDigits_le_ofDigits_of_lt {a a' : ℕ → Fin b} {n : ℕ} (h : ∀ i < n, a i ≤ a' i)
    (hn : a n < a' n) : ofDigits a ≤ ofDigits a' := by
  have hn' : (a n : ℝ) + 1 ≤ a' n := by exact_mod_cast Fin.lt_def.mp hn
  refine (le_add_of_nonneg_right ?_).trans (ofDigits_add_le_ofDigits h)
  exact mul_nonneg (by linarith) (by positivity)

/-- *Strict lexicographic monotonicity*: if the digits of `a` are at most those of `a'` before
position `n` (for instance, if the two sequences agree there) and `a n + 1 < a' n`, then the
value of `a` is strictly smaller than that of `a'`. -/
theorem ofDigits_lt_ofDigits_of_add_one_lt {a a' : ℕ → Fin b} {n : ℕ}
    (h : ∀ i < n, a i ≤ a' i) (hn : (a n : ℕ) + 1 < a' n) : ofDigits a < ofDigits a' := by
  have hb : 0 < b := Fin.pos (a 0)
  have hn' : (a n : ℝ) + 1 < a' n := by exact_mod_cast hn
  refine (lt_add_of_pos_right _ ?_).trans_le (ofDigits_add_le_ofDigits h)
  exact mul_pos (by linarith) (by positivity)

end Real

/-! ### Dyadic truncations of subsets of `ℕ` -/

namespace Set

/-- The `k`-bit binary numerator `∑_{j < k, j ∈ A} 2 ^ (k - 1 - j)` representing the first `k`
bits of `A : Set ℕ`. -/
noncomputable def dyadicNum (A : Set ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, A.indicator (fun j => 2 ^ (k - 1 - j)) j

/-- Characteristic equation for `Set.dyadicNum`. -/
theorem dyadicNum_def (A : Set ℕ) (k : ℕ) :
    A.dyadicNum k = ∑ j ∈ Finset.range k, A.indicator (fun j => 2 ^ (k - 1 - j)) j := (rfl)

/-- The `k`-th dyadic rational truncation `A.dyadicNum k / 2 ^ k` of `A : Set ℕ`. -/
noncomputable def dyadicApprox (A : Set ℕ) (k : ℕ) : ℚ :=
  (A.dyadicNum k : ℚ) / (2 ^ k : ℚ)

/-- Characteristic equation for `Set.dyadicApprox`. -/
theorem dyadicApprox_def (A : Set ℕ) (k : ℕ) :
    A.dyadicApprox k = (A.dyadicNum k : ℚ) / (2 ^ k : ℚ) := (rfl)

/-- Base case of `Set.dyadicNum`: the 0-bit dyadic numerator is `0`. -/
@[simp]
theorem dyadicNum_zero (A : Set ℕ) : A.dyadicNum 0 = 0 := by
  simp [dyadicNum]

/-- Recurrence for `Set.dyadicNum`: shifting left by one bit and adding `1` if `k ∈ A`. -/
@[simp]
theorem dyadicNum_succ (A : Set ℕ) (k : ℕ) :
    A.dyadicNum (k + 1) = 2 * A.dyadicNum k + A.indicator 1 k := by
  rw [dyadicNum, Finset.sum_range_succ, dyadicNum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < k := Finset.mem_range.1 hj
    by_cases hjA : j ∈ A
    · have hexp : k - j = (k - 1 - j) + 1 := by omega
      simp only [Set.indicator_of_mem hjA, Nat.add_sub_cancel]
      rw [hexp, pow_succ']
    · simp [hjA]
  · by_cases hkA : k ∈ A <;> simp [hkA]

/-- Base case of `Set.dyadicApprox`: the 0-th dyadic truncation is `0`. -/
@[simp]
theorem dyadicApprox_zero (A : Set ℕ) : A.dyadicApprox 0 = 0 := by
  simp [dyadicApprox]

/-- `A.dyadicApprox k` equals `∑ j < k, A.indicator (fun j => (1 / 2 : ℚ) ^ (j + 1)) j`. -/
theorem dyadicApprox_eq_sum (A : Set ℕ) (k : ℕ) :
    A.dyadicApprox k = ∑ j ∈ Finset.range k, A.indicator (fun j => (1 / 2 : ℚ) ^ (j + 1)) j := by
  rw [dyadicApprox, dyadicNum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjlt : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
  by_cases hjA : j ∈ A
  · simp only [Set.indicator_of_mem hjA, Nat.cast_pow, Nat.cast_ofNat]
    rw [show k - 1 - j = k - (j + 1) by omega, pow_sub₀ (2 : ℚ) two_ne_zero hjlt, one_div_pow]
    field_simp
  · simp [hjA]

/-- Every `k`-bit dyadic numerator is strictly less than `2 ^ k`. -/
theorem dyadicNum_lt_two_pow (A : Set ℕ) (k : ℕ) : A.dyadicNum k < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dyadicNum_succ, pow_succ']
    have hind : A.indicator 1 k ≤ 1 := by
      by_cases hk : k ∈ A <;> simp [hk]
    omega

/-- The dyadic truncations `A.dyadicApprox` satisfy the fast-Cauchy modulus
`|A.dyadicApprox k - A.dyadicApprox (k + i)| ≤ 2 ^ (-k)`. -/
theorem abs_dyadicApprox_sub_le (A : Set ℕ) (k i : ℕ) :
    |A.dyadicApprox k - A.dyadicApprox (k + i)| ≤ (1 / 2 : ℚ) ^ k := by
  rw [dyadicApprox_eq_sum, dyadicApprox_eq_sum]
  have hsub : Finset.range k ⊆ Finset.range (k + i) := Finset.range_mono (Nat.le_add_right k i)
  have hdiff :
      ∑ j ∈ Finset.range (k + i), A.indicator (fun j => (1 / 2 : ℚ) ^ (j + 1)) j -
        ∑ j ∈ Finset.range k, A.indicator (fun j => (1 / 2 : ℚ) ^ (j + 1)) j =
        ∑ j ∈ Finset.range (k + i) \ Finset.range k,
          A.indicator (fun j => (1 / 2 : ℚ) ^ (j + 1)) j :=
    (Finset.sum_sdiff_eq_sub hsub).symm
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range (k + i) \ Finset.range k,
      A.indicator (fun j => (1 / 2 : ℚ) ^ (j + 1)) j :=
    Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => by positivity) _
  have htail :
      ∑ j ∈ Finset.range (k + i) \ Finset.range k,
          A.indicator (fun j => (1 / 2 : ℚ) ^ (j + 1)) j ≤
        ∑ j ∈ Finset.range (k + i) \ Finset.range k, (1 / 2 : ℚ) ^ (j + 1) :=
    Finset.sum_le_sum fun j _ => Set.indicator_le_self' (fun _ _ => by positivity) j
  have hgeom :
      ∑ j ∈ Finset.range (k + i) \ Finset.range k, (1 / 2 : ℚ) ^ (j + 1) =
        (1 / 2 : ℚ) ^ k - (1 / 2 : ℚ) ^ (k + i) := by
    rw [Finset.sum_sdiff_eq_sub hsub, TauCeti.sum_range_half_pow_succ,
      TauCeti.sum_range_half_pow_succ]
    ring
  have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (k + i) := by positivity
  rw [abs_sub_comm, abs_of_nonneg (by rwa [hdiff]), hdiff]
  linarith [htail, hgeom, hpos]

/-- For any `A : Set ℕ`, the dyadic truncations `A.dyadicApprox k` approximate the binary
expansion `Real.ofDigits (A.indicator (1 : ℕ → Fin 2))` within `2 ^ (-k)`. -/
theorem abs_ofDigits_indicator_sub_dyadicApprox_le (A : Set ℕ) (k : ℕ) :
    |Real.ofDigits (A.indicator (1 : ℕ → Fin 2)) - (A.dyadicApprox k : ℝ)| ≤
      (1 / 2 : ℝ) ^ k := by
  have hcast : (A.dyadicApprox k : ℝ) =
      ∑ j ∈ Finset.range k, Real.ofDigitsTerm (A.indicator (1 : ℕ → Fin 2)) j := by
    rw [A.dyadicApprox_eq_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ A <;> simp [Real.ofDigitsTerm, hj]
  have hle := Real.sum_ofDigitsTerm_le_ofDigits (A.indicator (1 : ℕ → Fin 2)) k
  have hge := Real.ofDigits_le_sum_ofDigitsTerm_add (A.indicator (1 : ℕ → Fin 2)) k
  rw [← hcast] at hle hge
  rw [abs_of_nonneg (sub_nonneg.2 hle), sub_le_iff_le_add', one_div, inv_pow]
  simpa only [Nat.cast_ofNat] using hge

end Set
