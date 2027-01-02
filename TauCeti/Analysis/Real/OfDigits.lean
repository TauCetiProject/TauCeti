/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.OfDigits
import Mathlib.Algebra.BigOperators.Fin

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

## Main results

* `Real.ofDigits_const_zero`: the all-zero digit sequence has value `0`.
* `Real.sum_ofDigitsTerm_le_ofDigits`, `Real.ofDigits_le_sum_ofDigitsTerm_add`: the value of a
  digit sequence lies between its `n`-th partial sum and that partial sum plus `b⁻ⁿ`.
* `Real.prefixVal`, `Real.sum_ofDigitsTerm_eq_prefixVal_div_pow`:
  the `n`-th partial sum is the integer `Real.prefixVal a n` over `bⁿ`,
  where `0 ≤ Real.prefixVal a n < bⁿ`
  (`Real.prefixVal_nonneg`, `Real.prefixVal_lt_pow`).
* `Real.prefixVal_eq_prefixVal_iff`: two prefix values are equal exactly when the digits
  agree throughout the prefix.
* `Real.prefixVal_mul_inv_pow_le_ofDigits`, `Real.ofDigits_le_prefixVal_add_one_mul_inv_pow`: the
  value of a digit sequence lies in `[N b⁻ⁿ, (N + 1) b⁻ⁿ]` for `N = Real.prefixVal a n`.
* `Real.ofDigits_add_le_ofDigits`: quantitative lexicographic comparison of `Real.ofDigits`.
* `Real.ofDigits_le_ofDigits_of_lt`: lexicographic monotonicity of `Real.ofDigits`.
* `Real.ofDigits_lt_ofDigits_of_add_one_lt`: strict lexicographic monotonicity when the first
  differing digits are at least two apart.
* `Real.ofDigits_eq_sum_ofDigitsTerm`: a digit sequence vanishing from position `n` onward equals
  its `n`-th partial sum.
* `Real.ofDigits_eq_add_tail`: first-digit decomposition of `Real.ofDigits`.
* `Real.ofDigits_le_one_sub_inv_pow`: a digit sequence vanishing from position `n` onward has
  value at most `1 - b⁻ⁿ`.
* `Real.inv_pow_le_abs_ofDigits_sub`: distinct digit sequences vanishing from position `n` onward
  have values at distance at least `b⁻ⁿ`.
* `Nat.isCompact_ofDigits_support`: the set of reals with base-`b` digits supported on `S` is
  compact.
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

/-- The integer whose base-`b` digits are the first `n` digits of `a`, most significant first. -/
def prefixVal (a : ℕ → Fin b) (n : ℕ) : ℤ :=
  ((finFunctionFinEquiv (fun i : Fin n ↦ a i.rev)).val : ℤ)

/-- Two prefix values are equal exactly when the sequences agree at every index less than `n`. -/
theorem prefixVal_eq_prefixVal_iff {a a' : ℕ → Fin b} {n : ℕ} :
    prefixVal a n = prefixVal a' n ↔ ∀ i < n, a i = a' i := by
  constructor
  · intro h i hi
    have hfin : finFunctionFinEquiv (fun j : Fin n ↦ a j.rev) =
        finFunctionFinEquiv (fun j : Fin n ↦ a' j.rev) := Fin.ext (by
      unfold prefixVal at h
      exact_mod_cast h)
    simpa only [Fin.rev_rev] using
      congrFun (finFunctionFinEquiv.injective hfin) (Fin.rev ⟨i, hi⟩)
  · intro h
    have hrev : (fun j : Fin n ↦ a j.rev) = fun j : Fin n ↦ a' j.rev :=
      funext fun j ↦ h j.rev j.rev.isLt
    simp only [prefixVal, hrev]

/-- The empty prefix has value zero. -/
@[simp]
theorem prefixVal_zero (a : ℕ → Fin b) : prefixVal a 0 = 0 := by
  simp [prefixVal]

/-- Appending digit `a n` multiplies the prefix value by the base and adds that digit. -/
@[simp]
theorem prefixVal_succ (a : ℕ → Fin b) (n : ℕ) :
    prefixVal a (n + 1) = b * prefixVal a n + ((a n : ℕ) : ℤ) := by
  have h : (finFunctionFinEquiv (fun i : Fin (n + 1) ↦ a i.rev) : ℕ) =
      b * (finFunctionFinEquiv (fun i : Fin n ↦ a i.rev) : ℕ) + (a n : ℕ) := by
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply, Fin.sum_univ_succ,
      Finset.mul_sum, add_comm]
    simp [Fin.rev_succ, pow_succ', mul_left_comm]
  unfold prefixVal
  exact_mod_cast h

/-- The integer formed by the first `n` digits is nonnegative. -/
theorem prefixVal_nonneg (a : ℕ → Fin b) (n : ℕ) : 0 ≤ prefixVal a n :=
  Int.natCast_nonneg _

/-- The integer formed by the first `n` digits in base `b` is less than `b ^ n`. -/
theorem prefixVal_lt_pow (a : ℕ → Fin b) (n : ℕ) : prefixVal a n < (b : ℤ) ^ n := by
  unfold prefixVal
  exact_mod_cast (finFunctionFinEquiv (fun i : Fin n ↦ a i.rev)).isLt

/-- The `n`-th partial sum of a digit sequence is the integer `prefixVal a n` over `bⁿ`. -/
theorem sum_ofDigitsTerm_eq_prefixVal_div_pow (a : ℕ → Fin b) (n : ℕ) :
    ∑ j ∈ Finset.range n, ofDigitsTerm a j = (prefixVal a n : ℝ) / (b : ℝ) ^ n := by
  have hb : (b : ℝ) ≠ 0 := by
    have := (a 0).isLt
    exact_mod_cast (show b ≠ 0 by omega)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [ofDigitsTerm, prefixVal_succ]
    push_cast
    field_simp
    ring

/-- The value of a digit sequence is at least `prefixVal a n * b⁻ⁿ`. -/
theorem prefixVal_mul_inv_pow_le_ofDigits (a : ℕ → Fin b) (n : ℕ) :
    (prefixVal a n : ℝ) * ((b : ℝ) ^ n)⁻¹ ≤ ofDigits a := by
  rw [← div_eq_mul_inv, ← sum_ofDigitsTerm_eq_prefixVal_div_pow]
  exact sum_ofDigitsTerm_le_ofDigits a n

/-- The value of a digit sequence is at most `(prefixVal a n + 1) * b⁻ⁿ`. -/
theorem ofDigits_le_prefixVal_add_one_mul_inv_pow (a : ℕ → Fin b) (n : ℕ) :
    ofDigits a ≤ ((prefixVal a n : ℝ) + 1) * ((b : ℝ) ^ n)⁻¹ := by
  rw [add_mul, one_mul, ← div_eq_mul_inv, ← sum_ofDigitsTerm_eq_prefixVal_div_pow]
  exact ofDigits_le_sum_ofDigitsTerm_add a n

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

/-- A digit sequence whose digits vanish from position `n` onward equals its `n`-th partial sum. -/
theorem ofDigits_eq_sum_ofDigitsTerm {a : ℕ → Fin b} {n : ℕ}
    (ha : ∀ i ≥ n, (a i : ℕ) = 0) :
    ofDigits a = ∑ i ∈ Finset.range n, ofDigitsTerm a i := by
  rw [ofDigits_eq_sum_add_ofDigits a n]
  have hzero : ofDigits (fun i ↦ a (i + n)) = 0 := by
    simp [ofDigits, ofDigitsTerm, fun i ↦ ha (i + n) (Nat.le_add_left n i)]
  rw [hzero, mul_zero, add_zero]

/-- First-digit decomposition of `Real.ofDigits`. -/
theorem ofDigits_eq_add_tail (a : ℕ → Fin b) :
    ofDigits a = (a 0 : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * ofDigits (fun i ↦ a (i + 1)) := by
  simpa [ofDigitsTerm] using ofDigits_eq_sum_add_ofDigits a 1

/-- A digit sequence whose digits vanish from position `n` onward has value at most `1 - b⁻ⁿ`. -/
theorem ofDigits_le_one_sub_inv_pow {a : ℕ → Fin b} {n : ℕ}
    (ha : ∀ i ≥ n, (a i : ℕ) = 0) :
    ofDigits a ≤ 1 - ((b : ℝ) ^ n)⁻¹ := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.2 (Fin.pos (a 0))
  rw [ofDigits_eq_sum_ofDigitsTerm ha]
  calc ∑ i ∈ Finset.range n, ofDigitsTerm a i
      ≤ ∑ i ∈ Finset.range n, ((b : ℝ) - 1) * ((b : ℝ) ^ (i + 1))⁻¹ :=
        Finset.sum_le_sum fun _ _ ↦ ofDigitsTerm_le
    _ = ∑ i ∈ Finset.range n, (1 - (b : ℝ)⁻¹) * (b : ℝ)⁻¹ ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ', mul_inv, ← inv_pow, ← mul_assoc, sub_mul, one_mul, mul_inv_cancel₀ hb.ne']
    _ = (1 - (b : ℝ)⁻¹) * ∑ i ∈ Finset.range n, (b : ℝ)⁻¹ ^ i := (Finset.mul_sum ..).symm
    _ = 1 - ((b : ℝ) ^ n)⁻¹ := by rw [mul_neg_geom_sum, inv_pow]

/-- If `a 0 < a' 0` and the digits of `a` vanish from position `n + 1` onward, then
`ofDigits a + b⁻⁽ⁿ⁺¹⁾ ≤ ofDigits a'`. -/
private theorem ofDigits_add_inv_pow_le_of_lt_zero {a a' : ℕ → Fin b} {n : ℕ}
    (h0 : a 0 < a' 0) (ha : ∀ i ≥ n + 1, (a i : ℕ) = 0) :
    ofDigits a + ((b : ℝ) ^ (n + 1))⁻¹ ≤ ofDigits a' := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.2 (Fin.pos (a 0))
  have h0' : (a 0 : ℝ) + 1 ≤ a' 0 := by exact_mod_cast Fin.lt_def.1 h0
  have htail : ofDigits (fun i ↦ a (i + 1)) ≤ 1 - ((b : ℝ) ^ n)⁻¹ :=
    ofDigits_le_one_sub_inv_pow fun i hi ↦ ha (i + 1) (by omega)
  have hnonneg : 0 ≤ ofDigits (fun i ↦ a' (i + 1)) := ofDigits_nonneg _
  rw [ofDigits_eq_add_tail a, ofDigits_eq_add_tail a']
  calc (a 0 : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * ofDigits (fun i ↦ a (i + 1)) +
        ((b : ℝ) ^ (n + 1))⁻¹
      ≤ (a 0 : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * (1 - ((b : ℝ) ^ n)⁻¹) +
        ((b : ℝ) ^ (n + 1))⁻¹ := by gcongr
    _ = ((a 0 : ℝ) + 1) * (b : ℝ)⁻¹ := by
        rw [pow_succ']
        field_simp
        ring
    _ ≤ (a' 0 : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * ofDigits (fun i ↦ a' (i + 1)) := by
        nlinarith [inv_nonneg.2 hb.le]

/-- Two distinct digit sequences whose digits vanish from position `n` onward represent real
numbers at distance at least `b⁻ⁿ`. -/
theorem inv_pow_le_abs_ofDigits_sub {a a' : ℕ → Fin b} {n : ℕ}
    (ha : ∀ i ≥ n, (a i : ℕ) = 0) (ha' : ∀ i ≥ n, (a' i : ℕ) = 0) (hne : a ≠ a') :
    ((b : ℝ) ^ n)⁻¹ ≤ |ofDigits a - ofDigits a'| := by
  induction n generalizing a a' with
  | zero =>
    exfalso
    exact hne (funext fun i ↦ Fin.ext ((ha i (Nat.zero_le i)).trans (ha' i (Nat.zero_le i)).symm))
  | succ n ih =>
    have hb : (0 : ℝ) < b := Nat.cast_pos.2 (Fin.pos (a 0))
    by_cases h0 : a 0 = a' 0
    · have hne' : (fun i ↦ a (i + 1)) ≠ (fun i ↦ a' (i + 1)) := fun h ↦
        hne (funext fun i ↦ match i with | 0 => h0 | i + 1 => congrFun h i)
      have hstep := ih (fun i hi ↦ ha (i + 1) (by omega))
        (fun i hi ↦ ha' (i + 1) (by omega)) hne'
      rw [ofDigits_eq_add_tail a, ofDigits_eq_add_tail a', h0,
        add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hb)]
      calc ((b : ℝ) ^ (n + 1))⁻¹ = (b : ℝ)⁻¹ * ((b : ℝ) ^ n)⁻¹ := by
            rw [pow_succ', mul_inv]
        _ ≤ (b : ℝ)⁻¹ * |ofDigits (fun i ↦ a (i + 1)) - ofDigits (fun i ↦ a' (i + 1))| := by
            gcongr
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · rw [abs_sub_comm]
        exact (le_sub_iff_add_le'.2
          (ofDigits_add_inv_pow_le_of_lt_zero hlt ha)).trans (le_abs_self _)
      · exact (le_sub_iff_add_le'.2
          (ofDigits_add_inv_pow_le_of_lt_zero hgt ha')).trans (le_abs_self _)

/-- The set of real numbers in `[0, 1]` admitting a base-`b` expansion whose digits vanish
outside `S` is compact. -/
theorem _root_.Nat.isCompact_ofDigits_support (b : ℕ) (S : Set ℕ) :
    IsCompact (Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}) := by
  have hclosed : IsClosed (Sᶜ.pi fun _ ↦ {d : Fin b | (d : ℕ) = 0}) :=
    isClosed_set_pi fun _ _ ↦ isClosed_discrete _
  exact hclosed.isCompact.image continuous_ofDigits

end Real
