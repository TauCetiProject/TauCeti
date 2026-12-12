/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.List.OfFn
import TauCeti.Probability.Process.Occupation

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

* `TauCeti.NormalDigits.fract_pow_mul_mem_cylinder_iff`: for `x ∈ [0,1)`, a word occurs at offset
  `j` precisely when the fractional part of `b^j * x` belongs to the word's cylinder. The same
  test works on any nonnegative lift. The orbit-cylinder correspondence follows Glasscock,
  Merriman, Robertson and Smyth, Lesson 1, using Mathlib's floor-based `Real.digits`.
* `Real.ofDigits_const_zero`: the all-zero digit sequence has value `0`.
* `Real.sum_ofDigitsTerm_le_ofDigits`, `Real.ofDigits_le_sum_ofDigitsTerm_add`: the value of a
  digit sequence lies between its `n`-th partial sum and that partial sum plus `b⁻ⁿ`.
* `Real.ofDigits_add_le_ofDigits`: quantitative lexicographic comparison of `Real.ofDigits`.
* `Real.ofDigits_le_ofDigits_of_lt`: lexicographic monotonicity of `Real.ofDigits`.
* `Real.ofDigits_lt_ofDigits_of_add_one_lt`: strict lexicographic monotonicity when the first
  differing digits are at least two apart.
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

/-- A canonical digit is the base residue of the natural-number floor of `x * b^(i+1)`. -/
theorem val_digits (x : ℝ) (b i : ℕ) [NeZero b] :
    (digits x b i).val = ⌊x * (b : ℝ) ^ (i + 1)⌋₊ % b := rfl

open Set

variable [NeZero b]

/-- On the half-open unit interval the first digit equals the integer floor of `b * x`. -/
theorem digits_zero_eq_iff_floor_eq (w : Fin b) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Real.digits x b 0 = w ↔ ⌊(b : ℝ) * x⌋ = w.val := by
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hy : 0 ≤ (b : ℝ) * x := mul_nonneg hb.le hx.1
  have hl : ⌊(b : ℝ) * x⌋₊ < b := (Nat.floor_lt hy).mpr (by simpa using
    (mul_lt_mul_of_pos_left hx.2 hb))
  rw [← Int.natCast_floor_eq_floor hy, Int.natCast_inj, Fin.ext_iff]
  rw [val_digits, zero_add, pow_one, mul_comm, Nat.mod_eq_of_lt hl]

end Real

namespace TauCeti.NormalDigits

open Set Filter Topology

/-- For nonnegative `x`, taking the fractional part after multiplication by a base power
drops that many canonical digits, including for terminating expansions. -/
theorem digits_fract_pow_mul {b : ℕ} [NeZero b] {x : ℝ} (hx : 0 ≤ x) (j i : ℕ) :
    Real.digits (Int.fract ((b : ℝ) ^ j * x)) b i = Real.digits x b (j + i) := by
  let y := (b : ℝ) ^ j * x
  have hy : 0 ≤ y := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hx
  have hsplit : Int.fract y + (⌊y⌋₊ : ℝ) = y := by
    rw [natCast_floor_eq_intCast_floor hy, add_comm, Int.floor_add_fract]
  have he : x * (b : ℝ) ^ (j + i + 1) =
      Int.fract y * (b : ℝ) ^ (i + 1) + ((⌊y⌋₊ * b ^ (i + 1) : ℕ) : ℝ) := by
    push_cast
    rw [← add_mul, hsplit, Nat.add_assoc, pow_add]
    dsimp [y]
    ring
  apply Fin.ext
  rw [Real.val_digits, Real.val_digits, he,
    Nat.floor_add_natCast (mul_nonneg (Int.fract_nonneg _) (by positivity))]
  simp [y, pow_succ, ← Nat.mul_assoc]


/-- Canonical digits vanish from position `j` if scaling by `b^j` gives a natural. -/
theorem _root_.Real.digits_eq_zero_of_terminating {b : ℕ} [NeZero b] {x : ℝ} {a j : ℕ}
    (h : x * (b : ℝ) ^ j = a) {i : ℕ} (hi : j ≤ i) : Real.digits x b i = 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hp : (0 : ℝ) < (b : ℝ) ^ j := pow_pos (by exact_mod_cast NeZero.pos b) _
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_left (by rw [h]; positivity) hp
  rw [← digits_fract_pow_mul hx j l, mul_comm, h, Int.fract_natCast]
  apply Fin.ext
  simp [Real.val_digits]

/-- Each nonzero digit has limiting frequency zero in a terminating expansion. -/
theorem tendsto_digit_frequency_zero_of_terminating {b : ℕ} [NeZero b] {x : ℝ} {a j : ℕ}
    (h : x * (b : ℝ) ^ j = a) {d : Fin b} (hd : d.val ≠ 0) :
    Tendsto (fun n : ℕ ↦ (((Finset.range n).filter (fun i ↦ Real.digits x b i = d)).card : ℝ) / n)
      atTop (𝓝 0) := by
  have hz (n : ℕ) : visitCount ((Probability.shift (Fin b))^[j] (Real.digits x b)) d n = 0 := by
    apply visitCount_eq_zero_of_forall_ne
    intro i _ he
    rw [Probability.shift_iterate_apply] at he
    exact hd (he ▸ congrArg Fin.val (Real.digits_eq_zero_of_terminating h (Nat.le_add_left j i)))
  have ht := (Probability.tendsto_visitCount_shift_iterate_div_iff (Real.digits x b) d j 0).mp
    (by simp [hz])
  simpa only [visitCount_eq_count, Nat.count_eq_card_filter_range] using ht

variable {b k : ℕ}

private def wordCode (w : Fin k → Fin b) : ℕ :=
  Nat.ofDigits b (List.ofFn fun i ↦ (w i).val).reverse

private theorem digits_lt_base (w : Fin k → Fin b) :
    ∀ a ∈ (List.ofFn fun i ↦ (w i).val).reverse, a < b := by
  simpa only [List.mem_reverse, List.forall_mem_ofFn_iff] using fun i ↦ (w i).isLt

/-- Left endpoint, obtained by normalizing the integer represented by the finite digit word. -/
noncomputable def left (w : Fin k → Fin b) : ℝ :=
  (wordCode w : ℝ) / (b : ℝ) ^ k

/-- `Nat.ofDigits` reads the least significant digit first, so the word is reversed. -/
theorem left_eq_ofDigits (w : Fin k → Fin b) :
    left w = ((Nat.ofDigits b (List.ofFn fun i ↦ (w i).val).reverse : ℕ) : ℝ) / (b : ℝ) ^ k := by
  rw [left, wordCode]

@[simp] theorem left_zero (w : Fin 0 → Fin b) : left w = 0 := by
  simp [left, wordCode]

@[simp] theorem left_succ (w : Fin (k + 1) → Fin b) :
    left w = ((w 0).val + left (fun i : Fin k ↦ w i.succ)) / (b : ℝ) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Fin.pos (w 0)
  simp only [left, wordCode, List.ofFn_succ, Nat.ofDigits_reverse_cons, List.length_ofFn,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp [hb.ne']
  ring

/-- The left endpoint as the finite sum of its positional digit contributions. -/
theorem left_eq_sum (w : Fin k → Fin b) :
    left w = ∑ i : Fin k, ((w i).val : ℝ) / (b : ℝ) ^ (i.val + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [left_succ, ih, Fin.sum_univ_succ, add_div, Finset.sum_div]
    simp only [Fin.val_zero, zero_add, pow_one, add_right_inj]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_div]
    simp only [Fin.val_succ, pow_succ (b : ℝ) (i.val + 1)]

/-- The left endpoint is nonnegative and the right endpoint is at most one, even for an
empty word in base zero. -/
theorem left_nonneg_and_left_add_inv_pow_le_one (w : Fin k → Fin b) :
    0 ≤ left w ∧ left w + ((b : ℝ) ^ k)⁻¹ ≤ 1 := by
  cases k with
  | zero => simp
  | succ k =>
    have hb := Fin.pos (w 0)
    by_cases h : b = 1
    · subst b
      simp [left_eq_sum, Fin.eq_zero]
    · have hcode : wordCode w < b ^ (k + 1) := by
        simpa [wordCode] using Nat.ofDigits_lt_base_pow_length (by omega : 1 < b) (digits_lt_base w)
      have hd : (0 : ℝ) < (b : ℝ) ^ (k + 1) := by positivity
      refine ⟨div_nonneg (Nat.cast_nonneg _) hd.le, ?_⟩
      rw [left, ← one_div, ← add_div, div_le_iff₀ hd, one_mul]
      exact_mod_cast Nat.succ_le_of_lt hcode

/-- The half-open interval corresponding to a finite digit word. -/
noncomputable def cylinder (w : Fin k → Fin b) : Set ℝ := Ico (left w) (left w + ((b : ℝ) ^ k)⁻¹)

theorem cylinder_def (w : Fin k → Fin b) :
    cylinder w = Ico (left w) (left w + ((b : ℝ) ^ k)⁻¹) := by rw [cylinder]

@[simp] theorem mem_cylinder_iff {x : ℝ} {w : Fin k → Fin b} :
    x ∈ cylinder w ↔ left w ≤ x ∧ x < left w + ((b : ℝ) ^ k)⁻¹ := Iff.rfl

theorem cylinder_subset_Ico (w : Fin k → Fin b) : cylinder w ⊆ Ico 0 1 :=
  Ico_subset_Ico (left_nonneg_and_left_add_inv_pow_le_one w).1
    (left_nonneg_and_left_add_inv_pow_le_one w).2

/-- For `x ∈ [0,1)`, its first digits match the word exactly when `x` lies in the word's
half-open cylinder. -/
theorem forall_digits_eq_iff_mem_Ico [NeZero b] (w : Fin k → Fin b) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) :
    (∀ i, Real.digits x b i.val = w i) ↔ x ∈ cylinder w := by
  let v : Fin k → Fin b := fun i ↦ Real.digits x b i.val
  have hb := NeZero.pos b
  have hd : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  have hv : wordCode v = ⌊(b : ℝ) ^ k * x⌋₊ := by
    have hc := Real.ofDigits_digits_sum_eq hx (b := b) k
    rw [← Fin.sum_univ_eq_sum_range] at hc
    have he : (b : ℝ) ^ k * left v = (⌊(b : ℝ) ^ k * x⌋₊ : ℝ) := by
      simpa only [left_eq_sum, v, Real.ofDigitsTerm, div_eq_mul_inv] using hc
    rw [left, mul_div_cancel₀ _ hd.ne'] at he
    exact_mod_cast he
  have hmem : x ∈ cylinder w ↔ ⌊(b : ℝ) ^ k * x⌋₊ = wordCode w := by
    rw [mem_cylinder_iff, left, ← one_div, ← add_div, div_le_iff₀ hd, lt_div_iff₀ hd,
      Nat.floor_eq_iff (mul_nonneg hd.le hx.1), mul_comm x]
  rw [hmem, ← hv]
  change (∀ i, v i = w i) ↔ wordCode v = wordCode w
  constructor
  · intro h
    rw [funext h]
  · intro h i
    by_cases hb1 : b = 1
    · subst b
      exact Subsingleton.elim _ _
    have hl := Nat.ofDigits_inj_of_len_eq (by omega : 1 < b) (by simp)
      (digits_lt_base v) (digits_lt_base w) h
    have hf := List.ofFn_injective (List.reverse_injective hl)
    exact Fin.ext (congrFun hf i)

/-- For a nonnegative lift `x`, in particular for `x ∈ [0,1)`, the word occurs at offset `j`
exactly when the fractional part of `b^j * x` belongs to its cylinder. -/
theorem fract_pow_mul_mem_cylinder_iff [NeZero b] {x : ℝ} (hx : 0 ≤ x)
    (w : Fin k → Fin b) (j : ℕ) :
    Int.fract ((b : ℝ) ^ j * x) ∈ cylinder w ↔ ∀ i, Real.digits x b (j + i.val) = w i := by
  rw [← forall_digits_eq_iff_mem_Ico w ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]
  simp_rw [digits_fract_pow_mul hx]

end TauCeti.NormalDigits
