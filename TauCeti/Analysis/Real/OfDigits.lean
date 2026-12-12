/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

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

* `TauCeti.NormalDigits.mem_cylinder`: a shifted word occurs precisely on its half-open cylinder.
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

end Real

namespace TauCeti.NormalDigits

open Set MeasureTheory

/-- The canonical digit is the base-`b` residue of the scaled floor. -/
theorem digits_val (x : ℝ) (b i : ℕ) [NeZero b] :
    (Real.digits x b i).val = ⌊x * (b : ℝ) ^ (i + 1)⌋₊ % b := (rfl)

section

/-- Taking the fractional part after multiplication by a base power drops that many
canonical digits, including for terminating expansions. -/
theorem shift {b : ℕ} [NeZero b] {x : ℝ} (hx : 0 ≤ x) (j i : ℕ) :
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
  rw [digits_val, digits_val, he,
    Nat.floor_add_natCast (mul_nonneg (Int.fract_nonneg _) (by positivity))]
  simp [y, pow_succ, ← Nat.mul_assoc]

end

section

variable {b k : ℕ} [NeZero b]

/-- Left endpoint of the word interval, evaluating positional notation from right to left. -/
noncomputable def left : {n : ℕ} → (Fin n → Fin b) → ℝ
  | 0, _ => 0
  | n + 1, w => ((w 0).val + left (n := n) (fun i ↦ w i.succ)) / (b : ℝ)

omit [NeZero b] in
@[simp] theorem left_zero (w : Fin 0 → Fin b) : left w = 0 := (rfl)

omit [NeZero b] in
@[simp] theorem left_succ (w : Fin (k + 1) → Fin b) :
    left w = ((w 0).val + left (fun i : Fin k ↦ w i.succ)) / (b : ℝ) := (rfl)

/-- The left endpoint is nonnegative and the right endpoint is at most one. -/
theorem endpoints (w : Fin k → Fin b) :
    0 ≤ left w ∧ left w + ((b : ℝ) ^ k)⁻¹ ≤ 1 := by
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  induction k with
  | zero => simp [left]
  | succ k ih =>
    obtain ⟨hl, hu⟩ := ih (fun i ↦ w i.succ)
    have hw : ((w 0).val : ℝ) + 1 ≤ b := by exact_mod_cast (w 0).isLt
    rw [left]
    refine ⟨by positivity, ?_⟩
    rw [pow_succ, mul_inv, ← div_eq_mul_inv, ← add_div, div_le_iff₀ hb]
    linarith

private theorem first (w : Fin b) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Real.digits x b 0 = w ↔ ⌊(b : ℝ) * x⌋ = w.val := by
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hy : 0 ≤ (b : ℝ) * x := mul_nonneg hb.le hx.1
  have hl : ⌊(b : ℝ) * x⌋₊ < b := (Nat.floor_lt hy).mpr (by simpa using
    (mul_lt_mul_of_pos_left hx.2 hb))
  rw [← Int.natCast_floor_eq_floor hy, Int.natCast_inj, Fin.ext_iff]
  rw [digits_val, zero_add, pow_one, mul_comm, Nat.mod_eq_of_lt hl]

/-- The first digits specify a half-open interval, including its terminating left endpoint. -/
theorem initial_block (w : Fin k → Fin b) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (∀ i, Real.digits x b i.val = w i) ↔ x ∈ Ico (left w) (left w + ((b : ℝ) ^ k)⁻¹) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  induction k generalizing x with
  | zero => simp [left, hx]
  | succ k ih =>
    let v : Fin k → Fin b := fun i ↦ w i.succ
    have hh := ih v (x := Int.fract ((b : ℝ) * x)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hs (i : Fin k) : Real.digits x b i.succ.val =
        Real.digits (Int.fract ((b : ℝ) * x)) b i.val := by
      simpa [Nat.add_comm] using (shift hx.1 1 i.val).symm
    rw [Fin.forall_fin_succ, Fin.val_zero, first _ hx]
    simp_rw [hs]
    -- Identify the successor-indexed digits with the tail word in the induction hypothesis.
    change (_ ∧ ∀ i : Fin k, Real.digits (Int.fract ((b : ℝ) * x)) b i.val = v i) ↔ _
    simp only [hh]
    rw [left, pow_succ, mul_inv, ← div_eq_mul_inv, ← add_div, mem_Ico,
      mem_Ico, div_le_iff₀ hb, lt_div_iff₀ hb]
    -- Express the scaled endpoints with that same tail word.
    change _ ↔
      (↑(w 0).val + left v ≤ x * b ∧ x * b < ↑(w 0).val + left v + ((b : ℝ) ^ k)⁻¹)
    rw [mul_comm x]
    obtain ⟨hl, hu⟩ := endpoints v
    constructor
    · rintro ⟨he, h₁, h₂⟩
      rw [Int.fract, he, Int.cast_natCast] at h₁ h₂
      constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      have he : ⌊(b : ℝ) * x⌋ = (w 0).val := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        constructor <;> linarith
      refine ⟨he, ?_⟩
      rw [Int.fract, he, Int.cast_natCast]
      constructor <;> linarith

/-- The half-open interval corresponding to a finite digit word. -/
noncomputable def cylinder (w : Fin k → Fin b) : Set ℝ := Ico (left w) (left w + ((b : ℝ) ^ k)⁻¹)

omit [NeZero b] in
@[simp] theorem mem_cylinder_iff {x : ℝ} {w : Fin k → Fin b} :
    x ∈ cylinder w ↔ left w ≤ x ∧ x < left w + ((b : ℝ) ^ k)⁻¹ := Iff.rfl

omit [NeZero b] in
theorem measurableSet_cylinder (w : Fin k → Fin b) : MeasurableSet (cylinder w) :=
  measurableSet_Ico

theorem cylinder_subset_Ico (w : Fin k → Fin b) : cylinder w ⊆ Ico 0 1 :=
  Ico_subset_Ico (endpoints w).1 (endpoints w).2

omit [NeZero b] in
/-- The cylinder length is the reciprocal of the base raised to the word length. -/
theorem cylinder_volume (w : Fin k → Fin b) : volume.real (cylinder w) = ((b : ℝ) ^ k)⁻¹ := by
  rw [cylinder, Real.volume_real_Ico_of_le (by simp)]
  abel

/-- Membership of the fractional part detects a digit block at an arbitrary offset. -/
theorem mem_cylinder {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (w : Fin k → Fin b) (j : ℕ) :
    Int.fract ((b : ℝ) ^ j * x) ∈ cylinder w ↔ ∀ i, Real.digits x b (j + i.val) = w i := by
  rw [cylinder, ← initial_block w ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]
  simp_rw [shift hx.1]

end

end TauCeti.NormalDigits
