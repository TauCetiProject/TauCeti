/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Inverse words of the Gauss map and their matrices

The inverse branches of the Gauss map `x ↦ Int.fract x⁻¹` are the maps `y ↦ (a + y)⁻¹` with
`a ≥ 1`. For a finite word `w = [a₀, …, aₙ₋₁]` of natural numbers, the inverse word
`TauCeti.gaussInverseWord w` is their composite `v_{a₀} ∘ ⋯ ∘ v_{aₙ₋₁}`, in the order of the
word: the first letter is applied last. For a word of positive letters, the points `v_w y` with
`y` irrational in `(0, 1)` are exactly the irrational points of `(0, 1)` whose first `n`
continued-fraction digits are `w`; see `TauCeti.bijOn_gaussInverseWord`.

The word matrix `TauCeti.gaussWordMatrix w` is the ordered product of the matrices
`!![0, 1; 1, a]` over the letters `a` of `w`. Its determinant is `(-1) ^ n`, and for a word of
positive letters, `v_w` is the fractional linear map of this matrix on `[0, ∞)`. The bottom row
`(r, q)` of the matrix gives the denominator `r y + q` of this map. For a nonempty word of
positive letters, `1 ≤ r ≤ q`, so on `[0, 1]` this denominator lies between `q` and `2 q`; these
are the bounds behind the cylinder geometry in the metric theory of continued fractions.

## Main definitions

* `TauCeti.gaussInverseWord`: the composite `y ↦ (a₀ + (a₁ + ⋯ (aₙ₋₁ + y)⁻¹ ⋯)⁻¹)⁻¹`.
* `TauCeti.gaussWordMatrix`: the ordered product of the matrices `!![0, 1; 1, a]` over a word.

## Main statements

* `TauCeti.gaussInverseWord_append`: the inverse word of `u ++ w` is the composite of those of
  `u` and `w`.
* `TauCeti.mapsTo_gaussInverseWord_Ioo`: an inverse word of positive letters maps `(0, 1)` into
  itself.
* `TauCeti.gaussWordMatrix_append`: the word matrix of `u ++ w` is the product of those of `u`
  and `w`.
* `TauCeti.det_gaussWordMatrix`: the determinant of the word matrix of `w` is
  `(-1) ^ w.length`.
* `TauCeti.one_le_gaussWordMatrix_one_zero`, `TauCeti.gaussWordMatrix_one_zero_le_one_one`: for
  a word of positive letters, the bottom row `(r, q)` satisfies `r ≤ q`, and `1 ≤ r` when the
  word is nonempty.
* `TauCeti.fib_length_add_one_le_gaussWordMatrix_one_one`: for a word of positive letters of
  length `n`, the continuant `q` is at least the Fibonacci number `fib (n + 1)`.
* `TauCeti.gaussInverseWord_eq_div`: for a word of positive letters and `0 ≤ y`, the inverse word
  is the fractional linear map `y ↦ (W₀₀ y + W₀₁) / (W₁₀ y + W₁₁)` of its word matrix `W`.
* `TauCeti.gaussInverseWord_sub`: for a word of positive letters of length `n` and `x, y ≥ 0`,
  the exact difference `v_w x - v_w y = (-1) ^ n (x - y) / ((r x + q) (r y + q))`.

## References

* O. Sarig, *Introduction to the transfer operator method*, HMI/Bonn lecture notes (2020 file),
  Appendix A.2.
-/

public section

open Set Matrix

namespace TauCeti

/-! ### Inverse words -/

/-- The inverse word of the Gauss map: for `w = [a₀, …, aₙ₋₁]`, the composite
`v_{a₀} ∘ ⋯ ∘ v_{aₙ₋₁}` of the maps `v_a y = (a + y)⁻¹`. The empty word gives the identity. -/
noncomputable def gaussInverseWord (w : List ℕ) : ℝ → ℝ :=
  w.foldr (fun (a : ℕ) (f : ℝ → ℝ) (y : ℝ) => ((a : ℝ) + f y)⁻¹) id

/-- The empty word gives the identity map. -/
@[simp]
theorem gaussInverseWord_nil : gaussInverseWord [] = id := by
  rw [gaussInverseWord, List.foldr_nil]

/-- Prepending the letter `a` composes with `y ↦ (a + y)⁻¹`. -/
@[simp]
theorem gaussInverseWord_cons (a : ℕ) (w : List ℕ) (y : ℝ) :
    gaussInverseWord (a :: w) y = ((a : ℝ) + gaussInverseWord w y)⁻¹ := by
  rw [gaussInverseWord, List.foldr_cons, ← gaussInverseWord]

/-- The inverse word of a concatenation is the composite of the inverse words, in word order. -/
@[simp]
theorem gaussInverseWord_append (u w : List ℕ) :
    gaussInverseWord (u ++ w) = gaussInverseWord u ∘ gaussInverseWord w := by
  induction u with
  | nil => rw [List.nil_append, gaussInverseWord_nil, Function.id_comp]
  | cons a u ih =>
    ext y
    rw [List.cons_append, gaussInverseWord_cons, ih, Function.comp_apply, Function.comp_apply,
      gaussInverseWord_cons]

/-- Each inverse word is injective. -/
theorem gaussInverseWord_injective (w : List ℕ) : Function.Injective (gaussInverseWord w) := by
  induction w with
  | nil => simpa using Function.injective_id
  | cons a w ih =>
    intro y z h
    rw [gaussInverseWord_cons, gaussInverseWord_cons, inv_inj, add_right_inj] at h
    exact ih h

/-- An inverse word is nonnegative on `[0, ∞)`. -/
theorem gaussInverseWord_nonneg (w : List ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ gaussInverseWord w y := by
  cases w with
  | nil => simpa using hy
  | cons a w =>
    rw [gaussInverseWord_cons]
    exact inv_nonneg.2 (add_nonneg (Nat.cast_nonneg a) (gaussInverseWord_nonneg w hy))

/-- An inverse word of positive letters maps `[0, 1]` into itself. -/
theorem mapsTo_gaussInverseWord_Icc {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    MapsTo (gaussInverseWord w) (Icc 0 1) (Icc 0 1) := by
  intro y hy
  cases w with
  | nil => simpa using hy
  | cons a w =>
    have ha : 1 ≤ (a : ℝ) := Nat.one_le_cast.2 (hw a List.mem_cons_self)
    have hz := gaussInverseWord_nonneg w hy.1
    rw [gaussInverseWord_cons]
    exact ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

/-- An inverse word of positive letters maps `(0, 1)` into itself. -/
theorem mapsTo_gaussInverseWord_Ioo {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    MapsTo (gaussInverseWord w) (Ioo 0 1) (Ioo 0 1) := by
  induction w with
  | nil => simpa using mapsTo_id _
  | cons a w ih =>
    intro y hy
    have ha : 1 ≤ (a : ℝ) := Nat.one_le_cast.2 (hw a List.mem_cons_self)
    have hz := ih (fun b hb => hw b (List.mem_cons_of_mem a hb)) hy
    rw [gaussInverseWord_cons]
    exact ⟨inv_pos.2 (by linarith [hz.1]), inv_lt_one_of_one_lt₀ (by linarith [hz.1])⟩

/-! ### Word matrices -/

/-- The word matrix of `w = [a₀, …, aₙ₋₁]`: the ordered product of the matrices
`!![0, 1; 1, aᵢ]`. The empty word gives the identity matrix. -/
noncomputable def gaussWordMatrix (w : List ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (w.map fun a : ℕ => !![0, 1; 1, (a : ℝ)]).prod

/-- The empty word has the identity matrix. -/
@[simp]
theorem gaussWordMatrix_nil : gaussWordMatrix [] = 1 := by
  rw [gaussWordMatrix, List.map_nil, List.prod_nil]

/-- Prepending the letter `a` multiplies on the left by `!![0, 1; 1, a]`. -/
@[simp]
theorem gaussWordMatrix_cons (a : ℕ) (w : List ℕ) :
    gaussWordMatrix (a :: w) = !![0, 1; 1, (a : ℝ)] * gaussWordMatrix w := by
  rw [gaussWordMatrix, List.map_cons, List.prod_cons, ← gaussWordMatrix]

/-- The word matrix of a concatenation is the product of the word matrices. -/
@[simp]
theorem gaussWordMatrix_append (u w : List ℕ) :
    gaussWordMatrix (u ++ w) = gaussWordMatrix u * gaussWordMatrix w := by
  rw [gaussWordMatrix, List.map_append, List.prod_append, ← gaussWordMatrix, ← gaussWordMatrix]

/-- The word matrix of `a :: w`, entry by entry: its top row is the bottom row of the word
matrix of `w`. -/
theorem gaussWordMatrix_cons_eq (a : ℕ) (w : List ℕ) :
    gaussWordMatrix (a :: w) =
      !![gaussWordMatrix w 1 0, gaussWordMatrix w 1 1;
        gaussWordMatrix w 0 0 + a * gaussWordMatrix w 1 0,
        gaussWordMatrix w 0 1 + a * gaussWordMatrix w 1 1] := by
  rw [gaussWordMatrix_cons, eta_fin_two (gaussWordMatrix w), mul_fin_two]
  simp

/-- The top-left entry of the word matrix of `a :: w` is the bottom-left entry of that of `w`. -/
theorem gaussWordMatrix_cons_apply_zero_zero (a : ℕ) (w : List ℕ) :
    gaussWordMatrix (a :: w) 0 0 = gaussWordMatrix w 1 0 := by
  rw [gaussWordMatrix_cons_eq]; rfl

/-- The top-right entry of the word matrix of `a :: w` is the bottom-right entry of that
of `w`. -/
theorem gaussWordMatrix_cons_apply_zero_one (a : ℕ) (w : List ℕ) :
    gaussWordMatrix (a :: w) 0 1 = gaussWordMatrix w 1 1 := by
  rw [gaussWordMatrix_cons_eq]; rfl

/-- The bottom-left entry of the word matrix of `a :: w`. -/
theorem gaussWordMatrix_cons_apply_one_zero (a : ℕ) (w : List ℕ) :
    gaussWordMatrix (a :: w) 1 0 = gaussWordMatrix w 0 0 + a * gaussWordMatrix w 1 0 := by
  rw [gaussWordMatrix_cons_eq]; rfl

/-- The bottom-right entry of the word matrix of `a :: w`. -/
theorem gaussWordMatrix_cons_apply_one_one (a : ℕ) (w : List ℕ) :
    gaussWordMatrix (a :: w) 1 1 = gaussWordMatrix w 0 1 + a * gaussWordMatrix w 1 1 := by
  rw [gaussWordMatrix_cons_eq]; rfl

/-- The determinant of the word matrix of `w` is `(-1) ^ w.length`. -/
@[simp]
theorem det_gaussWordMatrix (w : List ℕ) : (gaussWordMatrix w).det = (-1) ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [gaussWordMatrix_cons, det_mul, det_fin_two_of, ih, List.length_cons, pow_succ']
    ring

/-- The entries of a word matrix are nonnegative. -/
theorem gaussWordMatrix_nonneg (w : List ℕ) (i j : Fin 2) : 0 ≤ gaussWordMatrix w i j := by
  induction w generalizing i j with
  | nil => rw [gaussWordMatrix_nil, Matrix.one_apply]; split_ifs <;> norm_num
  | cons a w ih =>
    rw [gaussWordMatrix_cons, Matrix.mul_apply]
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (ih k j)
    fin_cases i <;> fin_cases k <;> simp

/-- For a nonempty word of positive letters, both rows of the word matrix are increasing and the
bottom row starts at `1` or more. -/
private theorem gaussWordMatrix_rows {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) (hne : w ≠ []) :
    gaussWordMatrix w 0 0 ≤ gaussWordMatrix w 0 1 ∧ 1 ≤ gaussWordMatrix w 1 0 ∧
      gaussWordMatrix w 1 0 ≤ gaussWordMatrix w 1 1 := by
  induction w with
  | nil => exact absurd rfl hne
  | cons a w ih =>
    have ha : 1 ≤ (a : ℝ) := Nat.one_le_cast.2 (hw a List.mem_cons_self)
    have h00 := gaussWordMatrix_nonneg w 0 0
    have h10 := gaussWordMatrix_nonneg w 1 0
    rw [gaussWordMatrix_cons_apply_zero_zero, gaussWordMatrix_cons_apply_zero_one,
      gaussWordMatrix_cons_apply_one_zero, gaussWordMatrix_cons_apply_one_one]
    rcases eq_or_ne w [] with rfl | hw'
    · simp [ha]
    · obtain ⟨h0, h1, h2⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem a hb)) hw'
      refine ⟨h2, ?_, ?_⟩
      · nlinarith
      · nlinarith

/-- For a nonempty word of positive letters, the bottom-left entry `r` of the word matrix is at
least `1`. -/
theorem one_le_gaussWordMatrix_one_zero {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) (hne : w ≠ []) :
    1 ≤ gaussWordMatrix w 1 0 :=
  (gaussWordMatrix_rows hw hne).2.1

/-- For a word of positive letters, the bottom-left entry `r` of the word matrix is at most the
bottom-right entry `q`. -/
theorem gaussWordMatrix_one_zero_le_one_one {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    gaussWordMatrix w 1 0 ≤ gaussWordMatrix w 1 1 := by
  rcases eq_or_ne w [] with rfl | hne
  · simp
  · exact (gaussWordMatrix_rows hw hne).2.2

/-- For a word of positive letters, the bottom-right entry `q` of the word matrix is at
least `1`. -/
theorem one_le_gaussWordMatrix_one_one {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    1 ≤ gaussWordMatrix w 1 1 := by
  rcases eq_or_ne w [] with rfl | hne
  · simp
  · exact (one_le_gaussWordMatrix_one_zero hw hne).trans (gaussWordMatrix_one_zero_le_one_one hw)

/-- The two entries of the right column of the word matrix of a word of positive letters of
length `n` are at least `fib n` and `fib (n + 1)`. -/
private theorem fib_le_gaussWordMatrix_right {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    (Nat.fib w.length : ℝ) ≤ gaussWordMatrix w 0 1 ∧
      (Nat.fib (w.length + 1) : ℝ) ≤ gaussWordMatrix w 1 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha : 1 ≤ (a : ℝ) := Nat.one_le_cast.2 (hw a List.mem_cons_self)
    obtain ⟨h₀, h₁⟩ := ih fun b hb => hw b (List.mem_cons_of_mem a hb)
    rw [gaussWordMatrix_cons_apply_zero_one, gaussWordMatrix_cons_apply_one_one, List.length_cons,
      Nat.fib_add_two, Nat.cast_add]
    exact ⟨h₁, by nlinarith [gaussWordMatrix_nonneg w 1 1]⟩

/-- **Fibonacci lower bound for continuants.** For a word of positive letters of length `n`, the
bottom-right entry `q` of the word matrix is at least `fib (n + 1)`. -/
theorem fib_length_add_one_le_gaussWordMatrix_one_one {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    (Nat.fib (w.length + 1) : ℝ) ≤ gaussWordMatrix w 1 1 :=
  (fib_le_gaussWordMatrix_right hw).2

/-- For a word of positive letters and `0 ≤ y`, the denominator `r y + q` of the bottom row of
the word matrix is positive. -/
theorem gaussWordMatrix_one_zero_mul_add_one_one_pos {w : List ℕ} (hw : ∀ a ∈ w, 0 < a)
    {y : ℝ} (hy : 0 ≤ y) : 0 < gaussWordMatrix w 1 0 * y + gaussWordMatrix w 1 1 := by
  have := gaussWordMatrix_nonneg w 1 0
  have := one_le_gaussWordMatrix_one_one hw
  positivity

/-- **Möbius formula for inverse words.** For a word of positive letters and `0 ≤ y`, the inverse
word is the fractional linear map of the word matrix `W`:
`v_w y = (W₀₀ y + W₀₁) / (W₁₀ y + W₁₁)`. -/
theorem gaussInverseWord_eq_div {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {y : ℝ} (hy : 0 ≤ y) :
    gaussInverseWord w y = (gaussWordMatrix w 0 0 * y + gaussWordMatrix w 0 1) /
      (gaussWordMatrix w 1 0 * y + gaussWordMatrix w 1 1) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hw' : ∀ b ∈ w, 0 < b := fun b hb => hw b (List.mem_cons_of_mem a hb)
    have hd := gaussWordMatrix_one_zero_mul_add_one_one_pos hw' hy
    rw [gaussWordMatrix_cons_apply_zero_zero, gaussWordMatrix_cons_apply_zero_one,
      gaussWordMatrix_cons_apply_one_zero, gaussWordMatrix_cons_apply_one_one,
      gaussInverseWord_cons, ih hw', add_div' _ _ _ hd.ne', inv_div]
    congr 1
    ring

/-- **Difference of an inverse word.** For a word of positive letters and `x, y ≥ 0`,
`v_w x - v_w y = (-1) ^ n (x - y) / ((r x + q) (r y + q))`, where `n = w.length` and `(r, q)` is
the bottom row of the word matrix. -/
theorem gaussInverseWord_sub {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    gaussInverseWord w x - gaussInverseWord w y =
      (-1) ^ w.length * (x - y) / ((gaussWordMatrix w 1 0 * x + gaussWordMatrix w 1 1) *
        (gaussWordMatrix w 1 0 * y + gaussWordMatrix w 1 1)) := by
  have hdet : gaussWordMatrix w 0 0 * gaussWordMatrix w 1 1 -
      gaussWordMatrix w 0 1 * gaussWordMatrix w 1 0 = (-1) ^ w.length := by
    rw [← Matrix.det_fin_two, det_gaussWordMatrix]
  rw [gaussInverseWord_eq_div hw hx, gaussInverseWord_eq_div hw hy,
    div_sub_div _ _ (gaussWordMatrix_one_zero_mul_add_one_one_pos hw hx).ne'
      (gaussWordMatrix_one_zero_mul_add_one_one_pos hw hy).ne', ← hdet]
  congr 1
  ring

/-! ### Examples -/

example (y : ℝ) : gaussInverseWord [] y = y := by simp

example : gaussInverseWord [1, 2] 0 = 2 / 3 := by norm_num

example : gaussInverseWord [1, 2] 1 = 3 / 4 := by norm_num

/-- Word order is composition order: `v_[2, 1] 0 = 1 / 3`, not `2 / 3`. -/
example : gaussInverseWord [2, 1] 0 = 1 / 3 := by norm_num

example : gaussWordMatrix [3] = !![0, 1; 1, 3] := by
  simp

example : gaussWordMatrix [1, 2] = !![1, 2; 1, 3] := by
  rw [gaussWordMatrix_cons_eq, gaussWordMatrix_cons_eq]
  norm_num

example : gaussWordMatrix [2, 1] = !![1, 1; 2, 3] := by
  rw [gaussWordMatrix_cons_eq, gaussWordMatrix_cons_eq]
  norm_num

end TauCeti
