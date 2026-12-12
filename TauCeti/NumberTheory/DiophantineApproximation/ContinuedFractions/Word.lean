/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered continued-fraction words

For a finite list of digits, multiply the matrices `!![0, 1; 1, a]` from left to right.
The resulting fractional linear map composes the inverse branches `y ↦ 1 / (a + y)`,
with the first digit acting last. Digits here are literal partial denominators, starting
at one. The empty word acts as the identity.

* `TauCeti.Gauss.wordMatrix_contsAux` identifies the two columns with adjacent native
  continuants, without assumptions on the rest of the stream.
* `TauCeti.Gauss.diam_image_inverseWord` gives the exact closed interval diameter.
* `TauCeti.Gauss.hasDerivWithinAt_inverseWord` includes the sign and both endpoints.
* `TauCeti.Gauss.inverseWord_deriv_distortion` and
  `TauCeti.Gauss.inverseWord_log_deriv_distortion` give bounds independent of word length.

## References

* O. Sarig, *Introduction to the transfer operator method*, Appendix A.2 and Exercise 2.5.
-/

public section

open Matrix Set GenContFract

namespace TauCeti.Gauss

/-- Product of the continued-fraction digit matrices in reading order. -/
@[expose] noncomputable def wordMatrix (w : List ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (w.map fun a ↦ (!![0, 1; 1, (a : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ)).prod

/-- The empty word has identity matrix. -/
@[simp] theorem wordMatrix_nil : wordMatrix [] = 1 := rfl

/-- Prepending a digit multiplies the matrix on the left. -/
@[simp] theorem wordMatrix_cons (a : ℕ) (w : List ℕ) :
    wordMatrix (a :: w) = !![0, 1; 1, (a : ℝ)] * wordMatrix w := rfl

/-- Concatenation of words corresponds to multiplication in reading order. -/
theorem wordMatrix_append (u v : List ℕ) :
    wordMatrix (u ++ v) = wordMatrix u * wordMatrix v := by
  simp [wordMatrix, List.prod_append]

/-- Each digit reverses orientation. -/
theorem wordMatrix_det (w : List ℕ) : (wordMatrix w).det = (-1 : ℝ) ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [wordMatrix_cons, Matrix.det_mul, Matrix.det_fin_two_of, ih]
    simp [pow_succ']

/-- Every entry is nonnegative, even if the word contains zero. -/
theorem wordMatrix_nonneg (w : List ℕ) (i j : Fin 2) : 0 ≤ wordMatrix w i j := by
  induction w generalizing i j with
  | nil =>
    fin_cases i <;> fin_cases j <;> simp
  | cons a w ih =>
    rw [wordMatrix_cons, Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg _ (ih k j)
    fin_cases i <;> fin_cases k <;> simp

private theorem fib_le_last_column {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    (Nat.fib w.length : ℝ) ≤ wordMatrix w 0 1 ∧
      (Nat.fib (w.length + 1) : ℝ) ≤ wordMatrix w 1 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨hu, hv⟩ := ih (fun b hb ↦ hw b (List.mem_cons_of_mem _ hb))
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast hw a List.mem_cons_self
    have hav : wordMatrix w 1 1 ≤ (a : ℝ) * wordMatrix w 1 1 := by
      simpa using mul_le_mul_of_nonneg_right ha (wordMatrix_nonneg w 1 1)
    constructor
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hv
    · change (Nat.fib (w.length + 2) : ℝ) ≤ wordMatrix (a :: w) 1 1
      rw [Nat.fib_add_two, Nat.cast_add]
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        add_le_add hu (hv.trans hav)

/-- The final denominator of a positive word grows at least as fast as Fibonacci numbers. -/
theorem fib_le_wordMatrix {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    (Nat.fib (w.length + 1) : ℝ) ≤ wordMatrix w 1 1 :=
  (fib_le_last_column hw).2

/-- The two columns are the two adjacent native continuants, including the
formal predecessor at length zero. The statement only uses the observed prefix. -/
theorem wordMatrix_contsAux (g : GenContFract ℝ) (hg : g.h = 0) (w : List ℕ)
    (hs : ∀ i (hi : i < w.length), g.s.get? i = some ⟨1, w[i]⟩) :
    wordMatrix w =
      !![(g.contsAux w.length).a, (g.contsAux (w.length + 1)).a;
         (g.contsAux w.length).b, (g.contsAux (w.length + 1)).b] := by
  induction w using List.reverseRecOn with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [zeroth_contAux_eq_one_zero, first_contAux_eq_h_one, hg]
  | append_singleton w a ih =>
    have hpre (i : ℕ) (hi : i < w.length) : g.s.get? i = some ⟨1, w[i]⟩ := by
      have h := hs i (by simp; omega)
      rw [List.getElem_append_left hi] at h
      exact h
    have hlast : g.s.get? w.length = some ⟨1, (a : ℝ)⟩ := by
      simpa using hs w.length (by simp)
    rw [wordMatrix_append, ih hpre, wordMatrix_cons, wordMatrix_nil, mul_one]
    simp only [List.length_append, List.length_singleton]
    rw [contsAux_recurrence hlast rfl rfl]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm, mul_comm]

/-- Inverse continued-fraction branches composed in the reading order of the digits. -/
@[expose] noncomputable def inverseWord : List ℕ → ℝ → ℝ
  | [], y => y
  | a :: w, y => ((a : ℝ) + inverseWord w y)⁻¹

/-- The empty inverse branch is the identity. -/
@[simp] theorem inverseWord_nil (y : ℝ) : inverseWord [] y = y := rfl

/-- Prepending a digit applies its inverse branch to the remaining value. -/
@[simp] theorem inverseWord_cons (a : ℕ) (w : List ℕ) (y : ℝ) :
    inverseWord (a :: w) y = ((a : ℝ) + inverseWord w y)⁻¹ := rfl

/-- The inverse branch for a concatenation is the composition in reading order. -/
theorem inverseWord_append (u v : List ℕ) (y : ℝ) :
    inverseWord (u ++ v) y = inverseWord u (inverseWord v y) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, inverseWord_cons, ih]

/-- The lower row evaluates positively throughout the closed unit interval. -/
theorem denominator_pos {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {y : ℝ} (hy : y ∈ Icc 0 1) :
    0 < wordMatrix w 1 0 * y + wordMatrix w 1 1 := by
  have h : (0 : ℝ) < Nat.fib (w.length + 1) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos w.length)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (wordMatrix_nonneg w 1 0) hy.1)
    (h.trans_le (fib_le_wordMatrix hw))

/-- The inverse branch is the fractional linear transformation of its word matrix. -/
theorem inverseWord_eq {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {y : ℝ} (hy : y ∈ Icc 0 1) :
    inverseWord w y =
      (wordMatrix w 0 0 * y + wordMatrix w 0 1) / (wordMatrix w 1 0 * y + wordMatrix w 1 1) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ht (b : ℕ) (hb : b ∈ w) : 0 < b := hw b (List.mem_cons_of_mem _ hb)
    rw [inverseWord_cons, ih ht, add_div_eq_mul_add_div _ _ (denominator_pos ht hy).ne', inv_div]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    congr 1
    ring

private theorem affine_deriv (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
  rw [hasDerivAt_add_const_iff]
  simpa using (hasDerivAt_id x).const_mul a

/-- The sign of the derivative alternates with the length of the positive digit word. -/
theorem hasDerivWithinAt_inverseWord {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (inverseWord w)
      ((-1 : ℝ) ^ w.length / (wordMatrix w 1 0 * y + wordMatrix w 1 1) ^ 2)
      (Icc 0 1) y := by
  let M := wordMatrix w
  have hd := (affine_deriv (M 0 0) (M 0 1) y).div (affine_deriv (M 1 0) (M 1 1) y)
    (denominator_pos hw hy).ne'
  have he : M 0 0 * (M 1 0 * y + M 1 1) - (M 0 0 * y + M 0 1) * M 1 0 =
      (-1 : ℝ) ^ w.length := by
    rw [← wordMatrix_det w, Matrix.det_fin_two]
    dsimp [M]
    ring
  exact (hd.hasDerivWithinAt.congr_deriv (congrArg (· / (M 1 0 * y + M 1 1) ^ 2) he)).congr_of_mem
    (fun z hz ↦ inverseWord_eq hw hz) hy

/-- Exact distortion between any two parameters, including rational endpoints. -/
theorem dist_inverseWord {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    dist (inverseWord w x) (inverseWord w y) =
      |x - y| / ((wordMatrix w 1 0 * x + wordMatrix w 1 1) *
        (wordMatrix w 1 0 * y + wordMatrix w 1 1)) := by
  let M := wordMatrix w
  let D (t : ℝ) := M 1 0 * t + M 1 1
  have hDx : 0 < D x := denominator_pos hw hx
  have hDy : 0 < D y := denominator_pos hw hy
  have he : inverseWord w x - inverseWord w y =
      (-1 : ℝ) ^ w.length * (x - y) / (D x * D y) := by
    rw [inverseWord_eq hw hx, inverseWord_eq hw hy, ← wordMatrix_det w, Matrix.det_fin_two]
    dsimp [D, M] at hDx hDy ⊢
    rw [div_sub_div _ _ hDx.ne' hDy.ne']
    congr 1
    ring
  rw [Real.dist_eq, he, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (mul_pos hDx hDy)]

/-- The diameter is realized by the two endpoints, regardless of the parity of the word. -/
theorem diam_image_inverseWord {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    Metric.diam (inverseWord w '' Icc (0 : ℝ) 1) =
      1 / (wordMatrix w 1 1 * (wordMatrix w 1 0 + wordMatrix w 1 1)) := by
  let q := wordMatrix w 1 1
  let r := wordMatrix w 1 0
  have hr : 0 ≤ r := wordMatrix_nonneg w 1 0
  have hq : 0 < q := by simpa [q] using denominator_pos hw (left_mem_Icc.mpr zero_le_one)
  have bound (x y : ℝ) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (h : x ≤ y) :
      dist (inverseWord w x) (inverseWord w y) ≤ 1 / (q * (r + q)) := by
    rw [dist_inverseWord hw hx hy, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    have hx' : q ≤ r * x + q := le_add_of_nonneg_left (mul_nonneg hr hx.1)
    have hy' : (y - x) * (r + q) ≤ r * y + q := by
      calc
        _ ≤ y * (r + q) := mul_le_mul_of_nonneg_right (sub_le_self _ hx.1) (by positivity)
        _ ≤ _ := by rw [mul_add, mul_comm y r]; gcongr; exact mul_le_of_le_one_left hq.le hy.2
    rw [div_le_div_iff₀ (mul_pos (denominator_pos hw hx) (denominator_pos hw hy))
      (by positivity), one_mul, mul_left_comm]
    exact mul_le_mul hx' hy' (by positivity) (hq.trans_le hx').le
  have hall : ∀ a ∈ inverseWord w '' Icc (0 : ℝ) 1, ∀ b ∈ inverseWord w '' Icc (0 : ℝ) 1,
      dist a b ≤ 1 / (q * (r + q)) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rcases le_total x y with h | h
    · exact bound x y hx hy h
    · rw [dist_comm]; exact bound y x hy hx h
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) hall) ?_
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hd := Metric.dist_le_diam_of_mem (Metric.isBounded_iff.mpr ⟨_, hall⟩)
    (mem_image_of_mem _ h₀) (mem_image_of_mem _ h₁)
  simpa [dist_inverseWord hw h₀ h₁] using hd

/-- The image diameter is at most the inverse square of the Fibonacci denominator bound. -/
theorem diam_image_inverseWord_le {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    Metric.diam (inverseWord w '' Icc (0 : ℝ) 1) ≤ 1 / (Nat.fib (w.length + 1) : ℝ) ^ 2 := by
  rw [diam_image_inverseWord hw]
  have h := fib_le_wordMatrix hw
  refine one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.mpr (Nat.fib_pos.mpr
    (Nat.succ_pos _))) _) ?_
  rw [pow_two]
  exact mul_le_mul h (h.trans (le_add_of_nonneg_left (wordMatrix_nonneg w 1 0)))
    (Nat.cast_nonneg _) (wordMatrix_nonneg w 1 1)

/-- For nonempty positive words the previous denominator is positive and at most
the current denominator. -/
theorem wordMatrix_prev_pos_le {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) (hne : w ≠ []) :
    0 < wordMatrix w 1 0 ∧ wordMatrix w 1 0 ≤ wordMatrix w 1 1 := by
  induction w using List.reverseRecOn with
  | nil => exact False.elim (hne rfl)
  | append_singleton w a _ =>
    have hp : ∀ b ∈ w, 0 < b := fun b hb ↦ hw b (List.mem_append_left _ hb)
    have hq : 0 < wordMatrix w 1 1 :=
      (Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos w.length))).trans_le (fib_le_wordMatrix hp)
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast hw a (by simp)
    rw [wordMatrix_append, wordMatrix_cons, wordMatrix_nil, mul_one]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simpa using And.intro hq ((le_mul_of_one_le_right hq.le ha).trans
      (le_add_of_nonneg_left (wordMatrix_nonneg w 1 0)))

/-- The ratio of any two positive-word denominators over the unit interval is at most two. -/
theorem denominator_le_two_mul {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    wordMatrix w 1 0 * x + wordMatrix w 1 1 ≤
      2 * (wordMatrix w 1 0 * y + wordMatrix w 1 1) := by
  by_cases hn : w = []
  · subst w
    simp
  have hr := wordMatrix_prev_pos_le hw hn
  linarith [hr.2, mul_le_of_le_one_right hr.1.le hx.2, mul_nonneg hr.1.le hy.1]

/-- The absolute derivative on the closed interval, including both endpoints. -/
theorem abs_derivWithin_inverseWord {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    |derivWithin (inverseWord w) (Icc 0 1) x| =
      1 / (wordMatrix w 1 0 * x + wordMatrix w 1 1) ^ 2 := by
  rw [(hasDerivWithinAt_inverseWord hw hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx),
    abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (sq_nonneg _)]

/-- The derivative magnitude changes by a factor of at most four, uniformly in the word. -/
theorem inverseWord_deriv_distortion {w : List ℕ} (hw : ∀ a ∈ w, 0 < a)
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |derivWithin (inverseWord w) (Icc 0 1) x| / |derivWithin (inverseWord w) (Icc 0 1) y| ∈
      Icc (1 / 4 : ℝ) 4 := by
  rw [abs_derivWithin_inverseWord hw hx, abs_derivWithin_inverseWord hw hy,
    one_div, one_div, one_div, inv_div_inv]
  have h := pow_pos (denominator_pos hw hx) 2
  constructor
  · rw [le_div_iff₀ h]
    nlinarith [sq_le_sq₀ (denominator_pos hw hx).le (by have := denominator_pos hw hy; positivity)
      |>.mpr (denominator_le_two_mul hw hx hy)]
  · rw [div_le_iff₀ h]
    nlinarith [sq_le_sq₀ (denominator_pos hw hy).le (by have := denominator_pos hw hx; positivity)
      |>.mpr (denominator_le_two_mul hw hy hx)]

private theorem log_denominator_sub_le {w : List ℕ} (hw : ∀ a ∈ w, 0 < a)
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    Real.log (wordMatrix w 1 0 * x + wordMatrix w 1 1) -
      Real.log (wordMatrix w 1 0 * y + wordMatrix w 1 1) ≤ |x - y| := by
  have ha := denominator_pos hw hx
  have hb := denominator_pos hw hy
  rw [← Real.log_div ha.ne' hb.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hb]
  have hr : wordMatrix w 1 0 ≤ wordMatrix w 1 1 := by
    by_cases hn : w = []
    · simp [hn]
    exact (wordMatrix_prev_pos_le hw hn).2
  have h := mul_le_mul (le_abs_self (x - y))
    (hr.trans (le_add_of_nonneg_left (mul_nonneg (wordMatrix_nonneg w 1 0) hy.1)))
    (wordMatrix_nonneg w 1 0) (abs_nonneg _)
  linarith

/-- The log of the absolute derivative is 2-Lipschitz for every positive word. -/
theorem inverseWord_log_deriv_distortion {w : List ℕ} (hw : ∀ a ∈ w, 0 < a)
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |Real.log |derivWithin (inverseWord w) (Icc 0 1) x| -
      Real.log (|derivWithin (inverseWord w) (Icc 0 1) y|)| ≤ 2 * |x - y| := by
  simp only [abs_derivWithin_inverseWord hw hx, abs_derivWithin_inverseWord hw hy,
    one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat]
  have h := log_denominator_sub_le hw hy hx
  rw [abs_sub_comm y] at h
  exact abs_le.mpr ⟨by linarith [log_denominator_sub_le hw hx hy], by linarith⟩

end TauCeti.Gauss
