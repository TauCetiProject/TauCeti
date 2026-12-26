/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrix.Wigner.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration
import TauCeti.Algebra.BigOperators.Finset.Pairs.Diagonal
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.Analysis.Normed.Ring.WordDifference
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Independence.Update
import TauCeti.Probability.RandomMatrix.Wigner.Coordinates

/-!
# The approximate Schwinger–Dyson equation of Wigner matrices and deterministic matrices

Let `W a`, `a : κ`, be a finite family of independent Wigner matrices of size `n` with centred
entries of variances `s a` above the diagonal, and let `D j`, `j : ι`, be deterministic matrices.
Write `tr_n` for the normalized trace. This file proves two estimates, for a fixed size `n`, on the
words in the letters `W a` and `D j`.

* The expected normalized traces satisfy the Schwinger–Dyson equation of a free semicircular family
  up to an error `O(n^(-1/2))`:
  `E tr_n (W a * w) ≈ ∑ s a * E[tr_n u * tr_n v]`, summed over the factorizations `w = u * W a * v`.
* The variance of the normalized trace of a word is `O(n^(-2))`.

The implied constants depend on the length of the word and on the moments of a random variable that
dominates the entries and the operator norms of the matrices of both families. The constant of the
first estimate also depends on `s a`, and that of the variance bound on the number of Wigner
matrices. The entries need not be Gaussian, and their second moments `E[z²]` are arbitrary, so that
real symmetric matrices are allowed: the terms with `E[z²]` pair entries `U_{ij} V_{ij}` instead of
`U_{ii} V_{jj}`, and they contribute `O(n^(-1))`.

Both estimates expand the trace of a word in one matrix entry at a time, around the matrices in
which that entry is replaced by zero. The latter are independent of the entry.

## Main results

* `TauCeti.norm_integral_normalized_trace_wignerMatrix_mul_list_prod_sub_le`: the approximate
  Schwinger–Dyson equation.
* `TauCeti.integral_norm_normalized_trace_list_prod_sub_integral_sq_le`: the variance bound.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §5.4.
* J. A. Mingo, R. Speicher, *Free Probability and Random Matrices*, Springer, 2017, Chapter 4.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped Matrix.Norms.L2Operator

namespace TauCeti

section Deterministic

variable {κ ι : Type*} {n : ℕ}

/-- The letters of the words: the matrices with coordinate vector `x`, and the matrices `D`. -/
private noncomputable def letter (D : ι → Matrix (Fin n) (Fin n) ℂ)
    (x : κ × WignerCoordinateIndex n → ℂ) : κ ⊕ ι → Matrix (Fin n) (Fin n) ℂ :=
  Sum.elim (fun a ↦ ∑ k, wignerCoordinateMatrix k (x (a, k))) D

/-- The value of a word at the coordinate vector `x`. -/
private noncomputable def value (D : ι → Matrix (Fin n) (Fin n) ℂ)
    (x : κ × WignerCoordinateIndex n → ℂ) (w : List (κ ⊕ ι)) : Matrix (Fin n) (Fin n) ℂ :=
  (w.map (letter D x)).prod

variable {D : ι → Matrix (Fin n) (Fin n) ℂ} {x : κ × WignerCoordinateIndex n → ℂ} {R : ℝ}

private theorem continuous_value (w : List (κ ⊕ ι)) :
    Continuous fun x : κ × WignerCoordinateIndex n → ℂ ↦ value D x w := by
  refine continuous_list_prod w fun l _ ↦ ?_
  cases l with
  | inl a =>
    simp only [letter, Sum.elim_inl]
    exact continuous_finsetSum _ fun k _ ↦
      (continuous_wignerCoordinateMatrix k).comp (continuous_apply (a, k))
  | inr j => exact continuous_const

variable [DecidableEq κ]

/-- The indicator that a letter is the Wigner matrix of index `a`. -/
private def mark (a : κ) (l : κ ⊕ ι) : ℂ := Sum.elim (fun b ↦ if a = b then 1 else 0) 0 l

private theorem norm_mark_le (a : κ) (l : κ ⊕ ι) : ‖mark a l‖ ≤ 1 := by
  cases l with
  | inl b => simp only [mark, Sum.elim_inl]; split_ifs <;> simp
  | inr j => simp [mark]

private theorem letter_sub_letter_update (e : κ × WignerCoordinateIndex n) (l : κ ⊕ ι) :
    letter D x l - letter D (update x e 0) l =
      mark e.1 l • wignerCoordinateMatrix e.2 (x e) := by
  obtain ⟨a, k⟩ := e
  cases l with
  | inl b =>
    simp only [letter, mark, Sum.elim_inl, ← sum_sub_distrib]
    split_ifs with h
    · subst h
      rw [sum_eq_single k]
      · simp
      · intro k' _ hk
        simp [hk]
      · simp
    · rw [zero_smul]
      refine sum_eq_zero fun k' _ ↦ ?_
      rw [update_of_ne (by simp [Ne.symm h]), sub_self]
  | inr j => simp [letter, mark]

/-- A bound `R` for all the letters and coordinates, also after freezing one coordinate at zero. -/
private structure IsWordBound (D : ι → Matrix (Fin n) (Fin n) ℂ)
    (x : κ × WignerCoordinateIndex n → ℂ) (R : ℝ) : Prop where
  one_le : 1 ≤ R
  coord (e : κ × WignerCoordinateIndex n) : ‖x e‖ ≤ R
  letter (l : κ ⊕ ι) : ‖letter D x l‖ ≤ R
  letter_update (e : κ × WignerCoordinateIndex n) (l : κ ⊕ ι) :
    ‖TauCeti.letter D (update x e 0) l‖ ≤ R

private theorem IsWordBound.nonneg (hR : IsWordBound D x R) : 0 ≤ R := zero_le_one.trans hR.one_le

private theorem norm_wignerCoordinateMatrix_apply_le (hR : IsWordBound D x R)
    (e : κ × WignerCoordinateIndex n) :
    ‖wignerCoordinateMatrix e.2 (x e)‖ ≤ 2 * (Real.sqrt n)⁻¹ * R :=
  (l2_opNorm_wignerCoordinateMatrix_le _ _).trans (by gcongr; exact hR.coord e)

private theorem norm_mark_smul_le (a : κ) (l : κ ⊕ ι) (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖mark a l • A‖ ≤ ‖A‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_mark_le a l)

private theorem norm_mark_mul_le (a : κ) (l : κ ⊕ ι) (z : ℂ) : ‖mark a l * z‖ ≤ ‖z‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_mark_le a l)

private theorem norm_trace_wignerCoordinateMatrix_apply_mul_le (hR : IsWordBound D x R)
    (e : κ × WignerCoordinateIndex n) (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖(wignerCoordinateMatrix e.2 (x e) * A).trace‖ ≤ 2 * (Real.sqrt n)⁻¹ * R * ‖A‖ :=
  (norm_trace_wignerCoordinateMatrix_mul_le _ _ _).trans (by gcongr; exact hR.coord e)

private theorem norm_value_le (hR : IsWordBound D x R) {w : List (κ ⊕ ι)} {L : ℕ}
    (hw : w.length ≤ L) : ‖value D x w‖ ≤ R ^ L :=
  (List.norm_prod_map_le_pow_length l2_opNorm_one_le fun l _ ↦ hR.letter l).trans
    (pow_le_pow_right₀ hR.one_le hw)

private theorem norm_value_update_le (hR : IsWordBound D x R) (e : κ × WignerCoordinateIndex n)
    {w : List (κ ⊕ ι)} {L : ℕ} (hw : w.length ≤ L) : ‖value D (update x e 0) w‖ ≤ R ^ L :=
  (List.norm_prod_map_le_pow_length l2_opNorm_one_le fun l _ ↦ hR.letter_update e l).trans
    (pow_le_pow_right₀ hR.one_le hw)

/-- Freezing one coordinate at zero changes the value of a word by `O(n^(-1/2))`. -/
private theorem norm_value_sub_value_update_le (hR : IsWordBound D x R)
    (e : κ × WignerCoordinateIndex n) {w : List (κ ⊕ ι)} {L : ℕ} (hw : w.length ≤ L) :
    ‖value D x w - value D (update x e 0) w‖ ≤ 2 * L * (Real.sqrt n)⁻¹ * R ^ L := by
  have h1 := hR.one_le
  have := zero_le_one.trans h1
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.1 h]
    simp only [value, List.map_nil, sub_self, norm_zero]
    positivity
  refine (List.norm_prod_map_sub_prod_map_le l2_opNorm_one_le (fun l _ ↦ hR.letter_update e l)
    (fun l _ ↦ hR.letter l) fun l _ ↦ (congrArg norm (letter_sub_letter_update e l)).trans_le
      ((norm_mark_smul_le _ _ _).trans (norm_wignerCoordinateMatrix_apply_le hR e))).trans ?_
  calc (w.length : ℝ) * R ^ (w.length - 1) * (2 * (Real.sqrt n)⁻¹ * R)
      = 2 * w.length * (Real.sqrt n)⁻¹ * (R ^ (w.length - 1) * R) := by ring
    _ = 2 * w.length * (Real.sqrt n)⁻¹ * R ^ w.length := by
        rw [← pow_succ, Nat.sub_add_cancel h]
    _ ≤ 2 * L * (Real.sqrt n)⁻¹ * R ^ L := by gcongr

private theorem inv_sqrt_le_one (n : ℕ) : (Real.sqrt n)⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast h))

private theorem inv_sqrt_mul_inv_sqrt (n : ℕ) :
    (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt n.cast_nonneg]

/-- The first-order expansion of the trace of a word in one coordinate, around the given vector. -/
private theorem norm_trace_value_sub_le (hR : IsWordBound D x R)
    (e : κ × WignerCoordinateIndex n) (w : List (κ ⊕ ι)) :
    ‖(value D x w).trace - (value D (update x e 0) w).trace‖ ≤
      ∑ i : Fin w.length, (‖mark e.1 (w.get i) * (wignerCoordinateMatrix e.2 (x e) *
        (value D x (w.drop (i + 1)) * value D x (w.take i))).trace‖ +
          4 * w.length * (n : ℝ)⁻¹ * R ^ (2 * w.length + 1)) := by
  have h0 := hR.nonneg
  have hexp : (value D x w).trace - (value D (update x e 0) w).trace =
      ∑ i : Fin w.length, mark e.1 (w.get i) * (wignerCoordinateMatrix e.2 (x e) *
        (value D (update x e 0) (w.drop (i + 1)) * value D x (w.take i))).trace := by
    rw [← trace_sub, ← neg_sub, value, value, List.prod_map_sub_prod_map, ← sum_neg_distrib,
      trace_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← neg_mul, ← mul_neg, neg_sub, letter_sub_letter_update, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc, smul_mul_assoc, trace_smul, smul_eq_mul]
    rfl
  rw [hexp]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have hsplit : value D (update x e 0) (w.drop (i + 1)) * value D x (w.take i) =
      value D x (w.drop (i + 1)) * value D x (w.take i) -
        (value D x (w.drop (i + 1)) - value D (update x e 0) (w.drop (i + 1))) *
          value D x (w.take i) := by
    rw [sub_mul, sub_sub_cancel]
  rw [hsplit, mul_sub, trace_sub, mul_sub]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  calc _ ≤ 2 * (Real.sqrt n)⁻¹ * R *
        ((2 * w.length * (Real.sqrt n)⁻¹ * R ^ w.length) * R ^ w.length) := by
        refine (norm_mark_mul_le _ _ _).trans
          ((norm_trace_wignerCoordinateMatrix_apply_mul_le hR e _).trans ?_)
        gcongr
        refine (norm_mul_le _ _).trans ?_
        gcongr
        · exact norm_value_sub_value_update_le hR e (by simp)
        · exact norm_value_le hR (by simp [i.isLt.le])
    _ = 4 * w.length * ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) * R ^ (2 * w.length + 1) := by ring
    _ = _ := by rw [inv_sqrt_mul_inv_sqrt]

private theorem card_wignerCoordinateIndex_mul_inv_sq_le (n : ℕ) :
    (Fintype.card (WignerCoordinateIndex n) : ℝ) * (n : ℝ)⁻¹ ^ 2 ≤ 1 := by
  have := card_wignerCoordinateIndex_le n
  calc _ ≤ ((n ^ 2 : ℕ) : ℝ) * (n : ℝ)⁻¹ ^ 2 := by gcongr
    _ = ((n : ℝ) * (n : ℝ)⁻¹) ^ 2 := by push_cast; ring
    _ ≤ 1 := pow_le_one₀ (by positivity) mul_inv_le_one

/-- The first-order terms of one letter, squared and summed over all the coordinates. -/
private theorem sum_norm_mark_mul_trace_sq_le [Fintype κ] (hR : IsWordBound D x R) (l : κ ⊕ ι)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ e, ‖mark e.1 l * (wignerCoordinateMatrix e.2 (x e) * A).trace‖ ^ 2 ≤
      2 * R ^ 2 * ‖A‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  rcases l with c | j
  · rw [Fintype.sum_eq_single c fun c' hc' ↦ sum_eq_zero fun k _ ↦ by
      simp only [mark, Sum.elim_inl, ite_eq_right hc', zero_mul, norm_zero, zero_pow two_ne_zero]]
    simpa only [mark, Sum.elim_inl, ite_true, one_mul] using
      sum_norm_trace_wignerCoordinateMatrix_mul_sq_le (fun k ↦ hR.coord (c, k)) A
  · simp only [mark, Sum.elim_inr, Pi.zero_apply, zero_mul, norm_zero, zero_pow two_ne_zero,
      sum_const_zero]
    positivity

private theorem card_finStrictUpper_le_sqrt_pow (n : ℕ) :
    (Fintype.card (FinStrictUpper n) : ℝ) ≤ Real.sqrt n ^ 4 := by
  calc _ ≤ ((n ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast (card_finStrictUpper n).trans_le (Nat.choose_le_pow n 2)
    _ = (Real.sqrt n ^ 2) ^ 2 := by rw [Real.sq_sqrt n.cast_nonneg]; push_cast; rfl
    _ = _ := by ring

/-- **Square sums of the effect of one coordinate.** The squared changes of the trace of a word,
when its coordinates are set to zero one at a time, sum to a quantity bounded uniformly in the
dimension. -/
private theorem sum_norm_trace_value_sub_sq_le [Fintype κ] (hR : IsWordBound D x R)
    (w : List (κ ⊕ ι)) :
    ∑ e, ‖(value D x w).trace - (value D (update x e 0) w).trace‖ ^ 2 ≤
      4 * w.length ^ 2 * (1 + 8 * Fintype.card κ * w.length ^ 2) * R ^ (4 * w.length + 2) := by
  have h1 := hR.one_le
  have := zero_le_one.trans h1
  set L := w.length
  set a : κ × WignerCoordinateIndex n → Fin L → ℝ := fun e i ↦
    ‖mark e.1 (w.get i) * (wignerCoordinateMatrix e.2 (x e) *
      (value D x (w.drop (i + 1)) * value D x (w.take i))).trace‖
  set b : ℝ := 4 * L * (n : ℝ)⁻¹ * R ^ (2 * L + 1)
  have ha (i : Fin L) : ∑ e, a e i ^ 2 ≤ 2 * R ^ (4 * L + 2) := by
    refine (sum_norm_mark_mul_trace_sq_le hR _ _).trans ?_
    calc _ ≤ 2 * R ^ 2 * (R ^ L * R ^ L) ^ 2 := by
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          · exact norm_value_le hR (by simp [L])
          · exact norm_value_le hR (by simp [L, i.isLt.le])
      _ = _ := by ring
  have hb : ∑ _e : κ × WignerCoordinateIndex n, b ^ 2 ≤
      16 * Fintype.card κ * L ^ 2 * R ^ (4 * L + 2) := by
    rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
    calc _ = 16 * Fintype.card κ * L ^ 2 * R ^ (4 * L + 2) *
          ((Fintype.card (WignerCoordinateIndex n) : ℝ) * (n : ℝ)⁻¹ ^ 2) := by
          simp only [b]; push_cast; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (card_wignerCoordinateIndex_mul_inv_sq_le n)
  calc _ ≤ ∑ e, 2 * L * ∑ i, (a e i ^ 2 + b ^ 2) := by
        refine sum_le_sum fun e _ ↦ ?_
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_trace_value_sub_le hR e w) 2).trans ?_
        refine sq_sum_le_card_mul_sum_sq.trans ?_
        rw [card_univ, Fintype.card_fin, mul_comm (2 : ℝ), mul_assoc (L : ℝ),
          mul_sum univ _ (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ add_sq_le) L.cast_nonneg
    _ = 2 * L * ∑ i, (∑ e, a e i ^ 2 + ∑ _e : κ × WignerCoordinateIndex n, b ^ 2) := by
        rw [← mul_sum, sum_comm]
        simp only [sum_add_distrib]
    _ ≤ 2 * L * ∑ _i : Fin L, (2 * R ^ (4 * L + 2) +
          16 * Fintype.card κ * L ^ 2 * R ^ (4 * L + 2)) := by
        gcongr with i
        exact ha i
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **The second-order expansion in one coordinate.** The trace of a word preceded by the matrix
`Δ` of the coordinate `e` is expanded around the vector in which that coordinate is zero. The
second-order terms put a second `Δ` in place of a letter, and the remainder is `O(n^(-3/2))`. -/
private theorem norm_trace_mul_value_sub_le (hR : IsWordBound D x R)
    (e : κ × WignerCoordinateIndex n) (w : List (κ ⊕ ι)) :
    ‖(wignerCoordinateMatrix e.2 (x e) * value D x w).trace -
        (wignerCoordinateMatrix e.2 (x e) * value D (update x e 0) w).trace -
          ∑ i : Fin w.length, mark e.1 (w.get i) * (wignerCoordinateMatrix e.2 (x e) *
            (value D (update x e 0) (w.take i) * wignerCoordinateMatrix e.2 (x e) *
              value D (update x e 0) (w.drop (i + 1)))).trace‖ ≤
      8 * w.length ^ 2 * (Real.sqrt n)⁻¹ ^ 3 * R ^ (2 * w.length + 2) := by
  have h0 := hR.nonneg
  set Δ := wignerCoordinateMatrix e.2 (x e)
  have hexp : (Δ * value D x w).trace - (Δ * value D (update x e 0) w).trace -
      ∑ i : Fin w.length, mark e.1 (w.get i) * (Δ * (value D (update x e 0) (w.take i) * Δ *
        value D (update x e 0) (w.drop (i + 1)))).trace =
      ∑ i : Fin w.length, mark e.1 (w.get i) * (Δ * (value D (update x e 0) (w.take i) * Δ *
        (value D x (w.drop (i + 1)) - value D (update x e 0) (w.drop (i + 1))))).trace := by
    rw [← trace_sub, ← mul_sub, value, value, List.prod_map_sub_prod_map, mul_sum, trace_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [letter_sub_letter_update, mul_smul_comm, smul_mul_assoc, mul_smul_comm, trace_smul,
      smul_eq_mul, mul_sub (value D (update x e 0) (w.take i) * Δ), mul_sub Δ, trace_sub, mul_sub]
    rfl
  rw [hexp]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (2 * (Real.sqrt n)⁻¹ * R *
    (R ^ w.length * (2 * (Real.sqrt n)⁻¹ * R) *
      (2 * w.length * (Real.sqrt n)⁻¹ * R ^ w.length))) fun i _ ↦ ?_).trans_eq ?_)
  · refine (norm_mark_mul_le _ _ _).trans
      ((norm_trace_wignerCoordinateMatrix_apply_mul_le hR e _).trans ?_)
    gcongr
    refine norm_mul₃_le.trans ?_
    gcongr
    · exact norm_value_update_le hR e (by simp [i.isLt.le])
    · exact norm_wignerCoordinateMatrix_apply_le hR e
    · exact norm_value_sub_value_update_le hR e (by simp)
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- Freezing one coordinate at zero changes a product of entries of two words by
`O(n^(-1/2))`. -/
private theorem norm_apply_mul_apply_sub_le (hR : IsWordBound D x R)
    (e : κ × WignerCoordinateIndex n) {u v : List (κ ⊕ ι)} {L : ℕ} (hu : u.length ≤ L)
    (hv : v.length ≤ L) (a b c d : Fin n) :
    ‖value D (update x e 0) u a b * value D (update x e 0) v c d -
        value D x u a b * value D x v c d‖ ≤ 4 * L * (Real.sqrt n)⁻¹ * R ^ (2 * L) := by
  have h0 := hR.nonneg
  have hsplit : value D (update x e 0) u a b * value D (update x e 0) v c d -
      value D x u a b * value D x v c d =
        -((value D x u - value D (update x e 0) u) a b * value D x v c d +
          value D (update x e 0) u a b * (value D x v - value D (update x e 0) v) c d) := by
    simp only [Matrix.sub_apply]
    ring
  rw [hsplit, norm_neg]
  calc _ ≤ (2 * L * (Real.sqrt n)⁻¹ * R ^ L) * R ^ L +
        R ^ L * (2 * L * (Real.sqrt n)⁻¹ * R ^ L) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        gcongr
        · exact (norm_apply_le_l2_opNorm _ _ _).trans (norm_value_sub_value_update_le hR e hu)
        · exact (norm_apply_le_l2_opNorm _ _ _).trans (norm_value_le hR hv)
        · exact (norm_apply_le_l2_opNorm _ _ _).trans (norm_value_update_le hR e hu)
        · exact (norm_apply_le_l2_opNorm _ _ _).trans (norm_value_sub_value_update_le hR e hv)
    _ = _ := by ring

omit [DecidableEq κ] in
private theorem norm_apply_mul_apply_le {A B : Matrix (Fin n) (Fin n) ℂ} {r : ℝ} {L : ℕ}
    (hA : ‖A‖ ≤ r ^ L) (hB : ‖B‖ ≤ r ^ L) (i j k l : Fin n) :
    ‖A i j * B k l‖ ≤ r ^ (2 * L) := by
  rw [two_mul, pow_add]
  exact norm_mul_le_of_le ((norm_apply_le_l2_opNorm _ _ _).trans hA)
    ((norm_apply_le_l2_opNorm _ _ _).trans hB)

/-- The products of the corresponding entries of two words of length at most `L` have absolute
values summing to at most `n R^(2L)`. -/
private theorem sum_sum_norm_mul_norm_le (hR : IsWordBound D x R) {u v : List (κ ⊕ ι)} {L : ℕ}
    (hu : u.length ≤ L) (hv : v.length ≤ L) :
    ∑ i, ∑ j, ‖value D x u i j‖ * ‖value D x v i j‖ ≤ n * R ^ (2 * L) := by
  have := hR.nonneg
  have hs {w : List (κ ⊕ ι)} (hw : w.length ≤ L) :
      ∑ i, ∑ j, ‖value D x w i j‖ ^ 2 ≤ n * (R ^ L) ^ 2 := by
    refine (sum_sum_norm_sq_le_card_mul_l2_opNorm_sq _).trans ?_
    rw [Fintype.card_fin]
    gcongr
    exact norm_value_le hR hw
  calc _ ≤ ∑ i, ∑ j, (‖value D x u i j‖ ^ 2 + ‖value D x v i j‖ ^ 2) / 2 := by
        gcongr with i _ j _
        linarith [two_mul_le_add_sq ‖value D x u i j‖ ‖value D x v i j‖]
    _ = (∑ i, ∑ j, ‖value D x u i j‖ ^ 2 + ∑ i, ∑ j, ‖value D x v i j‖ ^ 2) / 2 := by
        simp only [← sum_div, sum_add_distrib]
    _ ≤ (n * (R ^ L) ^ 2 + n * (R ^ L) ^ 2) / 2 := by
        gcongr
        exacts [hs hu, hs hv]
    _ = _ := by ring

end Deterministic

section Expectation

variable {Ω κ ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Finite κ] [DecidableEq κ] {n : ℕ}
  {D : ι → Matrix (Fin n) (Fin n) ℂ} {X : κ × WignerCoordinateIndex n → Ω → ℂ} {R : Ω → ℝ}

omit [DecidableEq κ] in
/-- A continuous function of the coordinates dominated by a power of `R` is integrable. -/
private theorem integrable_comp (hXm : ∀ e, AEMeasurable (X e) P) {K : ℕ}
    (hRi : Integrable (fun ω ↦ R ω ^ K) P)
    {F : (κ × WignerCoordinateIndex n → ℂ) → ℂ} (hF : Continuous F) {C : ℝ}
    (hb : ∀ ω, ‖F fun e ↦ X e ω‖ ≤ C * R ω ^ K) : Integrable (fun ω ↦ F fun e ↦ X e ω) P :=
  (hRi.const_mul C).mono'
    (hF.measurable.comp_aemeasurable (aemeasurable_pi_iff.2 hXm)).aestronglyMeasurable
    (.of_forall hb)

/-- The expectation of a function dominated by a power of `R`. -/
private theorem norm_integral_le_mul_integral_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℕ} (hRi : Integrable (fun ω ↦ R ω ^ K) P) {f : Ω → E} {C : ℝ}
    (hb : ∀ ω, ‖f ω‖ ≤ C * R ω ^ K) : ‖∫ ω, f ω ∂P‖ ≤ C * ∫ ω, R ω ^ K ∂P :=
  (norm_integral_le_of_norm_le (hRi.const_mul C) (.of_forall hb)).trans_eq
    (integral_const_mul _ _)

/-- A function of one coordinate is independent of a function of the others. -/
private theorem integral_mul_comp_update (hX : iIndepFun X P) (hXm : ∀ e, AEMeasurable (X e) P)
    (e : κ × WignerCoordinateIndex n) {f : ℂ → ℂ} (hf : Continuous f)
    {F : (κ × WignerCoordinateIndex n → ℂ) → ℂ} (hF : Continuous F) :
    ∫ ω, f (X e ω) * F (update (fun e' ↦ X e' ω) e 0) ∂P =
      (∫ ω, f (X e ω) ∂P) * ∫ ω, F (update (fun e' ↦ X e' ω) e 0) ∂P := by
  have hupd : AEMeasurable (fun ω ↦ update (fun e' ↦ X e' ω) e 0) P :=
    measurable_update_left.comp_aemeasurable (aemeasurable_pi_iff.2 hXm)
  exact IndepFun.integral_fun_comp_mul_comp (hX.indepFun_update hXm e 0) (hXm e) hupd
    hf.aestronglyMeasurable hF.aestronglyMeasurable

omit [Finite κ] [DecidableEq κ] in
private theorem continuous_value_apply_mul (v w : List (κ ⊕ ι)) (i j k l : Fin n) :
    Continuous fun x : κ × WignerCoordinateIndex n → ℂ ↦ value D x v i j * value D x w k l :=
  ((continuous_value v).matrix_elem i j).mul ((continuous_value w).matrix_elem k l)

private theorem integrable_value_apply_mul
    (hXm : ∀ e, AEMeasurable (X e) P) (hR : ∀ ω, IsWordBound D (fun e ↦ X e ω) (R ω))
    {v w : List (κ ⊕ ι)} {L : ℕ} (hRi : Integrable (fun ω ↦ R ω ^ (2 * L)) P)
    (hv : v.length ≤ L) (hw : w.length ≤ L) (i j k l : Fin n) :
    Integrable (fun ω ↦ value D (fun e ↦ X e ω) v i j * value D (fun e ↦ X e ω) w k l) P :=
  integrable_comp (C := 1) hXm hRi (continuous_value_apply_mul v w i j k l) fun ω ↦
    (norm_apply_mul_apply_le (norm_value_le (hR ω) hv) (norm_value_le (hR ω) hw) i j k l).trans_eq
      (one_mul _).symm

/-- A function of one coordinate that is homogeneous of degree `q` in absolute value, times a
product of entries of two words in which that coordinate is frozen at zero: the product is
integrable, and its expectation factors. -/
private theorem integral_mul_value_update_apply_mul (hX : iIndepFun X P)
    (hXm : ∀ e, AEMeasurable (X e) P) (hR : ∀ ω, IsWordBound D (fun e ↦ X e ω) (R ω))
    (e : κ × WignerCoordinateIndex n) {f : ℂ → ℂ} (hf : Continuous f) {q : ℕ}
    (hfn : ∀ z, ‖f z‖ = ‖z‖ ^ q) {v w : List (κ ⊕ ι)} {L : ℕ}
    (hRi : Integrable (fun ω ↦ R ω ^ (q + 2 * L)) P) (hv : v.length ≤ L) (hw : w.length ≤ L)
    (i j k l : Fin n) :
    Integrable (fun ω ↦ f (X e ω) * (value D (update (fun e ↦ X e ω) e 0) v i j *
        value D (update (fun e ↦ X e ω) e 0) w k l)) P ∧
      ∫ ω, f (X e ω) * (value D (update (fun e ↦ X e ω) e 0) v i j *
          value D (update (fun e ↦ X e ω) e 0) w k l) ∂P =
        (∫ ω, f (X e ω) ∂P) * ∫ ω, value D (update (fun e ↦ X e ω) e 0) v i j *
          value D (update (fun e ↦ X e ω) e 0) w k l ∂P := by
  have hF := continuous_value_apply_mul (D := D) v w i j k l
  have hc : Continuous fun x : κ × WignerCoordinateIndex n → ℂ ↦
      f (x e) * (value D (update x e 0) v i j * value D (update x e 0) w k l) :=
    (hf.comp (continuous_apply e)).mul (hF.comp (continuous_id.update e continuous_const))
  refine ⟨integrable_comp (C := 1) hXm hRi hc fun ω ↦ ?_, integral_mul_comp_update hX hXm e hf hF⟩
  have := (hR ω).nonneg
  rw [norm_mul, hfn, one_mul, pow_add]
  gcongr
  · exact (hR ω).coord e
  · exact norm_apply_mul_apply_le (norm_value_update_le (hR ω) e hv)
      (norm_value_update_le (hR ω) e hw) i j k l

/-- The first-order terms of the expansion in a centred coordinate above the diagonal have
expectation zero. -/
private theorem integral_trace_mul_value_update_eq_zero (hX : iIndepFun X P)
    (hXm : ∀ e, AEMeasurable (X e) P) (hR : ∀ ω, IsWordBound D (fun e ↦ X e ω) (R ω)) (a : κ)
    (u : FinStrictUpper n) (h0 : ∫ ω, X (a, .inl u) ω ∂P = 0) {w : List (κ ⊕ ι)}
    (hRi : Integrable (fun ω ↦ R ω ^ (w.length + 1)) P) :
    ∫ ω, (wignerCoordinateMatrix (.inl u) (X (a, .inl u) ω) *
      value D (update (fun e ↦ X e ω) (a, .inl u) 0) w).trace ∂P = 0 := by
  set e : κ × WignerCoordinateIndex n := (a, .inl u)
  have hval (i j : Fin n) : Continuous fun x : κ × WignerCoordinateIndex n → ℂ ↦
      value D x w i j := (continuous_value w).matrix_elem i j
  have hupd : Continuous fun x : κ × WignerCoordinateIndex n → ℂ ↦ update x e 0 :=
    continuous_id.update e continuous_const
  have hb (i j : Fin n) (f : ℂ → ℂ) (hf : ∀ z, ‖f z‖ = ‖z‖) (ω : Ω) :
      ‖f (X e ω) * value D (update (fun e ↦ X e ω) e 0) w i j‖ ≤ 1 * R ω ^ (w.length + 1) := by
    have h1 := (hR ω).nonneg
    rw [norm_mul, hf, one_mul, pow_succ']
    gcongr
    · exact (hR ω).coord e
    · exact (norm_apply_le_l2_opNorm _ _ _).trans (norm_value_update_le (hR ω) e le_rfl)
  have hstar : ∫ ω, star (X e ω) ∂P = 0 := by
    have := integral_conj (μ := P) (f := X e)
    simpa [h0] using this
  simp only [trace_wignerCoordinateMatrix_inl_mul]
  have h₁ := integral_mul_comp_update hX hXm e continuous_id (hval u.val.2 u.val.1)
  have h₂ := integral_mul_comp_update hX hXm e continuous_star (hval u.val.1 u.val.2)
  simp only [id_eq] at h₁
  rw [integral_const_mul, integral_add, h₁, h₂, hstar, h0]
  · simp only [zero_mul, add_zero, mul_zero]
  · exact integrable_comp hXm hRi ((continuous_apply e).mul ((hval _ _).comp hupd))
      (hb _ _ id fun _ ↦ rfl)
  · exact integrable_comp hXm hRi ((continuous_apply e).star.mul ((hval _ _).comp hupd))
      (hb _ _ star fun _ ↦ norm_star _)

/-- The expectation of the second-order terms of the expansion in a coordinate above the diagonal,
as a combination of its second moments. -/
private theorem integral_trace_mul_mul_mul_eq (hX : iIndepFun X P)
    (hXm : ∀ e, AEMeasurable (X e) P) (hR : ∀ ω, IsWordBound D (fun e ↦ X e ω) (R ω)) (a : κ)
    (u : FinStrictUpper n) {s : ℝ} (hs : ∫ ω, ‖X (a, .inl u) ω‖ ^ 2 ∂P = s) {v w : List (κ ⊕ ι)}
    {L : ℕ} (hRi : Integrable (fun ω ↦ R ω ^ (2 + 2 * L)) P) (hv : v.length ≤ L)
    (hw : w.length ≤ L) {G : Fin n → Fin n → Fin n → Fin n → ℂ} (hG : ∀ i j k l, G i j k l =
      ∫ ω, value D (update (fun e ↦ X e ω) (a, .inl u) 0) v i j *
        value D (update (fun e ↦ X e ω) (a, .inl u) 0) w k l ∂P) :
    ∫ ω, (wignerCoordinateMatrix (.inl u) (X (a, .inl u) ω) *
        (value D (update (fun e ↦ X e ω) (a, .inl u) 0) v *
          wignerCoordinateMatrix (.inl u) (X (a, .inl u) ω) *
            value D (update (fun e ↦ X e ω) (a, .inl u) 0) w)).trace ∂P =
      (n : ℂ)⁻¹ *
        ((∫ ω, X (a, .inl u) ω ^ 2 ∂P) * G u.val.2 u.val.1 u.val.2 u.val.1 +
          s * G u.val.2 u.val.2 u.val.1 u.val.1 + s * G u.val.1 u.val.1 u.val.2 u.val.2 +
          (∫ ω, star (X (a, .inl u) ω) ^ 2 ∂P) * G u.val.1 u.val.2 u.val.1 u.val.2) := by
  have hquad (f : ℂ → ℂ) (hf : Continuous f) (hfn : ∀ z, ‖f z‖ = ‖z‖ ^ 2) :=
    integral_mul_value_update_apply_mul (D := D) hX hXm hR (a, .inl u) hf hfn hRi hv hw
  have h₁ := hquad (fun z ↦ z ^ 2) (by fun_prop) (by simp)
  have h₂ := hquad (fun z ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) (by fun_prop) (by simp)
  have h₃ := hquad (fun z ↦ star z ^ 2) (by fun_prop) (by simp)
  have hs' : ∫ ω, ((‖X (a, .inl u) ω‖ ^ 2 : ℝ) : ℂ) ∂P = s := by
    rw [integral_complex_ofReal, hs]
  simp only [trace_wignerCoordinateMatrix_inl_mul_mul_mul, mul_add (((‖_‖ ^ 2 : ℝ) : ℂ)),
    ← add_assoc]
  have k₁ := (h₁ u.val.2 u.val.1 u.val.2 u.val.1).1.fun_add
    (h₂ u.val.2 u.val.2 u.val.1 u.val.1).1
  have k₂ := k₁.fun_add (h₂ u.val.1 u.val.1 u.val.2 u.val.2).1
  rw [integral_const_mul, integral_add k₂ (h₃ u.val.1 u.val.2 u.val.1 u.val.2).1,
    integral_add k₁ (h₂ u.val.1 u.val.1 u.val.2 u.val.2).1,
    integral_add (h₁ u.val.2 u.val.1 u.val.2 u.val.1).1 (h₂ u.val.2 u.val.2 u.val.1 u.val.1).1,
    (h₁ _ _ _ _).2, (h₂ _ _ _ _).2, (h₂ _ _ _ _).2, (h₃ _ _ _ _).2, hs']
  simp only [hG]

/-- Freezing one coordinate at zero changes the expectation of a product of entries of two words by
`O(n^(-1/2))`. -/
private theorem norm_integral_value_update_apply_mul_sub_le (hXm : ∀ e, AEMeasurable (X e) P)
    (hR : ∀ ω, IsWordBound D (fun e ↦ X e ω) (R ω)) (e : κ × WignerCoordinateIndex n)
    {v w : List (κ ⊕ ι)} {L : ℕ} (hRi : Integrable (fun ω ↦ R ω ^ (2 * L)) P)
    (hv : v.length ≤ L) (hw : w.length ≤ L) (i j k l : Fin n) :
    ‖∫ ω, value D (update (fun e ↦ X e ω) e 0) v i j *
          value D (update (fun e ↦ X e ω) e 0) w k l ∂P -
        ∫ ω, value D (fun e ↦ X e ω) v i j * value D (fun e ↦ X e ω) w k l ∂P‖ ≤
      4 * L * (Real.sqrt n)⁻¹ * ∫ ω, R ω ^ (2 * L) ∂P := by
  have hi : Integrable (fun ω ↦ value D (update (fun e ↦ X e ω) e 0) v i j *
      value D (update (fun e ↦ X e ω) e 0) w k l) P :=
    integrable_comp (C := 1) hXm hRi ((continuous_value_apply_mul v w i j k l).comp
      (continuous_id.update e continuous_const)) fun ω ↦
        (norm_apply_mul_apply_le (norm_value_update_le (hR ω) e hv)
          (norm_value_update_le (hR ω) e hw) i j k l).trans_eq (one_mul _).symm
  rw [← integral_sub hi (integrable_value_apply_mul hXm hR hRi hv hw i j k l)]
  exact norm_integral_le_mul_integral_pow hRi fun ω ↦
    norm_apply_mul_apply_sub_le (hR ω) e hv hw i j k l

/-- The second-order terms of the expansion in a coordinate of second absolute moment `s` above the
diagonal, at `i < j`, have expectation `n⁻¹ s E[U_{jj} V_{ii} + U_{ii} V_{jj}]` up to the entries
`U_{ij} V_{ij}` and `U_{ji} V_{ji}` and a remainder `O(n^(-3/2))`. -/
private theorem norm_integral_trace_mul_mul_mul_sub_le (hX : iIndepFun X P)
    (hXm : ∀ e, AEMeasurable (X e) P) (hR : ∀ ω, IsWordBound D (fun e ↦ X e ω) (R ω)) (a : κ)
    (u : FinStrictUpper n) {s : ℝ} (hs : ∫ ω, ‖X (a, .inl u) ω‖ ^ 2 ∂P = s) {v w : List (κ ⊕ ι)}
    {L : ℕ} (hRi : ∀ K ≤ 2 * L + 2, Integrable (fun ω ↦ R ω ^ K) P) (hv : v.length ≤ L)
    (hw : w.length ≤ L) :
    ‖∫ ω, (wignerCoordinateMatrix (.inl u) (X (a, .inl u) ω) *
        (value D (update (fun e ↦ X e ω) (a, .inl u) 0) v *
          wignerCoordinateMatrix (.inl u) (X (a, .inl u) ω) *
            value D (update (fun e ↦ X e ω) (a, .inl u) 0) w)).trace ∂P -
      (n : ℂ)⁻¹ * (s * ∫ ω, (value D (fun e ↦ X e ω) v u.val.2 u.val.2 *
          value D (fun e ↦ X e ω) w u.val.1 u.val.1 + value D (fun e ↦ X e ω) v u.val.1 u.val.1 *
            value D (fun e ↦ X e ω) w u.val.2 u.val.2) ∂P)‖ ≤
      (n : ℝ)⁻¹ * (s * (∫ ω, (‖value D (fun e ↦ X e ω) v u.val.1 u.val.2‖ *
          ‖value D (fun e ↦ X e ω) w u.val.1 u.val.2‖ +
            ‖value D (fun e ↦ X e ω) v u.val.2 u.val.1‖ *
              ‖value D (fun e ↦ X e ω) w u.val.2 u.val.1‖) ∂P +
        16 * L * (Real.sqrt n)⁻¹ * ∫ ω, R ω ^ (2 * L) ∂P)) := by
  have hs0 : 0 ≤ s := hs ▸ integral_nonneg fun _ ↦ by positivity
  have hRi' := hRi (2 * L) (by omega)
  have hFi := integrable_value_apply_mul hXm hR hRi' hv hw
  have hdiff := norm_integral_value_update_apply_mul_sub_le hXm hR (a, .inl u) hRi' hv hw
  have hfr (i j k l) := (norm_le_norm_add_norm_sub' _ _).trans
    (add_le_add (norm_integral_le_integral_norm _) (hdiff i j k l))
  have hmom (f : ℂ → ℂ) (hfn : ∀ z, ‖f z‖ = ‖z‖ ^ 2) : ‖∫ ω, f (X (a, .inl u) ω) ∂P‖ ≤ s :=
    (norm_integral_le_integral_norm _).trans_eq (by simp only [hfn, hs])
  have hγ := integral_add (hFi u.val.1 u.val.2 u.val.1 u.val.2).norm
    (hFi u.val.2 u.val.1 u.val.2 u.val.1).norm
  simp only [norm_mul] at hγ
  rw [integral_trace_mul_mul_mul_eq hX hXm hR a u hs (hRi _ (by omega)) hv hw fun _ _ _ _ ↦ rfl,
    integral_add (hFi u.val.2 u.val.2 u.val.1 u.val.1) (hFi u.val.1 u.val.1 u.val.2 u.val.2), hγ,
    ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [norm_mul] at hfr
  have b₁ := norm_mul_le_of_le (hmom (fun z ↦ z ^ 2) (by simp))
    (hfr u.val.2 u.val.1 u.val.2 u.val.1)
  have b₂ := norm_mul_le_of_le (Complex.norm_of_nonneg hs0).le
    (hdiff u.val.2 u.val.2 u.val.1 u.val.1)
  have b₃ := norm_mul_le_of_le (Complex.norm_of_nonneg hs0).le
    (hdiff u.val.1 u.val.1 u.val.2 u.val.2)
  have b₄ := norm_mul_le_of_le (hmom (fun z ↦ star z ^ 2) (by simp))
    (hfr u.val.1 u.val.2 u.val.1 u.val.2)
  refine ((congrArg norm ?_).trans_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le b₁ b₂) b₃) b₄)).trans_eq ?_ <;> ring

/-- A single coordinate contributes `O(n^(-1/2))` to the trace of a word. -/
private theorem norm_integral_trace_wignerCoordinateMatrix_mul_value_le
    (hXm : ∀ e, AEMeasurable (X e) P) (hR : ∀ ω, IsWordBound D (fun e ↦ X e ω) (R ω))
    (e : κ × WignerCoordinateIndex n) {w : List (κ ⊕ ι)}
    (hRi : Integrable (fun ω ↦ R ω ^ (w.length + 1)) P) :
    Integrable (fun ω ↦ (wignerCoordinateMatrix e.2 (X e ω) *
      value D (fun e ↦ X e ω) w).trace) P ∧
    ‖∫ ω, (wignerCoordinateMatrix e.2 (X e ω) * value D (fun e ↦ X e ω) w).trace ∂P‖ ≤
      2 * (Real.sqrt n)⁻¹ * ∫ ω, R ω ^ (w.length + 1) ∂P := by
  have hI (ω : Ω) : ‖(wignerCoordinateMatrix e.2 (X e ω) * value D (fun e ↦ X e ω) w).trace‖ ≤
      2 * (Real.sqrt n)⁻¹ * R ω ^ (w.length + 1) := by
    have h1 := (hR ω).nonneg
    refine (norm_trace_wignerCoordinateMatrix_apply_mul_le (hR ω) e _).trans ?_
    calc _ ≤ 2 * (Real.sqrt n)⁻¹ * R ω * R ω ^ w.length := by
          gcongr
          exact norm_value_le (hR ω) le_rfl
      _ = _ := by ring
  have hF : Continuous fun x : κ × WignerCoordinateIndex n → ℂ ↦
      (wignerCoordinateMatrix e.2 (x e) * value D x w).trace :=
    (((continuous_wignerCoordinateMatrix e.2).comp (continuous_apply e)).matrix_mul
      (continuous_value w)).matrix_trace
  exact ⟨integrable_comp hXm hRi hF hI, norm_integral_le_mul_integral_pow hRi hI⟩

/-- The first and second-order terms of the expansion in one coordinate are integrable. -/
private theorem integrable_trace_mul_value_update
    (hXm : ∀ e, AEMeasurable (X e) P) (hR : ∀ ω, IsWordBound D (fun e ↦ X e ω) (R ω))
    (e : κ × WignerCoordinateIndex n) :
    (∀ w : List (κ ⊕ ι), Integrable (fun ω ↦ R ω ^ (w.length + 1)) P →
      Integrable (fun ω ↦ (wignerCoordinateMatrix e.2 (X e ω) *
        value D (update (fun e ↦ X e ω) e 0) w).trace) P) ∧
    ∀ v w : List (κ ⊕ ι), Integrable (fun ω ↦ R ω ^ (v.length + w.length + 2)) P →
      Integrable (fun ω ↦ (wignerCoordinateMatrix e.2 (X e ω) *
      (value D (update (fun e ↦ X e ω) e 0) v * wignerCoordinateMatrix e.2 (X e ω) *
        value D (update (fun e ↦ X e ω) e 0) w)).trace) P := by
  have hupd : Continuous fun x : κ × WignerCoordinateIndex n → ℂ ↦ update x e 0 :=
    continuous_id.update e continuous_const
  have hΔ : Continuous fun x : κ × WignerCoordinateIndex n → ℂ ↦
      wignerCoordinateMatrix e.2 (x e) :=
    (continuous_wignerCoordinateMatrix _).comp (continuous_apply e)
  constructor
  · refine fun w hRi ↦ integrable_comp (C := 2 * (Real.sqrt n)⁻¹) hXm hRi
      (hΔ.matrix_mul ((continuous_value w).comp hupd)).matrix_trace fun ω ↦ ?_
    have := (hR ω).nonneg
    refine (norm_trace_wignerCoordinateMatrix_apply_mul_le (hR ω) e _).trans ?_
    calc _ ≤ 2 * (Real.sqrt n)⁻¹ * R ω * R ω ^ w.length := by
          gcongr
          exact norm_value_update_le (hR ω) e le_rfl
      _ = _ := by ring
  · refine fun v w hRi ↦ integrable_comp (C := (2 * (Real.sqrt n)⁻¹) ^ 2) hXm hRi
      (hΔ.matrix_mul ((((continuous_value _).comp hupd).matrix_mul hΔ).matrix_mul
        ((continuous_value _).comp hupd))).matrix_trace fun ω ↦ ?_
    have := (hR ω).nonneg
    refine (norm_trace_wignerCoordinateMatrix_apply_mul_le (hR ω) e _).trans ?_
    calc _ ≤ 2 * (Real.sqrt n)⁻¹ * R ω *
          (R ω ^ v.length * (2 * (Real.sqrt n)⁻¹ * R ω) * R ω ^ w.length) := by
          gcongr
          refine norm_mul₃_le.trans ?_
          gcongr
          · exact norm_value_update_le (hR ω) e le_rfl
          · exact norm_wignerCoordinateMatrix_apply_le (hR ω) e
          · exact norm_value_update_le (hR ω) e le_rfl
      _ = _ := by ring

/-- **The approximate equation for one coordinate.** The expected trace of a word preceded by the
matrix of a centred coordinate above the diagonal of second absolute moment `s`. -/
private theorem norm_integral_trace_wignerCoordinateMatrix_mul_value_sub_le (hX : iIndepFun X P)
    (hXm : ∀ e, AEMeasurable (X e) P) (hR : ∀ ω, IsWordBound D (fun e ↦ X e ω) (R ω)) (a : κ)
    (u : FinStrictUpper n) {s : ℝ} (h0 : ∫ ω, X (a, .inl u) ω ∂P = 0)
    (hs : ∫ ω, ‖X (a, .inl u) ω‖ ^ 2 ∂P = s) {w : List (κ ⊕ ι)}
    (hRi : ∀ K ≤ 2 * w.length + 2, Integrable (fun ω ↦ R ω ^ K) P) :
    ‖∫ ω, (wignerCoordinateMatrix (.inl u) (X (a, .inl u) ω) *
        value D (fun e ↦ X e ω) w).trace ∂P -
      ∑ i : Fin w.length, mark a (w.get i) * ((n : ℂ)⁻¹ * (s * ∫ ω,
        (value D (fun e ↦ X e ω) (w.take i) u.val.2 u.val.2 *
          value D (fun e ↦ X e ω) (w.drop (i + 1)) u.val.1 u.val.1 +
        value D (fun e ↦ X e ω) (w.take i) u.val.1 u.val.1 *
          value D (fun e ↦ X e ω) (w.drop (i + 1)) u.val.2 u.val.2) ∂P))‖ ≤
      8 * w.length ^ 2 * (Real.sqrt n)⁻¹ ^ 3 * ∫ ω, R ω ^ (2 * w.length + 2) ∂P +
        ∑ i : Fin w.length, (n : ℝ)⁻¹ * (s * (∫ ω,
          (‖value D (fun e ↦ X e ω) (w.take i) u.val.1 u.val.2‖ *
            ‖value D (fun e ↦ X e ω) (w.drop (i + 1)) u.val.1 u.val.2‖ +
          ‖value D (fun e ↦ X e ω) (w.take i) u.val.2 u.val.1‖ *
            ‖value D (fun e ↦ X e ω) (w.drop (i + 1)) u.val.2 u.val.1‖) ∂P +
          16 * w.length * (Real.sqrt n)⁻¹ * ∫ ω, R ω ^ (2 * w.length) ∂P)) := by
  set e : κ × WignerCoordinateIndex n := (a, .inl u)
  have hRi₁ := hRi (w.length + 1) (by omega)
  have hi₀ := (norm_integral_trace_wignerCoordinateMatrix_mul_value_le hXm hR e hRi₁).1
  have hi₁ := (integrable_trace_mul_value_update hXm hR e).1 w hRi₁
  have hi₂ (i : Fin w.length) := ((integrable_trace_mul_value_update hXm hR e).2 (w.take i)
    (w.drop (i + 1)) (hRi _ (by grind))).const_mul (mark a (w.get i))
  have hrem := norm_integral_le_mul_integral_pow (hRi _ le_rfl)
    fun ω ↦ norm_trace_mul_value_sub_le (hR ω) e w
  simp only [show e.1 = a from rfl, show e.2 = .inl u from rfl] at hrem
  have hsub := integral_sub (hi₀.sub hi₁) (integrable_finsetSum univ fun i _ ↦ hi₂ i)
  simp only [Pi.sub_apply] at hsub
  rw [hsub, integral_sub hi₀ hi₁,
    integral_trace_mul_value_update_eq_zero hX hXm hR a u h0 hRi₁, sub_zero,
    integral_finsetSum _ fun i _ ↦ hi₂ i] at hrem
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hrem ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [integral_const_mul, ← mul_sub]
  exact (norm_mark_mul_le _ _ _).trans (norm_integral_trace_mul_mul_mul_sub_le hX hXm hR a u hs
    hRi (by simp [i.isLt.le]) (by simp))

/-- The products of corresponding entries of two words off the diagonal contribute `O(n)`. -/
private theorem sum_integral_norm_mul_norm_le
    (hXm : ∀ e, AEMeasurable (X e) P) (hR : ∀ ω, IsWordBound D (fun e ↦ X e ω) (R ω))
    {v w : List (κ ⊕ ι)} {L : ℕ} (hRi : Integrable (fun ω ↦ R ω ^ (2 * L)) P)
    (hv : v.length ≤ L) (hw : w.length ≤ L) :
    ∑ u : FinStrictUpper n, ∫ ω, (‖value D (fun e ↦ X e ω) v u.val.1 u.val.2‖ *
        ‖value D (fun e ↦ X e ω) w u.val.1 u.val.2‖ + ‖value D (fun e ↦ X e ω) v u.val.2 u.val.1‖ *
          ‖value D (fun e ↦ X e ω) w u.val.2 u.val.1‖) ∂P ≤ n * ∫ ω, R ω ^ (2 * L) ∂P := by
  have hint (j k) : Integrable (fun ω ↦ ‖value D (fun e ↦ X e ω) v j k‖ *
      ‖value D (fun e ↦ X e ω) w j k‖) P := by
    simpa only [norm_mul] using (integrable_value_apply_mul hXm hR hRi hv hw j k j k).norm
  rw [← integral_finsetSum _ fun u _ ↦ (hint _ _).fun_add (hint _ _), ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun u _ ↦ (hint _ _).fun_add (hint _ _))
    (hRi.const_mul n) fun ω ↦ le_trans ?_ (sum_sum_norm_mul_norm_le (hR ω) hv hw)
  rw [sum_sum_eq_sum_finStrictUpper_add_diag]
  exact le_add_of_nonneg_right (by positivity)

omit [Finite κ] in
/-- The products of corresponding diagonal entries of two words contribute `O(n)`. -/
private theorem norm_integral_sum_diag_le
    (hR : ∀ ω, IsWordBound D (fun e ↦ X e ω) (R ω)) {v w : List (κ ⊕ ι)} {L : ℕ}
    (hRi : Integrable (fun ω ↦ R ω ^ (2 * L)) P) (hv : v.length ≤ L) (hw : w.length ≤ L) :
    ‖∫ ω, ∑ j, value D (fun e ↦ X e ω) v j j * value D (fun e ↦ X e ω) w j j ∂P‖ ≤
      n * ∫ ω, R ω ^ (2 * L) ∂P := by
  refine norm_integral_le_mul_integral_pow hRi fun ω ↦
    le_trans ?_ (sum_sum_norm_mul_norm_le (hR ω) hv hw)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul]
  exact single_le_sum (f := fun k ↦ ‖value D (fun e ↦ X e ω) v j k‖ *
    ‖value D (fun e ↦ X e ω) w j k‖) (fun k _ ↦ by positivity) (mem_univ j)

/-- The expected product of the traces of two words, split over the positions of the entries. -/
private theorem integral_trace_mul_trace_eq
    (hXm : ∀ e, AEMeasurable (X e) P) (hR : ∀ ω, IsWordBound D (fun e ↦ X e ω) (R ω))
    {v w : List (κ ⊕ ι)} {L : ℕ} (hRi : Integrable (fun ω ↦ R ω ^ (2 * L)) P)
    (hv : v.length ≤ L) (hw : w.length ≤ L) :
    ∫ ω, (value D (fun e ↦ X e ω) v).trace * (value D (fun e ↦ X e ω) w).trace ∂P =
      ∑ u : FinStrictUpper n, ∫ ω, (value D (fun e ↦ X e ω) v u.val.2 u.val.2 *
          value D (fun e ↦ X e ω) w u.val.1 u.val.1 + value D (fun e ↦ X e ω) v u.val.1 u.val.1 *
            value D (fun e ↦ X e ω) w u.val.2 u.val.2) ∂P +
        ∫ ω, ∑ j, value D (fun e ↦ X e ω) v j j * value D (fun e ↦ X e ω) w j j ∂P := by
  have hint := integrable_value_apply_mul hXm hR hRi hv hw
  rw [← integral_finsetSum _ fun u _ ↦ (hint _ _ _ _).fun_add (hint _ _ _ _),
    ← integral_add (integrable_finsetSum _ fun u _ ↦ (hint _ _ _ _).fun_add (hint _ _ _ _))
      (integrable_finsetSum _ fun j _ ↦ hint _ _ _ _)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [Matrix.trace, Matrix.diag_apply, sum_mul_sum]
  rw [sum_sum_eq_sum_finStrictUpper_add_diag fun j k ↦
    value D (fun e ↦ X e ω) v j j * value D (fun e ↦ X e ω) w k k]
  simp only [add_comm]

/-- The numerical estimate that sums the errors of the coordinates of a matrix of size `t ^ 2`. -/
private theorem sum_error_le {t E E' s c g : ℝ} (L : ℕ) (ht : 1 ≤ t) (hE : 0 ≤ E') (hE' : E' ≤ E)
    (hs : 0 ≤ s) (hc : c ≤ t ^ 4) (hg : g ≤ t ^ 2 * E') :
    c * (8 * L ^ 2 * t⁻¹ ^ 3 * E) + L * ((t ^ 2)⁻¹ * (s * (g + c * (16 * L * t⁻¹ * E')))) +
        t ^ 2 * (2 * t⁻¹ * E) + L * ((t ^ 2)⁻¹ * (s * (t ^ 2 * E'))) ≤
      (8 * L ^ 2 + 16 * L ^ 2 * s + 2 * L * s + 2) * t * E := by
  have : 0 < t := zero_lt_one.trans_le ht
  have hE0 : 0 ≤ E := hE.trans hE'
  have hg' : g ≤ t ^ 2 * E := hg.trans (by gcongr)
  calc _ ≤ t ^ 4 * (8 * L ^ 2 * t⁻¹ ^ 3 * E) +
        L * ((t ^ 2)⁻¹ * (s * (t ^ 2 * E + t ^ 4 * (16 * L * t⁻¹ * E)))) +
          t ^ 2 * (2 * t⁻¹ * E) + L * ((t ^ 2)⁻¹ * (s * (t ^ 2 * E))) := by gcongr
    _ = (8 * L ^ 2 + 16 * L ^ 2 * s + 2) * t * E + 2 * L * s * 1 * E := by field_simp; ring
    _ ≤ (8 * L ^ 2 + 16 * L ^ 2 * s + 2) * t * E + 2 * L * s * t * E := by gcongr
    _ = _ := by ring

/-- **The approximate Schwinger–Dyson equation, in coordinates.** -/
private theorem norm_integral_trace_letter_mul_value_sub_le (hn : 0 < n) (hX : iIndepFun X P)
    (hXm : ∀ e, AEMeasurable (X e) P) (hR : ∀ ω, IsWordBound D (fun e ↦ X e ω) (R ω)) (a : κ)
    {s : ℝ} (hs0 : 0 ≤ s) (h0 : ∀ u, ∫ ω, X (a, .inl u) ω ∂P = 0)
    (hs : ∀ u, ∫ ω, ‖X (a, .inl u) ω‖ ^ 2 ∂P = s) {w : List (κ ⊕ ι)}
    (hRi : ∀ K ≤ 2 * w.length + 2, Integrable (fun ω ↦ R ω ^ K) P) :
    ‖∫ ω, (letter D (fun e ↦ X e ω) (.inl a) * value D (fun e ↦ X e ω) w).trace ∂P -
      ∑ i : Fin w.length, mark a (w.get i) * ((n : ℂ)⁻¹ * (s * ∫ ω,
        (value D (fun e ↦ X e ω) (w.take i)).trace *
          (value D (fun e ↦ X e ω) (w.drop (i + 1))).trace ∂P))‖ ≤
      (8 * w.length ^ 2 + 16 * w.length ^ 2 * s + 2 * w.length * s + 2) * Real.sqrt n *
        ∫ ω, R ω ^ (2 * w.length + 2) ∂P := by
  have hmono {K : ℕ} (hK : K ≤ 2 * w.length + 2) :
      ∫ ω, R ω ^ K ∂P ≤ ∫ ω, R ω ^ (2 * w.length + 2) ∂P :=
    integral_mono (hRi _ hK) (hRi _ le_rfl) fun ω ↦ pow_le_pow_right₀ (hR ω).one_le hK
  have hRi₁ := hRi (w.length + 1) (by omega)
  have hRi₂ := hRi (2 * w.length) (by omega)
  have htk (i : Fin w.length) : (w.take i).length ≤ w.length := by simp [i.isLt.le]
  have hdr (i : Fin w.length) : (w.drop (i + 1)).length ≤ w.length := by simp
  have hsplit : ∫ ω, (letter D (fun e ↦ X e ω) (.inl a) * value D (fun e ↦ X e ω) w).trace ∂P =
      ∑ u, ∫ ω, (wignerCoordinateMatrix (.inl u) (X (a, .inl u) ω) *
        value D (fun e ↦ X e ω) w).trace ∂P +
      ∑ j, ∫ ω, (wignerCoordinateMatrix (.inr j) (X (a, .inr j) ω) *
        value D (fun e ↦ X e ω) w).trace ∂P := by
    simp only [letter, Sum.elim_inl, sum_mul, trace_sum]
    rw [integral_finsetSum _ fun k _ ↦
      (norm_integral_trace_wignerCoordinateMatrix_mul_value_le hXm hR (a, k) hRi₁).1,
      Fintype.sum_sum_type]
  -- The errors of the coordinates above the diagonal, and the diagonal coordinates.
  have hoff := (norm_sum_le univ _).trans (sum_le_sum fun u _ ↦
    norm_integral_trace_wignerCoordinateMatrix_mul_value_sub_le hX hXm hR a u (h0 u) (hs u) hRi)
  have hdiag := (norm_sum_le univ _).trans (sum_le_sum fun j _ ↦
    (norm_integral_trace_wignerCoordinateMatrix_mul_value_le hXm hR (a, .inr j) hRi₁).2.trans
      (mul_le_mul_of_nonneg_left (hmono (by omega)) (by positivity)))
  -- The diagonal terms missing from the products of traces.
  have hmiss : ‖∑ i : Fin w.length, mark a (w.get i) * ((n : ℂ)⁻¹ * (s * ∫ ω,
      ∑ j, value D (fun e ↦ X e ω) (w.take i) j j *
        value D (fun e ↦ X e ω) (w.drop (i + 1)) j j ∂P))‖ ≤
      ∑ _i : Fin w.length, (n : ℝ)⁻¹ * (s * (n * ∫ ω, R ω ^ (2 * w.length) ∂P)) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ (norm_mark_mul_le _ _ _).trans ?_)
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_of_nonneg hs0]
    gcongr
    exact norm_integral_sum_diag_le hR hRi₂ (htk i) (hdr i)
  have hsum := norm_sub_le_of_le (norm_add_le_of_le hoff hdiag) hmiss
  refine (congrArg norm ?_).trans_le (hsum.trans ?_)
  · rw [hsplit]
    simp only [fun i ↦ integral_trace_mul_trace_eq hXm hR hRi₂ (htk i) (hdr i), sum_sub_distrib,
      mul_add, mul_sum, sum_add_distrib]
    rw [sum_comm]
    ring
  · refine le_trans ?_ (sum_error_le w.length (Real.one_le_sqrt.2 (by exact_mod_cast hn))
      (integral_nonneg fun ω ↦ pow_nonneg (hR ω).nonneg _) (hmono (Nat.le_add_right _ 2)) hs0
        (card_finStrictUpper_le_sqrt_pow n) le_rfl)
    rw [Real.sq_sqrt n.cast_nonneg, sum_add_distrib, sum_comm]
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hγ := (sum_le_sum fun (i : Fin w.length) (_ : i ∈ univ) ↦
      sum_integral_norm_mul_norm_le hXm hR hRi₂ (htk i) (hdr i)).trans_eq (sum_const _)
    have hn0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
    refine (add_le_add_left (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add_left hγ _) hs0) hn0) _) _) _).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

omit [Finite κ] in
/-- **The variance bound, in coordinates.** -/
private theorem integral_norm_trace_value_sub_integral_sq_le [Fintype κ] (hX : iIndepFun X P)
    (hXm : ∀ e, AEMeasurable (X e) P) (hR : ∀ ω, IsWordBound D (fun e ↦ X e ω) (R ω))
    {w : List (κ ⊕ ι)} (hRi : ∀ K ≤ 4 * w.length + 2, Integrable (fun ω ↦ R ω ^ K) P) :
    ∫ ω, ‖(value D (fun e ↦ X e ω) w).trace -
        ∫ ω', (value D (fun e ↦ X e ω') w).trace ∂P‖ ^ 2 ∂P ≤
      4 * w.length ^ 2 * (1 + 8 * Fintype.card κ * w.length ^ 2) *
        ∫ ω, R ω ^ (4 * w.length + 2) ∂P := by
  have hF : Continuous fun x : κ × WignerCoordinateIndex n → ℂ ↦ (value D x w).trace :=
    (continuous_value w).matrix_trace
  have hupd (e : κ × WignerCoordinateIndex n) :
      Continuous fun x : κ × WignerCoordinateIndex n → ℂ ↦ update x e 0 :=
    continuous_id.update e continuous_const
  -- The trace of a word is square integrable, also with a coordinate frozen at zero.
  have hL {G : (κ × WignerCoordinateIndex n → ℂ) → ℂ} (hG : Continuous G)
      (hb : ∀ ω, ‖G fun e ↦ X e ω‖ ≤ n * R ω ^ w.length) : MemLp (fun ω ↦ G fun e ↦ X e ω) 2 P := by
    have hGm : AEStronglyMeasurable (fun ω ↦ G fun e ↦ X e ω) P :=
      (hG.measurable.comp_aemeasurable (aemeasurable_pi_iff.2 hXm)).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hGm).2 <|
      ((hRi (w.length * 2) (by omega)).const_mul ((n : ℝ) ^ 2)).mono' (hGm.norm.pow 2)
        (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hb ω) 2).trans_eq (by ring)
  have htr {A : Matrix (Fin n) (Fin n) ℂ} {r : ℝ} (hA : ‖A‖ ≤ r) : ‖A.trace‖ ≤ n * r := by
    refine (norm_trace_le_card_mul_l2_opNorm A).trans ?_
    rw [Fintype.card_fin]
    gcongr
  have hF₂ := hL hF fun ω ↦ htr (norm_value_le (hR ω) le_rfl)
  have hF₂' (e) := hL (hF.comp (hupd e)) fun ω ↦ htr (norm_value_update_le (hR ω) e le_rfl)
  have hint (e : κ × WignerCoordinateIndex n) : Integrable (fun ω ↦
      ‖(value D (fun e ↦ X e ω) w).trace -
        (value D (update (fun e ↦ X e ω) e 0) w).trace‖ ^ 2) P :=
    (hF₂.sub (hF₂' e)).integrable_norm_pow two_ne_zero
  calc _ ≤ ∑ e, ∫ ω, ‖(value D (fun e ↦ X e ω) w).trace -
        (value D (update (fun e ↦ X e ω) e 0) w).trace‖ ^ 2 ∂P :=
        hX.integral_norm_sub_integral_sq_le_sum_update hXm hF.measurable hF₂ 0 hF₂'
    _ = ∫ ω, ∑ e, ‖(value D (fun e ↦ X e ω) w).trace -
        (value D (update (fun e ↦ X e ω) e 0) w).trace‖ ^ 2 ∂P :=
        (integral_finsetSum _ fun e _ ↦ hint e).symm
    _ ≤ ∫ ω, 4 * w.length ^ 2 * (1 + 8 * Fintype.card κ * w.length ^ 2) *
          R ω ^ (4 * w.length + 2) ∂P :=
        integral_mono (integrable_finsetSum _ fun e _ ↦ hint e) ((hRi _ le_rfl).const_mul _)
          fun ω ↦ sum_norm_trace_value_sub_sq_le (hR ω) w
    _ = _ := integral_const_mul _ _

end Expectation

section Wigner

variable {Ω κ ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
  {ξ : κ → StrictUpper → Ω → ℂ} {η : κ → ℕ → Ω → ℝ} {D : ι → Matrix (Fin n) (Fin n) ℂ}
  {M : Ω → ℝ}

/-- The coordinates of the Wigner matrices of size `n` of a family. -/
private def coordinates (ξ : κ → StrictUpper → Ω → ℂ) (η : κ → ℕ → Ω → ℝ)
    (e : κ × WignerCoordinateIndex n) (ω : Ω) : ℂ :=
  Sum.elim (ξ e.1) (fun i ω ↦ (η e.1 i ω : ℂ)) (wignerCoordinateIndex n e.2) ω

omit [MeasurableSpace Ω] in
private theorem coordinates_inl (a : κ) (u : FinStrictUpper n) (ω : Ω) :
    coordinates ξ η (a, .inl u) ω = ξ a u.toStrictUpper ω := by
  simp [coordinates]

omit [MeasurableSpace Ω] in
private theorem coordinates_inr (a : κ) (i : Fin n) (ω : Ω) :
    coordinates ξ η (a, .inr i) ω = η a i ω := by
  simp [coordinates]

omit [MeasurableSpace Ω] in
private theorem letter_coordinates (ω : Ω) :
    letter D (fun e ↦ coordinates ξ η e ω) =
      Sum.elim (fun a ↦ wignerMatrix (ξ a) (η a) n ω) D := by
  funext l
  cases l with
  | inl a =>
    simp only [letter, Sum.elim_inl, wignerMatrix_eq_sum_wignerCoordinateMatrix,
      Fintype.sum_sum_type, Sum.elim_inr, coordinates_inl, coordinates_inr]
  | inr j => rfl

private theorem iIndepFun_coordinates
    (hindep : iIndepFun
      (fun r : κ × (StrictUpper ⊕ ℕ) ↦ Sum.elim (ξ r.1) (fun i ω ↦ (η r.1 i ω : ℂ)) r.2) P) :
    iIndepFun (coordinates (n := n) ξ η) P :=
  hindep.precomp (g := Prod.map id (wignerCoordinateIndex n))
    (injective_id.prodMap (wignerCoordinateIndex_injective n))

omit [MeasurableSpace Ω] in
/-- Three times a common bound of the coordinates and of the matrices bounds all the letters, also
with one coordinate frozen at zero. -/
private theorem isWordBound_coordinates [DecidableEq κ] {ω : Ω} {r : ℝ} (h1 : 1 ≤ r)
    (hξ : ∀ a (u : FinStrictUpper n), ‖ξ a u.toStrictUpper ω‖ ≤ r)
    (hη : ∀ a (i : Fin n), ‖η a i ω‖ ≤ r) (hW : ∀ a, ‖wignerMatrix (ξ a) (η a) n ω‖ ≤ r)
    (hD : ∀ j, ‖D j‖ ≤ r) : IsWordBound D (fun e ↦ coordinates ξ η e ω) (3 * r) := by
  have hc (e : κ × WignerCoordinateIndex n) : ‖coordinates ξ η e ω‖ ≤ r := by
    obtain ⟨a, u | i⟩ := e
    · simpa only [coordinates_inl] using hξ a u
    · simpa only [coordinates_inr, Complex.norm_real] using hη a i
  have hl (l : κ ⊕ ι) : ‖letter D (fun e ↦ coordinates ξ η e ω) l‖ ≤ r := by
    rw [letter_coordinates]
    exact l.rec hW hD
  refine ⟨by linarith, fun e ↦ (hc e).trans (by linarith), fun l ↦ (hl l).trans (by linarith),
    fun e l ↦ ?_⟩
  have h := norm_le_norm_add_norm_sub' (letter D (update (fun e ↦ coordinates ξ η e ω) e 0) l)
    (letter D (fun e ↦ coordinates ξ η e ω) l)
  rw [norm_sub_rev, letter_sub_letter_update] at h
  have hΔ : ‖wignerCoordinateMatrix e.2 (coordinates ξ η e ω)‖ ≤ 2 * 1 * r :=
    (l2_opNorm_wignerCoordinateMatrix_le _ _).trans (by
      gcongr
      exacts [inv_sqrt_le_one n, hc e])
  linarith [hl l, norm_mark_smul_le e.1 l (wignerCoordinateMatrix e.2 (coordinates ξ η e ω))]

private theorem aemeasurable_coordinates (hξm : ∀ a ij, AEMeasurable (ξ a ij) P)
    (hηm : ∀ a i, AEMeasurable (η a i) P) (e : κ × WignerCoordinateIndex n) :
    AEMeasurable (coordinates ξ η e) P :=
  aemeasurable_sumElim_ofReal (hξm e.1) (hηm e.1) (wignerCoordinateIndex n e.2)

/-- Three times a random variable `M ≥ 1` has finite moments of all orders up to that of a finite
moment of `M`. -/
private theorem integrable_three_mul_pow [IsFiniteMeasure P] (hM : ∀ ω, 1 ≤ M ω) {N : ℕ}
    (hMi : Integrable (fun ω ↦ M ω ^ N) P) {K : ℕ} (hK : K ≤ N) :
    Integrable (fun ω ↦ (3 * M ω) ^ K) P := by
  have hM0 (ω : Ω) : 0 ≤ M ω := zero_le_one.trans (hM ω)
  rcases eq_or_ne N 0 with rfl | hN
  · simp [Nat.le_zero.1 hK]
  have hm : AEMeasurable M P := (hMi.aemeasurable.pow_const (N : ℝ)⁻¹).congr
    (.of_forall fun ω ↦ Real.pow_rpow_inv_natCast (hM0 ω) hN)
  have h := integrable_norm_pow_of_le hm.aestronglyMeasurable hK
    (by simpa only [Real.norm_of_nonneg (hM0 _)] using hMi)
  simpa only [Real.norm_of_nonneg (hM0 _), mul_pow] using h.const_mul (3 ^ K)

variable [DecidableEq κ]
  (hindep : iIndepFun
    (fun r : κ × (StrictUpper ⊕ ℕ) ↦ Sum.elim (ξ r.1) (fun i ω ↦ (η r.1 i ω : ℂ)) r.2) P)
  (hξm : ∀ a ij, AEMeasurable (ξ a ij) P) (hηm : ∀ a i, AEMeasurable (η a i) P)
  (hM : ∀ ω, 1 ≤ M ω) (hMξ : ∀ a (u : FinStrictUpper n) ω, ‖ξ a u.toStrictUpper ω‖ ≤ M ω)
  (hMη : ∀ a (i : Fin n) ω, ‖η a i ω‖ ≤ M ω)
  (hMW : ∀ a ω, ‖wignerMatrix (ξ a) (η a) n ω‖ ≤ M ω) (hMD : ∀ j ω, ‖D j‖ ≤ M ω)

include hindep hξm hηm hM hMξ hMη hMW hMD

/-- **The approximate Schwinger–Dyson equation of Wigner matrices and deterministic matrices.** Let
the entries of a finite family of infinite Wigner arrays be jointly independent, and let the
strictly upper entries of the array `a` be centred, of second absolute moment `s a`. Let `D j` be
deterministic matrices of size `n`, and let `M ≥ 1` be a random variable that bounds the entries of
the Wigner matrices of size `n` before normalization, the operator norms of these matrices and those
of the `D j`. For a word `w` of length `L` in the matrices of both families, if `M` has a finite
moment of order `2L + 2`, then the expected normalized trace of `W_a w` differs from
`∑ s a E[tr_n u tr_n v]`, summed over the factorizations `w = u W_a v`, by at most
`n^(-1/2) (8 L² + 16 L² s a + 2 L s a + 2) E[(3M)^(2L+2)]`.

This is the equation `IsSemicircularSystem.apply_mul_list_prod` of a semicircular system of
covariance `diagonal s` free from another family, up to an error `O(n^(-1/2))`. The entries need not
be identically distributed, and the diagonal entries need not be centred. -/
theorem norm_integral_normalized_trace_wignerMatrix_mul_list_prod_sub_le [Finite κ] {s : κ → ℝ}
    {a : κ} (hξzero : ∀ ij, ∫ ω, ξ a ij ω ∂P = 0) (hξsq : ∀ ij, ∫ ω, ‖ξ a ij ω‖ ^ 2 ∂P = s a)
    {w : List (κ ⊕ ι)} (hMi : Integrable (fun ω ↦ M ω ^ (2 * w.length + 2)) P) :
    ‖∫ ω, (n : ℂ)⁻¹ * (wignerMatrix (ξ a) (η a) n ω *
          (w.map (Sum.elim (fun b ↦ wignerMatrix (ξ b) (η b) n ω) D)).prod).trace ∂P -
        ∑ i : Fin w.length,
          Sum.elim (fun b ↦ diagonal (fun c ↦ (s c : ℂ)) a b) 0 (w.get i) *
            ∫ ω, (n : ℂ)⁻¹ * ((w.take i).map (Sum.elim (fun b ↦ wignerMatrix (ξ b) (η b) n ω)
                D)).prod.trace *
              ((n : ℂ)⁻¹ * ((w.drop (i + 1)).map (Sum.elim (fun b ↦ wignerMatrix (ξ b) (η b) n ω)
                D)).prod.trace) ∂P‖ ≤
      (Real.sqrt n)⁻¹ * ((8 * w.length ^ 2 + 16 * w.length ^ 2 * s a + 2 * w.length * s a + 2) *
        ∫ ω, (3 * M ω) ^ (2 * w.length + 2) ∂P) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : 0 ≤ s a := hξsq ⟨(0, 1), zero_lt_one⟩ ▸ integral_nonneg fun _ ↦ by positivity
  have := hindep.isProbabilityMeasure
  have h := norm_integral_trace_letter_mul_value_sub_le hn (iIndepFun_coordinates hindep)
    (aemeasurable_coordinates hξm hηm) (fun ω ↦ isWordBound_coordinates (hM ω)
      (fun a u ↦ hMξ a u ω) (fun a i ↦ hMη a i ω) (fun a ↦ hMW a ω) fun j ↦ hMD j ω) a hs
    (fun u ↦ by simpa only [coordinates_inl] using hξzero _)
    (fun u ↦ by simpa only [coordinates_inl] using hξsq _)
    fun _ ↦ integrable_three_mul_pow hM hMi
  simp only [value, letter_coordinates, Sum.elim_inl] at h
  have : (n : ℝ) ≠ 0 := by positivity
  have hmark (l : κ ⊕ ι) : Sum.elim (fun b ↦ diagonal (fun c ↦ (s c : ℂ)) a b) 0 l =
      mark a l * s a := by
    rcases l with b | j
    · simp only [mark, Sum.elim_inl, diagonal_apply, ite_mul, one_mul, zero_mul]
    · simp [mark]
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n : ℝ)⁻¹)
  rw [← Complex.norm_natCast (n := n), ← norm_inv, ← norm_mul, mul_sub, mul_sum] at h'
  refine (congrArg norm ?_).trans_le (h'.trans_eq ?_)
  · rw [integral_const_mul]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hmark]
    simp only [mul_mul_mul_comm ((n : ℂ)⁻¹), integral_const_mul]
    ring
  · rw [norm_inv, Complex.norm_natCast]
    have : (n : ℝ)⁻¹ * Real.sqrt n = (Real.sqrt n)⁻¹ := by
      rw [← inv_sqrt_mul_inv_sqrt, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    rw [← this]
    ring

omit [DecidableEq κ] in
/-- **The variance of the normalized trace of a word in Wigner matrices and deterministic
matrices.** Under the independence and domination hypotheses of
`TauCeti.norm_integral_normalized_trace_wignerMatrix_mul_list_prod_sub_le`, if `M` has a finite
moment of order `4L + 2`, then the variance of the normalized trace of a word of length `L` is at
most `n⁻² 4 L² (1 + 8 |κ| L²) E[(3M)^(4L+2)]`. -/
theorem integral_norm_normalized_trace_list_prod_sub_integral_sq_le [Fintype κ]
    {w : List (κ ⊕ ι)} (hMi : Integrable (fun ω ↦ M ω ^ (4 * w.length + 2)) P) :
    ∫ ω, ‖(n : ℂ)⁻¹ * (w.map (Sum.elim (fun b ↦ wignerMatrix (ξ b) (η b) n ω) D)).prod.trace -
        ∫ ω', (n : ℂ)⁻¹ *
          (w.map (Sum.elim (fun b ↦ wignerMatrix (ξ b) (η b) n ω') D)).prod.trace ∂P‖ ^ 2 ∂P ≤
      (n : ℝ)⁻¹ ^ 2 * (4 * w.length ^ 2 * (1 + 8 * Fintype.card κ * w.length ^ 2) *
        ∫ ω, (3 * M ω) ^ (4 * w.length + 2) ∂P) := by
  classical
  have := hindep.isProbabilityMeasure
  have h := integral_norm_trace_value_sub_integral_sq_le (iIndepFun_coordinates hindep)
    (aemeasurable_coordinates hξm hηm) (fun ω ↦ isWordBound_coordinates (hM ω)
      (fun a u ↦ hMξ a u ω) (fun a i ↦ hMη a i ω) (fun a ↦ hMW a ω) fun j ↦ hMD j ω)
    fun _ ↦ integrable_three_mul_pow hM hMi
  simp only [value, letter_coordinates] at h
  simpa only [integral_const_mul, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast,
    mul_pow] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n : ℝ)⁻¹ ^ 2)

end Wigner

end TauCeti
