/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GramSize.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Determinants of matrices of bounded size

A size for a Gram matrix controls bounded sums rather than arbitrary sums. Expanding one row
at a time gives a determinant bound in terms of individual row and column budgets, using that
one entry of each row and column contributes to a determinant term. This is useful for pairing
minors when one frame vector requires a larger bound than all the others.

The row-by-row determinant induction follows `New.Floors.Size.det_mem_ofSize` in
`src/New/Spanning/Frames/Lengths.lean`, and the application to pairs of frames follows the
determinant step of `New.Floors.Size.leadingMinor_mem_ofSize` in
`src/New/Spanning/Frames/TwoGauges.lean`, both of [grh-lean],
https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
The proof here uses Mathlib's Laplace expansion.
-/

public section

open Matrix

namespace TauCeti.GramSize

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [StarRing A]
  {J : Matrix ι ι A} (S : GramSize J)

/-- The `Fin`-indexed induction for the row and column determinant bound. -/
private theorem det_fin_mem_of_row_col_sizes {k : ℕ} (hk : k ≤ Fintype.card ι + 1)
    (r c : Fin k → ℕ) {M : Matrix (Fin k) (Fin k) A}
    (hM : ∀ a b, M a b ∈ S.ofSize (r a + c b)) :
    M.det ∈ S.ofSize ((∑ a, r a) + (∑ b, c b) + (k - 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simpa [Matrix.det_fin_one] using hM 0 0
    | succ k =>
      rw [det_succ_row_zero]
      have hterm (j : Fin (k + 2)) :
          M 0 j * (M.submatrix Fin.succ j.succAbove).det ∈
            S.ofSize ((∑ a, r a) + (∑ b, c b) + k) := by
        have hm := ih (by omega) (r ∘ Fin.succ) (c ∘ j.succAbove)
          (M := M.submatrix Fin.succ j.succAbove) (fun a b ↦ hM a.succ (j.succAbove b))
        have h := S.mul_mem (hM 0 j) hm
        rw [Fin.sum_univ_succ r, Fin.sum_univ_succAbove c j]
        exact S.mem_of_le h (by simp only [Function.comp_apply]; omega)
      have hsum := S.sum_mem Finset.univ
        (fun j : Fin (k + 2) ↦ (-1) ^ (j : ℕ) * M 0 j *
          (M.submatrix Fin.succ j.succAbove).det) (by simpa using hk)
        (fun j _ ↦ by
          rcases neg_one_pow_eq_or A (j : ℕ) with h | h <;> simpa [h] using hterm j)
      rw [show k + 1 + 1 - 1 = k + 1 by omega]
      simpa only [Nat.add_assoc] using hsum

/-- If entry `(a, b)` has size `r a + c b`, the determinant has size the sum of the
row and column budgets plus `#κ - 1`. The order of the matrix must fit the bounded-sum axiom. -/
theorem det_mem_of_row_col_sizes {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card κ ≤ Fintype.card ι + 1) (r c : κ → ℕ) {M : Matrix κ κ A}
    (hM : ∀ a b, M a b ∈ S.ofSize (r a + c b)) :
    M.det ∈ S.ofSize ((∑ a, r a) + (∑ b, c b) + (Fintype.card κ - 1)) := by
  let e := (Fintype.equivFin κ).symm
  rw [← det_submatrix_equiv_self e M, ← e.sum_comp r, ← e.sum_comp c]
  exact S.det_fin_mem_of_row_col_sizes hκ (r ∘ e) (c ∘ e) (fun a b ↦ hM (e a) (e b))

/-- A determinant with entries of size `i` has size `#κ * (i + 1)`, whenever its
order is at most one more than the cardinality of the ambient index type `ι`. This includes the
empty determinant. -/
theorem det_mem {κ : Type*} [Fintype κ] [DecidableEq κ] {i : ℕ}
    (hκ : Fintype.card κ ≤ Fintype.card ι + 1) {M : Matrix κ κ A}
    (hM : M ∈ S.matsOfSize i) : M.det ∈ S.ofSize (Fintype.card κ * (i + 1)) := by
  refine S.mem_of_le (S.det_mem_of_row_col_sizes hκ (fun _ ↦ i) (fun _ ↦ 0) ?_) ?_
  · simpa using S.mem_matsOfSize.mp hM
  · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.cast_id, mul_zero, add_zero,
      Nat.mul_add, mul_one]
    omega

/-- **Cramer's rule in sizes.** If a square matrix `N` of determinant `1` and the row `x N` have
size `d`, then `x` has size `(d + 1) * #κ`, provided `#κ ≤ #ι + 1`. -/
theorem mem_vecsOfSize_of_vecMul_mem_vecsOfSize {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card κ ≤ Fintype.card ι + 1) {N : Matrix κ κ A} (hN : N.det = 1)
    {d : ℕ} (hNd : N ∈ S.matsOfSize d) {x : κ → A} (hx : x ᵥ* N ∈ S.vecsOfSize d) :
    x ∈ S.vecsOfSize ((d + 1) * Fintype.card κ) := by
  refine S.mem_vecsOfSize.2 fun b ↦ ?_
  have h : x b = (N.updateRow b (x ᵥ* N)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← mulVec_transpose, mulVec_mulVec,
      adjugate_mul, det_transpose, hN, one_smul, one_mulVec]
  rw [h, mul_comm]
  refine S.det_mem hκ (S.mem_matsOfSize.2 fun a c ↦ ?_)
  rw [updateRow_apply]
  split_ifs
  · exact S.mem_vecsOfSize.1 hx c
  · exact S.mem_matsOfSize.1 hNd a c

/-- Bounds for individual columns bound the determinant of their pairings against a matrix
of bounded size. Orders larger than the ambient dimension cause no problem: their pairing
matrices factor through the ambient space and have determinant zero. -/
theorem det_conjTranspose_mul_mul_mem_of_col_sizes {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix ι ι A} {F G : Matrix ι κ A} {s : ℕ} {r c : κ → ℕ}
    (hB : B ∈ S.matsOfSize s) (hF : ∀ a, F.col a ∈ S.vecsOfSize (r a))
    (hG : ∀ b, G.col b ∈ S.vecsOfSize (c b)) :
    (Fᴴ * (B * G)).det ∈ S.ofSize
      ((∑ a, r a) + (∑ b, c b) + Fintype.card κ * (s + 2) + (Fintype.card κ - 1)) := by
  by_cases hκ : Fintype.card κ ≤ Fintype.card ι + 1
  · have h := S.det_mem_of_row_col_sizes hκ (fun a ↦ r a + (s + 2)) c
      (M := Fᴴ * (B * G)) (fun a b ↦ by
        have ha := (S.star_mem_vecsOfSize_iff).mpr (hF a)
        have hb := S.mulVec_mem_vecsOfSize hB (hG b)
        rw [← Matrix.mul_assoc, Matrix.conjTranspose_mul_mul_apply]
        exact S.mem_of_le (S.dotProduct_mem ha hb) (by omega))
    refine S.mem_of_le h (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Nat.cast_id]
    ring
  · rw [det_mul_eq_zero_of_card_lt _ _ (by omega)]
    exact S.zero_mem _

/-- The pairing determinant of two `κ`-indexed families of vectors, of sizes `i` and `j`, has
size `#κ * (i + j + 4)`. A square minor of the pairing matrix of two larger families is the
pairing determinant of its selected row and column families, indexed by a common `κ`. -/
theorem det_pairing_mem {κ : Type*} [Fintype κ] [DecidableEq κ] {i j : ℕ}
    {v w : κ → ι → A}
    (hv : ∀ c, v c ∈ S.vecsOfSize i) (hw : ∀ c, w c ∈ S.vecsOfSize j) :
    (Matrix.of fun c d ↦ star (v c) ⬝ᵥ J *ᵥ w d).det ∈
      S.ofSize (Fintype.card κ * (i + j + 4)) := by
  let V : Matrix ι κ A := (Matrix.of v)ᵀ
  let W : Matrix ι κ A := (Matrix.of w)ᵀ
  have hfactor : (Matrix.of fun c d ↦ star (v c) ⬝ᵥ J *ᵥ w d) = Vᴴ * (J * W) := by
    rw [← Matrix.mul_assoc]
    ext c d
    rw [Matrix.conjTranspose_mul_mul_apply, of_apply]
    simp only [V, W, Matrix.col_transpose, Matrix.row_of]
  rw [hfactor]
  refine S.mem_of_le (S.det_conjTranspose_mul_mul_mem_of_col_sizes
    (F := V) (G := W) (r := fun _ ↦ i) (c := fun _ ↦ j) S.gram_mem_matsOfSize hv hw) ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_add]
  omega

end TauCeti.GramSize
