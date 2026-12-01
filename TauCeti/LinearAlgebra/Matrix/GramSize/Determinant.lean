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

A size for a Gram matrix controls sums of at most one more than the cardinality of the ambient
index type `ι`, rather than arbitrary sums. Expanding a determinant along one row at a time
therefore gives a linear bound in the order of the minor, without summing over all permutations
at once. For a matrix of order `k` whose entries have size `i`, the determinant has size
`k * (i + 1)` provided `k` is at most one more than the cardinality of the ambient index type `ι`.

Applied to the matrix of pairings of two families of short vectors, this bounds every
minor of that matrix. In particular, pairings of vectors of size one have minors of order
`k` of size `6 * k`. These are the determinants used to recover dual vectors by Cramer's
rule when comparing two frames in a hermitian space.

The row-by-row determinant induction follows `New.Floors.Size.det_mem_ofSize` in
`src/New/Spanning/Frames/Lengths.lean`, and the application to pairs of frames follows the
determinant step of `New.Floors.Size.leadingMinor_mem_ofSize` in
`src/New/Spanning/Frames/TwoGauges.lean`, both of [ShortProof],
https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
The proof here uses Mathlib's Laplace expansion.
-/

public section

open Matrix

namespace TauCeti.GramSize

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [StarRing A]
  {J : Matrix ι ι A} (S : GramSize J)

/-- A determinant of order `k` with entries of size `i` has size `k * (i + 1)`.
The order may be at most one more than the cardinality of the ambient index type `ι` used in the
size's sum axiom. This is the `Fin`-indexed induction behind `det_mem`. -/
private theorem det_fin_mem {k i : ℕ} (hk : k ≤ Fintype.card ι + 1)
    {M : Matrix (Fin k) (Fin k) A} (hM : M ∈ S.matsOfSize i) :
    M.det ∈ S.ofSize (k * (i + 1)) := by
  induction k with
  | zero => simpa only [det_fin_zero, zero_mul] using S.one_mem 0
  | succ k ih =>
    rw [det_succ_row_zero]
    have hterm (j : Fin (k + 1)) :
        M 0 j * (M.submatrix Fin.succ j.succAbove).det ∈
          S.ofSize (i + k * (i + 1)) :=
      S.mul_mem ((S.mem_matsOfSize.mp hM) 0 j)
        (ih (by omega) (S.mem_matsOfSize.mpr fun a b ↦ by
          simpa only [Matrix.submatrix_apply] using
            (S.mem_matsOfSize.mp hM) a.succ (j.succAbove b)))
    have hsum := S.sum_mem Finset.univ
      (fun j : Fin (k + 1) ↦ (-1) ^ (j : ℕ) * M 0 j *
        (M.submatrix Fin.succ j.succAbove).det) (by simpa using hk)
      (fun j _ ↦ by
        rcases neg_one_pow_eq_or A (j : ℕ) with h | h
        · simpa [h] using hterm j
        · simpa [h] using hterm j)
    convert hsum using 1
    congr 1
    ring

/-- A determinant with entries of size `i` has size `#κ * (i + 1)`, whenever its
order is at most one more than the cardinality of the ambient index type `ι`. This includes the
empty determinant. -/
theorem det_mem {κ : Type*} [Fintype κ] [DecidableEq κ] {i : ℕ}
    (hκ : Fintype.card κ ≤ Fintype.card ι + 1) {M : Matrix κ κ A}
    (hM : M ∈ S.matsOfSize i) : M.det ∈ S.ofSize (Fintype.card κ * (i + 1)) := by
  rw [← det_submatrix_equiv_self (Fintype.equivFin κ).symm M]
  refine S.det_fin_mem hκ (S.mem_matsOfSize.mpr fun a b ↦ ?_)
  simpa only [submatrix_apply] using
    (S.mem_matsOfSize.mp hM) ((Fintype.equivFin κ).symm a) ((Fintype.equivFin κ).symm b)

/-- The pairing determinant of two `κ`-indexed families of vectors, of sizes `i` and `j`, has
size `#κ * (i + j + 4)`. A square minor of the pairing matrix of two larger families is the
pairing determinant of its selected row and column families, indexed by a common `κ`. Such a
determinant vanishes whenever `#κ > #ι`, which covers the orders beyond the bound for `det_mem`.
No independence of either family is required. -/
theorem det_pairing_mem {κ : Type*} [Fintype κ] [DecidableEq κ] {i j : ℕ}
    {v w : κ → ι → A}
    (hv : ∀ c, v c ∈ S.vecsOfSize i) (hw : ∀ c, w c ∈ S.vecsOfSize j) :
    (Matrix.of fun c d ↦ star (v c) ⬝ᵥ J *ᵥ w d).det ∈
      S.ofSize (Fintype.card κ * (i + j + 4)) := by
  by_cases hκ : Fintype.card κ ≤ Fintype.card ι + 1
  · have h := S.det_mem hκ (M := Matrix.of fun c d ↦ star (v c) ⬝ᵥ J *ᵥ w d)
      (S.mem_matsOfSize.mpr fun c d ↦ by
        simpa only [Matrix.of_apply] using S.star_dotProduct_mulVec_mem (hv c) (hw d))
    simpa only [Nat.add_assoc] using h
  · let V : Matrix ι κ A := (Matrix.of v)ᵀ
    let W : Matrix ι κ A := (Matrix.of w)ᵀ
    have hfactor : (Matrix.of fun c d ↦ star (v c) ⬝ᵥ J *ᵥ w d) = Vᴴ * (J * W) := by
      rw [← Matrix.mul_assoc]
      ext c d
      rw [Matrix.conjTranspose_mul_mul_apply, of_apply]
      simp only [V, W, Matrix.col_transpose, Matrix.row_of]
    rw [hfactor, det_mul_eq_zero_of_card_lt Vᴴ (J * W) (by omega)]
    exact S.zero_mem _

end TauCeti.GramSize
