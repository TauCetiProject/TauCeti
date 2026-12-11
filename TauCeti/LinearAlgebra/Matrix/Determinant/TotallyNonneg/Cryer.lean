/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import TauCeti.LinearAlgebra.Matrix.LU

import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Determinant.DesnanotJacobi

/-!
# Cryer's leading-minor lemma for totally nonnegative matrices

If `A` is a totally nonnegative square matrix over a strictly ordered commutative ring and
`det A ≠ 0`, then every leading principal minor of `A` is strictly positive. This is the basic
nonsingularity step for the Gauss / bidiagonal factorization of invertible totally nonnegative
matrices (Cryer 1973, 1976).

## Main results

* `Matrix.IsTotallyNonneg.det_nonneg`: the determinant of a finite square totally nonnegative
  matrix is nonnegative.
* `Matrix.leadingMinor_pos_of_isTotallyNonneg`: every leading principal minor of a totally
  nonnegative matrix with nonzero determinant over a strictly ordered commutative ring is strictly
  positive.

## References

* C. W. Cryer, *The LU-factorization of totally positive matrices*, Linear Algebra Appl. **7**
  (1973), 83–92.
* C. W. Cryer, *Some properties of totally positive matrices*, Linear Algebra Appl. **15**
  (1976), 1–25.
* S. Fomin and A. Zelevinsky, *Total Positivity: Tests and Parametrizations*, Math. Intelligencer
  **22** (2000), Lemma 15.
-/

public section

namespace Matrix

/-- The determinant of a finite square totally nonnegative matrix is nonnegative. -/
protected lemma IsTotallyNonneg.det_nonneg {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [CommRing R] [PartialOrder R] {M : Matrix ι ι R}
    (hM : M.IsTotallyNonneg) : 0 ≤ M.det := by
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  have h := hM e.strictMono e.strictMono
  rw [← det_submatrix_equiv_self e.toEquiv M]
  simpa using h

/-- For an `(n + 2) × (n + 2)` totally nonnegative matrix with nonzero determinant over a strictly
ordered commutative ring, the leading `(n + 1) × (n + 1)` principal minor is strictly positive. -/
private theorem det_submatrix_succAbove_last_pos {R : Type*} [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {A : Matrix (Fin (n + 2)) (Fin (n + 2)) R}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) :
    0 < (A.submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove).det := by
  set L : Fin (n + 2) := Fin.last (n + 1)
  have hnonneg (a b : Fin (n + 2)) : 0 ≤ (A.submatrix a.succAbove b.succAbove).det :=
    hA (Fin.strictMono_succAbove a) (Fin.strictMono_succAbove b)
  refine lt_of_le_of_ne' (hnonneg L L) ?_
  intro hL
  have hi_ex : ∃ i : Fin (n + 2), (A.submatrix i.succAbove L.succAbove).det ≠ 0 := by
    by_contra! hzero
    apply hdet
    rw [det_succ_column A L]
    exact Finset.sum_eq_zero fun i _ => by simp [hzero i]
  have hj_ex : ∃ j : Fin (n + 2), (A.submatrix L.succAbove j.succAbove).det ≠ 0 := by
    by_contra! hzero
    apply hdet
    rw [det_succ_row A L]
    exact Finset.sum_eq_zero fun j _ => by simp [hzero j]
  obtain ⟨i, hi_ne⟩ := hi_ex
  obtain ⟨j, hj_ne⟩ := hj_ex
  have hi : i < L := lt_of_le_of_ne (Fin.le_last i) (by rintro rfl; exact hi_ne hL)
  have hj : j < L := lt_of_le_of_ne (Fin.le_last j) (by rintro rfl; exact hj_ne hL)
  have hMi : 0 < (A.submatrix i.succAbove L.succAbove).det := lt_of_le_of_ne' (hnonneg i L) hi_ne
  have hMj : 0 < (A.submatrix L.succAbove j.succAbove).det := lt_of_le_of_ne' (hnonneg L j) hj_ne
  set D := (A.submatrix (L.succAbove ∘ (i.castPred (Fin.ne_last_of_lt hi)).succAbove)
    (L.succAbove ∘ (j.castPred (Fin.ne_last_of_lt hj)).succAbove)).det
  have hdes : A.det * D =
      (A.submatrix i.succAbove j.succAbove).det * (A.submatrix L.succAbove L.succAbove).det -
        (A.submatrix i.succAbove L.succAbove).det * (A.submatrix L.succAbove j.succAbove).det :=
    det_mul_det_submatrix_eq_sub A hi hj
  have hminor_nonneg : 0 ≤ D :=
    hA ((Fin.strictMono_succAbove L).comp (Fin.strictMono_succAbove _))
      ((Fin.strictMono_succAbove L).comp (Fin.strictMono_succAbove _))
  have hneg : -((A.submatrix i.succAbove L.succAbove).det *
      (A.submatrix L.succAbove j.succAbove).det) = A.det * D := by
    linear_combination -hdes - (A.submatrix i.succAbove j.succAbove).det * hL
  have hle : (A.submatrix i.succAbove L.succAbove).det *
      (A.submatrix L.succAbove j.succAbove).det ≤ 0 :=
    neg_nonneg.mp (hneg.symm ▸ mul_nonneg hA.det_nonneg hminor_nonneg)
  exact not_lt_of_ge hle (mul_pos hMi hMj)

/-- **Cryer's lemma**: every leading principal minor of a totally nonnegative matrix with nonzero
determinant over a strictly ordered commutative ring is strictly positive. -/
theorem leadingMinor_pos_of_isTotallyNonneg {R : Type*} [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) {m : ℕ} (hm : m ≤ n) :
    0 < (A.leadingBlock m hm).det := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hm_lt
    · simpa [leadingBlock_self] using lt_of_le_of_ne' hA.det_nonneg hdet
    · have hm' : m ≤ k := Nat.lt_succ_iff.mp hm_lt
      rcases k with _ | l
      · obtain rfl : m = 0 := by omega
        simp
      · let B := A.leadingBlock (l + 1) (Nat.le_succ (l + 1))
        have hB : B.IsTotallyNonneg := by
          dsimp only [B]
          rw [leadingBlock_eq_submatrix]
          exact hA.submatrix (Fin.strictMono_castLE _) (Fin.strictMono_castLE _)
        have hcast : Fin.castLE (Nat.le_succ (l + 1)) = Fin.castSucc := by
          ext a
          simp
        have hBpos : 0 < B.det := by
          simpa only [B, leadingBlock_eq_submatrix, hcast, ← Fin.succAbove_last] using
            det_submatrix_succAbove_last_pos hA hdet
        have hIH := ih hB (ne_of_gt hBpos) hm'
        simpa only [B, leadingBlock_leadingBlock] using hIH

end Matrix
