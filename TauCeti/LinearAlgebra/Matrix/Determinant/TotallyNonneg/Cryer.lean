/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import TauCeti.LinearAlgebra.Matrix.LU

import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.DesnanotJacobi
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Basic

/-!
# Principal minors of invertible totally nonnegative matrices

If `A` is a totally nonnegative square matrix over a strictly ordered commutative ring and
`det A ≠ 0`, then every principal minor of `A` is strictly positive. For the leading principal
minors this is Cryer's lemma, the basic nonsingularity step for the Gauss / bidiagonal
factorization of invertible totally nonnegative matrices (Cryer 1973, 1976). Over a field, it shows
that Gaussian elimination on such a matrix needs no row exchanges, and the result for all principal
minors shows that the same holds after any simultaneous reordering of the rows and columns.

## Main results

* `Matrix.IsTotallyNonneg.det_submatrix_succAbove_mul_le`: the inequality that the
  Desnanot–Jacobi identity gives for the minors of a totally nonnegative matrix omitting one row and
  one column.
* `Matrix.leadingMinor_pos_of_isTotallyNonneg`: every leading principal minor of a totally
  nonnegative matrix with nonzero determinant over a strictly ordered commutative ring is strictly
  positive.
* `Matrix.IsTotallyNonneg.det_submatrix_self_pos`: so is every principal minor.

## Implementation notes

Over a field, positivity of all principal minors follows from the factorization `A = L D U` and the
Cauchy–Binet formula. The proof here avoids division: it deletes one index `k` at a time. By Cryer's
lemma for the block of rows and columns before `k`, some minors omitting column `k` and a row
`i ≥ k`, and row `k` and a column `j ≥ k`, are positive, and the Desnanot–Jacobi identity then
gives positivity of the minor omitting row and column `k`.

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

/-- The inequality given by the Desnanot–Jacobi identity for a totally nonnegative matrix. Write
`Δ i j` for the minor obtained by deleting row `i` and column `j`. Then
`Δ i j' * Δ i' j ≤ Δ i j * Δ i' j'` for rows `i ≤ i'` and columns `j ≤ j'`. -/
theorem IsTotallyNonneg.det_submatrix_succAbove_mul_le {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hA : A.IsTotallyNonneg)
    {i i' j j' : Fin (n + 1)} (hi : i ≤ i') (hj : j ≤ j') :
    (A.submatrix i.succAbove j'.succAbove).det * (A.submatrix i'.succAbove j.succAbove).det ≤
      (A.submatrix i.succAbove j.succAbove).det * (A.submatrix i'.succAbove j'.succAbove).det := by
  rcases hi.eq_or_lt with rfl | hi
  · exact (mul_comm _ _).le
  rcases hj.eq_or_lt with rfl | hj
  · exact le_rfl
  cases n with
  | zero => omega
  | succ n =>
    rw [← sub_nonneg, ← det_mul_det_submatrix_eq_sub A hi hj]
    exact mul_nonneg hA.det_nonneg (hA
      ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _))
      ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)))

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
  obtain ⟨i, hi⟩ := exists_det_submatrix_succAbove_ne_zero_of_det_ne_zero hdet L
  obtain ⟨j, hj⟩ := exists_det_submatrix_succAbove_ne_zero_of_det_ne_zero (A := Aᵀ)
    (by rwa [det_transpose]) L
  rw [← transpose_submatrix, det_transpose] at hj
  have hle := hA.det_submatrix_succAbove_mul_le (Fin.le_last i) (Fin.le_last j)
  rw [hL, mul_zero] at hle
  exact hle.not_gt (mul_pos (lt_of_le_of_ne' (hnonneg i L) hi) (lt_of_le_of_ne' (hnonneg L j) hj))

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

/-- If a totally nonnegative matrix has nonzero determinant, then for every index `k` some minor
obtained by deleting column `k` and a row `i ≥ k` is nonzero. -/
private theorem exists_le_det_submatrix_succAbove_ne_zero {R : Type*} [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) (k : Fin (n + 1)) :
    ∃ i, k ≤ i ∧ (A.submatrix i.succAbove k.succAbove).det ≠ 0 := by
  by_contra! hzero
  have hk : (k : ℕ) ≤ n + 1 := k.is_lt.le
  -- Row `k` of the adjugate vanishes from column `k` on, and `adjugate A * A = det A • 1`, so its
  -- first `k` entries `v` are a left null vector of the leading block `B` of order `k`.
  have hadj (i : Fin (n + 1)) (hi : k ≤ i) : adjugate A k i = 0 := by
    rw [adjugate_fin_succ_eq_det_submatrix, hzero i hi, mul_zero]
  have hsum (j : Fin (n + 1)) :
      ∑ i : Fin k, adjugate A k (i.castLE hk) * A (i.castLE hk) j = (adjugate A * A) k j := by
    have h := submatrix_mul_of_injective (adjugate A) A (fun _ : Unit ↦ k) (Fin.castLE hk) id
      (Fin.castLE_injective hk) fun _ i hi ↦ ⟨⟨i, not_le.1 fun h ↦ hi (hadj i h)⟩, rfl⟩
    simpa only [submatrix_apply, Matrix.mul_apply, id_eq] using (congrFun₂ h () j).symm
  let v : Fin k → R := fun i ↦ adjugate A k (i.castLE hk)
  let B := A.leadingBlock k hk
  have hv (j : Fin k) : ∑ i, Bᵀ j i • v i = 0 := by
    have hj : k ≠ j.castLE hk := fun h ↦ j.is_lt.ne' (congrArg Fin.val h)
    simpa [v, B, mul_comm, adjugate_mul, one_apply_ne hj] using hsum (j.castLE hk)
  -- The leading block has positive determinant by Cryer's lemma, so `v = 0`.
  have hBv (i : Fin k) : B.det * v i = 0 := by
    simpa only [det_transpose, smul_eq_mul] using det_smul_eq_zero_of_sum_smul_eq_zero Bᵀ hv i
  have hv0 (i : Fin k) : adjugate A k (i.castLE hk) = 0 := by
    have hm : 0 ≤ (A.submatrix (i.castLE hk).succAbove k.succAbove).det :=
      hA (Fin.strictMono_succAbove _) (Fin.strictMono_succAbove _)
    have h : B.det * adjugate A k (i.castLE hk) = 0 := hBv i
    rw [adjugate_fin_succ_eq_det_submatrix] at h ⊢
    rw [mul_left_comm, IsUnit.mul_right_eq_zero (isUnit_neg_one.pow _)] at h
    by_contra hne
    exact (mul_pos (leadingMinor_pos_of_isTotallyNonneg hA hdet hk)
      (hm.lt_of_ne' (right_ne_zero_of_mul hne))).ne' h
  -- Then the whole row `k` of the adjugate vanishes, and with it `det A`.
  apply hdet
  simpa [adjugate_mul, hv0] using (hsum k).symm

/-- Deleting a row and the column of the same index from a totally nonnegative matrix with nonzero
determinant leaves a matrix with positive determinant. -/
private theorem det_submatrix_succAbove_self_pos {R : Type*} [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) (k : Fin (n + 1)) :
    0 < (A.submatrix k.succAbove k.succAbove).det := by
  have hnonneg (a b : Fin (n + 1)) : 0 ≤ (A.submatrix a.succAbove b.succAbove).det :=
    hA (Fin.strictMono_succAbove a) (Fin.strictMono_succAbove b)
  obtain ⟨i, hki, hi⟩ := exists_le_det_submatrix_succAbove_ne_zero hA hdet k
  obtain ⟨j, hkj, hj⟩ := exists_le_det_submatrix_succAbove_ne_zero hA.transpose
    (by rwa [det_transpose]) k
  rw [← transpose_submatrix, det_transpose] at hj
  refine lt_of_le_of_ne' (hnonneg k k) fun hk ↦ ?_
  have hle := hA.det_submatrix_succAbove_mul_le hki hkj
  rw [hk, zero_mul] at hle
  exact hle.not_gt (mul_pos (lt_of_le_of_ne' (hnonneg k j) hj) (lt_of_le_of_ne' (hnonneg i k) hi))

/-- **Every principal minor of an invertible totally nonnegative matrix is positive.** If `A` is
totally nonnegative with `det A ≠ 0`, then the determinant of `A.submatrix f f` is positive for
every injective `f`, that is for every choice of the same rows and columns, in any order.
`Matrix.leadingMinor_pos_of_isTotallyNonneg` is the case of the first `m` rows and columns. -/
theorem IsTotallyNonneg.det_submatrix_self_pos {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [Fintype κ] [DecidableEq κ] [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] {A : Matrix ι ι R} (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0)
    {f : κ → ι} (hf : Function.Injective f) : 0 < (A.submatrix f f).det := by
  -- Delete the indices outside the range of `f` one at a time.
  have key (n : ℕ) : ∀ {B : Matrix (Fin n) (Fin n) R}, B.IsTotallyNonneg → B.det ≠ 0 →
      ∀ {g : κ → Fin n}, Function.Injective g → 0 < (B.submatrix g g).det := by
    induction n with
    | zero =>
      intro B _ _ g _
      have : IsEmpty κ := g.isEmpty
      simp
    | succ n ih =>
      intro B hB hBdet g hg
      by_cases hsurj : Function.Surjective g
      · obtain ⟨e, rfl⟩ : ∃ e : κ ≃ Fin (n + 1), ⇑e = g :=
          ⟨.ofBijective g ⟨hg, hsurj⟩, Equiv.coe_ofBijective g _⟩
        rw [det_submatrix_equiv_self]
        exact hB.det_nonneg.lt_of_ne' hBdet
      · obtain ⟨k, hk⟩ := not_forall.1 hsurj
        choose g' hg' using fun a ↦ Fin.exists_succAbove_eq (fun h ↦ hk ⟨a, h⟩ : g a ≠ k)
        obtain rfl : k.succAbove ∘ g' = g := funext hg'
        simpa only [submatrix_submatrix] using
          ih (hB.submatrix (Fin.strictMono_succAbove k) (Fin.strictMono_succAbove k))
            (det_submatrix_succAbove_self_pos hB hBdet k).ne' (g := g') hg.of_comp
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  have h := key _ (hA.submatrix e.strictMono e.strictMono)
    (by rwa [← det_submatrix_equiv_self e.toEquiv A] at hdet) (e.symm.injective.comp hf)
  simpa [Function.comp_def] using h

/-- The hypothesis `det A ≠ 0` cannot be dropped in `Matrix.IsTotallyNonneg.det_submatrix_self_pos`:
the matrix `!![0, 0; 0, 1]` is totally nonnegative, and its leading principal minor of order `1`
is `0`. -/
example : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).IsTotallyNonneg ∧
    ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).leadingBlock 1 (by decide)).det = 0 := by
  refine ⟨?_, by simp⟩
  have h : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = diagonal ![0, 1] := by decide
  exact h ▸ .diagonal (by decide)

end Matrix
