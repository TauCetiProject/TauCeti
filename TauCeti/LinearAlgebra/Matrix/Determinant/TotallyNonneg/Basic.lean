/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-
The adapted portions retain the following notice from solved-conjectures:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import TauCeti.LinearAlgebra.Matrix.CornerBlockSucc
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# Products and corner extensions of totally nonnegative matrices

Cauchy–Binet makes total nonnegativity stable under multiplication, and a minor of a product is
positive as soon as one term of its expansion is (`Matrix.det_submatrix_mul_pos`). Increasing the
last diagonal entry preserves total nonnegativity, since a minor containing this entry grows by a
multiple of a smaller minor (`Matrix.det_submatrix_add_single_top`). Adjoining a nonnegative
scalar as a separate first diagonal block also preserves total nonnegativity, as does the lower
triangular matrix of ones. These operations allow inductive matrix factorizations to certify
nonnegativity of all minors.

The corner-extension argument is adapted from `isTotallyNonneg_blockDiagOne` in
`lean/Conjectures/WangYangFussNarayanaMatrix.lean` of
https://github.com/1337isnot1337/solved-conjectures, commit `f4dc8be` (MIT).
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

/-- Reindexing the rows and the columns of a totally nonnegative matrix by strictly antitone maps
gives a totally nonnegative matrix: reversing both index orders preserves every minor. -/
protected theorem IsTotallyNonneg.submatrix_of_strictAnti {ι κ R : Type*} [PartialOrder ι]
    [PartialOrder κ] [CommRing R] [PartialOrder R] {M : Matrix ι ι R} {f g : κ → ι}
    (hM : M.IsTotallyNonneg) (hf : StrictAnti f) (hg : StrictAnti g) :
    (M.submatrix f g).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  have hrev : ⇑(Fin.revPerm : Equiv.Perm (Fin k)) = Fin.rev := funext Fin.revPerm_apply
  rw [← det_submatrix_equiv_self Fin.revPerm, submatrix_submatrix, submatrix_submatrix, hrev]
  exact hM ((hf.comp_strictMono hrows).comp Fin.rev_strictAnti)
    ((hg.comp_strictMono hcols).comp Fin.rev_strictAnti)

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]

/-- A minor of a product `A * B` is positive if the minors of `A` on its rows and those of `B` on
its columns are nonnegative, and some set of middle indices gives a positive minor of both. -/
theorem det_submatrix_mul_pos {α β ι R : Type*} [LinearOrder ι] [Fintype ι] [CommRing R]
    [PartialOrder R] [IsStrictOrderedRing R] {A : Matrix α ι R} {B : Matrix ι β R} {k : ℕ}
    {rows : Fin k → α} {cols : Fin k → β}
    (hA : ∀ ⦃mid : Fin k → ι⦄, StrictMono mid → 0 ≤ (A.submatrix rows mid).det)
    (hB : ∀ ⦃mid : Fin k → ι⦄, StrictMono mid → 0 ≤ (B.submatrix mid cols).det)
    {mid : Fin k → ι} (hmid : StrictMono mid) (hAmid : 0 < (A.submatrix rows mid).det)
    (hBmid : 0 < (B.submatrix mid cols).det) : 0 < ((A * B).submatrix rows cols).det := by
  rw [det_submatrix_mul_eq_sum]
  refine Finset.sum_pos' (fun T _ ↦ mul_nonneg
    (hA (Set.powersetCard.ofFinEmbEquiv.symm T).strictMono)
    (hB (Set.powersetCard.ofFinEmbEquiv.symm T).strictMono))
    ⟨Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono mid hmid), Finset.mem_univ _, ?_⟩
  simpa using mul_pos hAmid hBmid

/-- A product of totally nonnegative matrices is totally nonnegative. -/
protected theorem IsTotallyNonneg.mul {ι : Type*} [LinearOrder ι] [Fintype ι]
    {A B : Matrix ι ι R} (hA : A.IsTotallyNonneg) (hB : B.IsTotallyNonneg) :
    (A * B).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  rw [det_submatrix_mul_eq_sum]
  exact Finset.sum_nonneg fun T _ ↦ mul_nonneg
    (hA hrows (Set.powersetCard.ofFinEmbEquiv.symm T).strictMono)
    (hB (Set.powersetCard.ofFinEmbEquiv.symm T).strictMono hcols)

/-- Adjoining a nonnegative scalar as the first diagonal block preserves total nonnegativity. -/
protected theorem IsTotallyNonneg.cornerBlockSucc {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyNonneg) {c : R} (hc : 0 ≤ c) :
    (cornerBlockSucc c A).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  cases k with
  | zero => simp
  | succ k =>
    have hpred {f : Fin (k + 1) → Fin (n + 1)} (hf : StrictMono f) (h0 : f 0 ≠ 0) :
        ∀ i, f i ≠ 0 := fun i ↦ ne_of_gt (lt_of_lt_of_le
          (Fin.pos_iff_ne_zero.mpr h0) (hf.monotone (Fin.zero_le i)))
    have htail {f : Fin (k + 1) → Fin (n + 1)} (hf : StrictMono f) :
        ∀ i : Fin k, f i.succ ≠ 0 := fun i ↦ ne_of_gt
          (lt_of_le_of_lt (Fin.zero_le _) (hf (Fin.succ_pos i)))
    have hsub {l : ℕ} (f g : Fin l → Fin (n + 1))
        (hf : ∀ i, f i ≠ 0) (hg : ∀ j, g j ≠ 0) :
        (cornerBlockSucc c A).submatrix f g =
          A.submatrix (fun i ↦ (f i).pred (hf i)) (fun j ↦ (g j).pred (hg j)) := by
      simpa only [submatrix_submatrix, Function.comp_def, Fin.succ_pred] using
        congrArg (fun B ↦ B.submatrix (fun i ↦ (f i).pred (hf i))
          (fun j ↦ (g j).pred (hg j))) (submatrix_succ_succ_cornerBlockSucc c A)
    by_cases hr : rows 0 = 0 <;> by_cases hc' : cols 0 = 0
    · have heq : (cornerBlockSucc c A).submatrix rows cols =
          cornerBlockSucc c (A.submatrix (fun i ↦ (rows i.succ).pred (htail hrows i))
            (fun j ↦ (cols j.succ).pred (htail hcols j))) := by
        refine ext_fin_succ (by simp [hr, hc']) ?_ ?_ ?_
        · intro j
          obtain ⟨j', hj'⟩ := Fin.eq_succ_of_ne_zero (htail hcols j)
          simp [hr, hj']
        · intro i
          obtain ⟨i', hi'⟩ := Fin.eq_succ_of_ne_zero (htail hrows i)
          simp [hc', hi']
        · intro i j
          simpa only [submatrix_apply, Function.comp_apply, cornerBlockSucc_succ_succ] using
            congrFun (congrFun
              (hsub (rows ∘ Fin.succ) (cols ∘ Fin.succ) (htail hrows) (htail hcols)) i) j
      rw [heq, det_cornerBlockSucc]
      exact mul_nonneg hc (hA
        (fun _ _ h ↦ Fin.pred_lt_pred_iff.mpr (hrows (Fin.succ_lt_succ_iff.mpr h)))
        (fun _ _ h ↦ Fin.pred_lt_pred_iff.mpr (hcols (Fin.succ_lt_succ_iff.mpr h))))
    · have hz (j) : (cornerBlockSucc c A).submatrix rows cols 0 j = 0 := by
        obtain ⟨j', hj'⟩ := Fin.eq_succ_of_ne_zero (hpred hcols hc' j)
        simp [hr, hj']
      simp [det_eq_zero_of_row_eq_zero 0 hz]
    · have hz (i) : (cornerBlockSucc c A).submatrix rows cols i 0 = 0 := by
        obtain ⟨i', hi'⟩ := Fin.eq_succ_of_ne_zero (hpred hrows hr i)
        simp [hc', hi']
      simp [det_eq_zero_of_column_eq_zero 0 hz]
    · rw [hsub rows cols (hpred hrows hr) (hpred hcols hc')]
      exact hA (fun _ _ h ↦ Fin.pred_lt_pred_iff.mpr (hrows h))
        (fun _ _ h ↦ Fin.pred_lt_pred_iff.mpr (hcols h))

omit [PartialOrder R] [IsOrderedRing R] in
/-- Adding `c` to the entry of `A` at the greatest row and column index changes a minor that
contains this entry by `c` times the minor without its last row and column. -/
theorem det_submatrix_add_single_top {ι : Type*} [PartialOrder ι] [OrderTop ι] [DecidableEq ι]
    (A : Matrix ι ι R) (c : R) {k : ℕ} {rows cols : Fin (k + 1) → ι} (hrows : StrictMono rows)
    (hcols : StrictMono cols) (hr : rows (Fin.last k) = ⊤) (hc : cols (Fin.last k) = ⊤) :
    ((A + single ⊤ ⊤ c).submatrix rows cols).det = (A.submatrix rows cols).det +
      c * (A.submatrix (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc)).det := by
  have h : (A + single ⊤ ⊤ c).submatrix rows cols = A.submatrix rows cols +
      vecMulVec (Pi.single (Fin.last k) c) (Pi.single (Fin.last k) 1) := by
    ext i j
    have hi : (⊤ = rows i) ↔ i = Fin.last k := by rw [← hr, hrows.injective.eq_iff, eq_comm]
    have hj : (⊤ = cols j) ↔ j = Fin.last k := by rw [← hc, hcols.injective.eq_iff, eq_comm]
    by_cases h : i = Fin.last k <;>
      simp [single_apply, vecMulVec_apply, Pi.single_apply, hi, hj, hr, h]
  rw [h, det_add_vecMulVec]
  simp [adjugate_last_last_eq_det_submatrix_castSucc]

/-- Increasing the entry of a totally nonnegative matrix at the greatest row and column index
preserves total nonnegativity. -/
protected theorem IsTotallyNonneg.add_single_top {ι : Type*} [PartialOrder ι] [OrderTop ι]
    [DecidableEq ι] {A : Matrix ι ι R} (hA : A.IsTotallyNonneg) {c : R} (hc : 0 ≤ c) :
    (A + single ⊤ ⊤ c).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  cases k with
  | zero => simp
  | succ k =>
    -- Strictly increasing indices reach `⊤` only in the last position.
    have htop {f : Fin (k + 1) → ι} (hf : StrictMono f) (h : f (Fin.last k) ≠ ⊤) (i) :
        f i ≠ ⊤ := fun hi ↦ h (top_le_iff.1 (hi ▸ hf.monotone (Fin.le_last i)))
    by_cases hr : rows (Fin.last k) = ⊤
    · by_cases hc' : cols (Fin.last k) = ⊤
      · rw [det_submatrix_add_single_top A c hrows hcols hr hc']
        exact add_nonneg (hA hrows hcols) (mul_nonneg hc
          (hA (hrows.comp Fin.strictMono_castSucc) (hcols.comp Fin.strictMono_castSucc)))
      · convert hA hrows hcols using 2
        ext i j
        simp [(htop hcols hc' j).symm]
    · convert hA hrows hcols using 2
      ext i j
      simp [(htop hrows hr i).symm]

/-- The lower triangular matrix with every entry on or below the diagonal equal to one is
totally nonnegative. -/
theorem isTotallyNonneg_lowerOnes {ι R : Type*} [LinearOrder ι] [CommRing R]
    [PartialOrder R] [IsOrderedRing R] :
    (of fun i j : ι ↦ if j ≤ i then (1 : R) else 0).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h00 : cols 0 ≤ rows 0
    · by_cases hdup : ∃ j : Fin k, cols j.succ ≤ rows 0
      · obtain ⟨j, hj⟩ := hdup
        have heq (i : Fin (k + 1)) :
            (of fun i j : ι ↦ if j ≤ i then (1 : R) else 0).submatrix rows cols i 0 =
              (of fun i j : ι ↦ if j ≤ i then (1 : R) else 0).submatrix rows cols i j.succ := by
          have hi := hrows.monotone (Fin.zero_le i)
          simp [le_trans h00 hi, le_trans hj hi]
        simp [det_zero_of_column_eq (Fin.succ_ne_zero j).symm heq]
      · simp only [not_exists] at hdup
        rw [det_succ_row_zero, Fin.sum_univ_succ]
        simpa [hdup, h00] using
          ih (hrows.comp Fin.strictMono_succ) (hcols.comp Fin.strictMono_succ)
    · have hz (j) :
          (of fun i j : ι ↦ if j ≤ i then (1 : R) else 0).submatrix rows cols 0 j = 0 := by
        have hj := hcols.monotone (Fin.zero_le j)
        simp [not_le.mpr (lt_of_lt_of_le (not_le.mp h00) hj)]
      simp [det_eq_zero_of_row_eq_zero 0 hz]

end Matrix
