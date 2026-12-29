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
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# Products and corner extensions of totally nonnegative matrices

Cauchy–Binet makes total nonnegativity stable under multiplication, and a minor of a product is
positive as soon as one term of its expansion is (`Matrix.det_submatrix_mul_pos`). Increasing the
last diagonal entry preserves total nonnegativity, since a minor containing this entry grows by a
multiple of a smaller minor (`Matrix.det_submatrix_add_single`). Adjoining a nonnegative
scalar as a separate first diagonal block also preserves total nonnegativity. The lower triangular
matrix of ones is totally nonnegative, and so are the transvections `1 + c Eᵢⱼ` with `c ≥ 0` for
adjacent indices `i` and `j` (`Matrix.isTotallyNonneg_transvection`). These operations allow
inductive matrix factorizations to certify nonnegativity of all minors.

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

/-- For adjacent indices `i ⋖ j` and `c ≥ 0`, the lower triangular transvection `1 + c Eⱼᵢ` is
totally nonnegative. -/
private theorem isTotallyNonneg_transvection_of_covBy {ι : Type*} [LinearOrder ι] {i j : ι}
    (h : i ⋖ j) {c : R} (hc : 0 ≤ c) : (transvection j i c).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  have h1 : (1 : Matrix ι ι R).IsTotallyNonneg := .one
  by_cases hj : ∃ a, rows a = j
  · obtain ⟨a, rfl⟩ := hj
    -- The minor is linear in its row `a`, which is the sum of the rows `rows a` of `1` and `i` of
    -- `c • 1`.
    have hrow : (transvection (rows a) i c).submatrix rows cols =
        ((1 : Matrix ι ι R).submatrix rows cols).updateRow a
          ((1 : Matrix ι ι R).submatrix rows cols a +
            c • fun b ↦ (1 : Matrix ι ι R) i (cols b)) := by
      ext x y
      by_cases hx : x = a
      · rw [hx, updateRow_self, submatrix_apply, transvection, Matrix.add_apply, single_apply,
          Pi.add_apply, Pi.smul_apply, submatrix_apply, Matrix.one_apply (i := i)]
        simp
      · simp [hx, transvection, hrows.injective.ne (Ne.symm hx)]
    have hupd : ((1 : Matrix ι ι R).submatrix rows cols).updateRow a
        (fun b ↦ (1 : Matrix ι ι R) i (cols b)) =
          (1 : Matrix ι ι R).submatrix (Function.update rows a i) cols := by
      ext x y
      rw [submatrix_apply]
      by_cases hx : x = a
      · rw [hx, updateRow_self, Function.update_self]
      · rw [updateRow_ne hx, submatrix_apply, Function.update_of_ne hx]
    rw [hrow, det_updateRow_add, updateRow_eq_self, det_updateRow_smul, hupd]
    refine add_nonneg (h1 hrows hcols) (mul_nonneg hc ?_)
    by_cases hi : ∃ b, rows b = i
    · obtain ⟨b, hb⟩ := hi
      have hba : b ≠ a := fun hba ↦ h.lt.ne (by rw [← hb, hba])
      rw [det_zero_of_row_eq hba (by
        ext y
        rw [submatrix_apply, submatrix_apply, Function.update_of_ne hba, Function.update_self, hb])]
    · simp only [not_exists] at hi
      -- Replacing `rows a` by its predecessor `i` keeps the rows increasing.
      refine h1 (fun x y hxy ↦ ?_) hcols
      by_cases hx : x = a
      · subst hx
        simpa [hxy.ne'] using h.lt.trans (hrows hxy)
      · by_cases hy : y = a
        · subst hy
          simpa [hx] using (h.le_of_lt (hrows hxy)).lt_of_ne (hi x)
        · simpa [hx, hy] using hrows hxy
  · simp only [not_exists] at hj
    convert h1 hrows hcols using 2
    ext x y
    simp [transvection, Ne.symm (hj x)]

/-- For adjacent indices `i` and `j`, in either order, and `c ≥ 0`, the transvection `1 + c Eᵢⱼ` is
totally nonnegative. -/
theorem isTotallyNonneg_transvection {ι : Type*} [LinearOrder ι] {i j : ι} (h : i ⋖ j ∨ j ⋖ i)
    {c : R} (hc : 0 ≤ c) : (transvection i j c).IsTotallyNonneg := by
  rcases h with h | h
  · rw [← isTotallyNonneg_transpose_iff]
    simpa [transvection] using isTotallyNonneg_transvection_of_covBy h hc
  · exact isTotallyNonneg_transvection_of_covBy h hc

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
      · rw [det_submatrix_add_single A c hrows.injective hcols.injective hr hc']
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
