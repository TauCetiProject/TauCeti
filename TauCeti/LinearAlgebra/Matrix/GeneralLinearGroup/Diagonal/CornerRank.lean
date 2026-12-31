/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ColumnReduction
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# Corner ranks and Bruhat double cosets

Let `B` be the group of invertible upper triangular `n × n` matrices. The ranks of the lower-left
blocks of a matrix (`Matrix.cornerRank`) are constant on the double cosets of `B`. A permutation
matrix `P_w` is column reduced, with low `w j` in column `j`, and so the pairing lemma
(`Matrix.low_eq_iff_cornerRank`) recovers `w` from the corner ranks of any element of `B P_w B`.

Over a field, `TauCeti.mem_doubleCoset_permutationGL_iff_finrank` characterises the same double
coset by the dimensions of the intersections of two flags. Corner ranks are suited to topological
arguments, because they are lower semicontinuous (`Matrix.lowerSemicontinuous_cornerRank`).

## Main results

* `TauCeti.cornerRank_mul_mul`: corner ranks are invariant under multiplication on both sides by
  invertible upper triangular matrices.
* `TauCeti.low_permutationGL`: the lows of a permutation matrix.
* `TauCeti.perm_eq_of_cornerRank_eq`: the corner ranks determine the permutation `w`.
* `Matrix.GeneralLinearGroup.bruhatPerm_eq_of_cornerRank_eq`: over a field, matrices with the same
  corner ranks have the same permutation `Matrix.GeneralLinearGroup.bruhatPerm`.
-/

public section

open Matrix

namespace TauCeti

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The corner ranks are constant on the double cosets of the group of invertible upper triangular
matrices. -/
theorem cornerRank_mul_mul {b b' : GL (Fin n) k} (hb : b ∈ upperTriangularGroup (Fin n) k)
    (hb' : b' ∈ upperTriangularGroup (Fin n) k) (g : GL (Fin n) k) (i j : ℕ) :
    ((b * g * b' : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).cornerRank i j =
      (g : Matrix (Fin n) (Fin n) k).cornerRank i j := by
  have hdiag {b : GL (Fin n) k} (hb : b ∈ upperTriangularGroup (Fin n) k) (l : Fin n) :
      (b : Matrix (Fin n) (Fin n) k) l l ∈ nonZeroDivisors k :=
    UpperTriangularGroup.diag_apply_val ⟨b, hb⟩ l ▸ (Units.isUnit _).mem_nonZeroDivisors
  rw [Units.val_mul, Units.val_mul,
    cornerRank_mul_eq_left_of_blockTriangular _ (UpperTriangularGroup.mem_iff.1 hb') (hdiag hb'),
    cornerRank_mul_eq_right_of_blockTriangular _ (UpperTriangularGroup.mem_iff.1 hb) (hdiag hb)]

/-- The only nonzero entry in column `j` of the permutation matrix `P_w` is in row `w j`. -/
theorem low_permutationGL [Nontrivial k] (w : Equiv.Perm (Fin n)) (j : Fin n) :
    low (permutationGL (k := k) w : Matrix (Fin n) (Fin n) k) j = w j := by
  refine low_eq_coe_iff.2 ⟨by simp [PEquiv.toMatrix_apply], fun i hi ↦ ?_⟩
  simp [PEquiv.toMatrix_apply, Equiv.symm_apply_eq, hi.ne']

/-- Permutation matrices are column reduced. -/
theorem isColumnReduced_permutationGL [Nontrivial k] (w : Equiv.Perm (Fin n)) :
    IsColumnReduced (permutationGL (k := k) w : Matrix (Fin n) (Fin n) k) :=
  isColumnReduced_def.2 fun i j hij _ ↦ by
    rw [low_permutationGL, low_permutationGL]
    simpa using hij

/-- If `b₁ P_w b₂` and `b₁' P_w' b₂'`, with upper triangular `b₁, b₂, b₁', b₂'`, have the same
corner ranks, then `w = w'`. -/
theorem perm_eq_of_cornerRank_eq [IsDomain k] {w w' : Equiv.Perm (Fin n)}
    {b₁ b₂ b₁' b₂' : GL (Fin n) k}
    (hb₁ : b₁ ∈ upperTriangularGroup (Fin n) k) (hb₂ : b₂ ∈ upperTriangularGroup (Fin n) k)
    (hb₁' : b₁' ∈ upperTriangularGroup (Fin n) k) (hb₂' : b₂' ∈ upperTriangularGroup (Fin n) k)
    (h : ∀ i j : Fin (n + 1), ((b₁ * permutationGL w * b₂ : GL (Fin n) k) :
        Matrix (Fin n) (Fin n) k).cornerRank i j =
      ((b₁' * permutationGL w' * b₂' : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).cornerRank i j) :
    w = w' := by
  simp only [cornerRank_mul_mul hb₁ hb₂, cornerRank_mul_mul hb₁' hb₂'] at h
  -- the pairing lemma, for the trivial reduction of a permutation matrix
  have pairing (w : Equiv.Perm (Fin n)) := low_eq_iff_cornerRank
    (permutationGL (k := k) w : Matrix (Fin n) (Fin n) k) 1 _ (Matrix.mul_one _).symm
    blockTriangular_one (by simp) (isColumnReduced_permutationGL w)
  refine Equiv.ext fun j ↦ ?_
  have h₁ := (pairing w (w j) j).1 (low_permutationGL w j)
  have h₂ := h (w j).castSucc j.castSucc
  have h₃ := h (w j).castSucc j.succ
  have h₄ := h (w j).succ j.castSucc
  have h₅ := h (w j).succ j.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at h₂ h₃ h₄ h₅
  rw [h₂, h₃, h₄, h₅, ← pairing w', low_permutationGL] at h₁
  exact (WithBot.coe_injective h₁).symm

end TauCeti

namespace Matrix.GeneralLinearGroup

open TauCeti

/-- The permutation in the Bruhat decomposition depends only on the corner ranks. -/
theorem bruhatPerm_eq_of_cornerRank_eq {k : Type*} [Field k] {n : ℕ} {g h : GL (Fin n) k}
    (hgh : ∀ i j : Fin (n + 1), (g : Matrix (Fin n) (Fin n) k).cornerRank i j =
      (h : Matrix (Fin n) (Fin n) k).cornerRank i j) : bruhatPerm g = bruhatPerm h := by
  obtain ⟨b, hb, c, hc, hg⟩ := DoubleCoset.mem_doubleCoset.1 (bruhatPerm_eq_iff (g := g).1 rfl)
  obtain ⟨b', hb', c', hc', hh⟩ := DoubleCoset.mem_doubleCoset.1 (bruhatPerm_eq_iff (g := h).1 rfl)
  refine perm_eq_of_cornerRank_eq hb hc hb' hc' fun i j ↦ ?_
  rw [← hg, ← hh, hgh]

end Matrix.GeneralLinearGroup
