/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Basic
import TauCeti.Algebra.Star.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# The glued basis of an odd graded string

The last definite vector and the middle string vector form a two-dimensional block.
When the original middle string vector has norm `-N` with `N = π * star π`,
`conjTranspose_oddGluedBasis_mul_mul` computes the glued form `oddGluedGram r N`
using `TauCeti.splitGram` and `Matrix.fromBlocks`. The normalized definite vector `y′`
is then isotropic and pairs with the scaled middle string vector to `-1`.
The glued form is compatible with ring homomorphisms (`oddGluedGram_map`).
Independently of this normalization, `isUnit_det_oddGluedGram` proves that the block formula
is unimodular over any commutative ring for arbitrary `N`.
The action of the glued basis on vectors in split coordinates is `oddGluedBasis_mulVec`.

The reindexing `reindex_gradedGram_oddGlued` uses `TauCeti.gradedGram_eq_submatrix_splitGram` to
express the original form in the split index layout, and
`reindex_fromBlocks_oddGluedIndexEquiv` writes the extension of a matrix on `X ⊕ Unit` by the
identity on the string in the same layout, the first step towards its matrix in the odd glued
basis. It follows `New.Grading.inclXFin_mem_stdLevel` in
`grh/src/New/UpperBound/Seesaw/GluedLevel.lean`, as adapted in TauCetiProject/TauCeti#48928 by
sqrt-of-2.
The calculation follows `New.gradedLatticeBasis`, `New.Seesaw.gluedGram`,
`New.Seesaw.gram_gradedLatticeBasis_eq_gluedGram`, `New.Seesaw.gluedGram_mul_eq_one`,
and `New.Seesaw.isUnimodular_gradedLatticeBasis_gram` in
`grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of lsernau/grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC,
revision `72fead1`).
-/

public section

open Matrix

namespace TauCeti

variable {R X : Type*}

/-- Reorder the odd graded coordinates into split order, with the middle string vector
in slot `0` and the last definite vector in slot `1` of the two-coordinate block. -/
def oddGluedIndexEquiv (X : Type*) (r : ℕ) :
    (X ⊕ Unit) ⊕ Fin (2 * r + 1) ≃ SplitIndex r (X ⊕ Fin 2) :=
  (gradedSplitEquiv (X ⊕ Unit) r).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr
      ((Equiv.sumAssoc X Unit Unit).trans (Equiv.sumCongr (Equiv.refl _)
        ((Equiv.sumComm Unit Unit).trans
          ((Equiv.sumCongr finOneEquiv.symm finOneEquiv.symm).trans finSumFinEquiv))))
      (Equiv.refl _)))

/-- The inverse reindexing reads the lower half of the string in its original order. -/
@[simp]
theorem oddGluedIndexEquiv_symm_inl (r : ℕ) (a : Fin r) :
    (oddGluedIndexEquiv X r).symm (.inl a) = .inr ⟨a, by omega⟩ := by
  simp [oddGluedIndexEquiv]

/-- The inverse reindexing sends ordinary definite coordinates back to the definite summand. -/
@[simp]
theorem oddGluedIndexEquiv_symm_inr_inl_inl (r : ℕ) (x : X) :
    (oddGluedIndexEquiv X r).symm (.inr (.inl (.inl x))) = .inl (.inl x) := by
  simp [oddGluedIndexEquiv]

/-- The middle string vector occupies slot `0` in the odd gluing layout. -/
@[simp]
theorem oddGluedIndexEquiv_symm_inr_inl_inr_zero (r : ℕ) :
    (oddGluedIndexEquiv X r).symm (.inr (.inl (.inr 0))) = .inr ⟨r, by omega⟩ := by
  have h : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = .inl 0 :=
    finSumFinEquiv_symm_apply_castAdd (0 : Fin 1)
  rw [oddGluedIndexEquiv]
  simp [h]

/-- The last definite vector occupies slot `1` in the odd gluing layout. -/
@[simp]
theorem oddGluedIndexEquiv_symm_inr_inl_inr_one (r : ℕ) :
    (oddGluedIndexEquiv X r).symm (.inr (.inl (.inr 1))) = .inl (.inr ()) := by
  have h : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = .inr 0 :=
    finSumFinEquiv_symm_last
  rw [oddGluedIndexEquiv]
  simp [h]

/-- The inverse reindexing reads the upper half of the string in reverse order. -/
@[simp]
theorem oddGluedIndexEquiv_symm_inr_inr (r : ℕ) (a : Fin r) :
    (oddGluedIndexEquiv X r).symm (.inr (.inr a)) = .inr ⟨2 * r - a, by omega⟩ := by
  simp [oddGluedIndexEquiv]

/-- Ordinary definite vectors remain in the definite part of the middle summand. -/
@[simp]
theorem oddGluedIndexEquiv_inl_inl (r : ℕ) (x : X) :
    oddGluedIndexEquiv X r (.inl (.inl x)) = .inr (.inl (.inl x)) := by
  rw [← Equiv.eq_symm_apply, oddGluedIndexEquiv_symm_inr_inl_inl]

/-- The last definite vector goes to slot `1` of the two-coordinate block. -/
@[simp]
theorem oddGluedIndexEquiv_inl_inr (r : ℕ) :
    oddGluedIndexEquiv X r (.inl (.inr ())) = .inr (.inl (.inr 1)) := by
  rw [← Equiv.eq_symm_apply, oddGluedIndexEquiv_symm_inr_inl_inr_one]

/-- The string maps to the lower outer summand, slot `0` of the two-coordinate block,
or the upper outer summand in reverse order, according to its position relative to `r`. -/
theorem oddGluedIndexEquiv_inr (r : ℕ) (a : Fin (2 * r + 1)) :
    oddGluedIndexEquiv X r (.inr a) =
      if h : (a : ℕ) < r then .inl ⟨a, h⟩
      else if h' : (a : ℕ) = r then .inr (.inl (.inr 0))
      else .inr (.inr ⟨2 * r - a, by have := a.isLt; lia⟩) := by
  rw [← Equiv.eq_symm_apply]
  split_ifs <;>
    simp only [oddGluedIndexEquiv_symm_inl, oddGluedIndexEquiv_symm_inr_inl_inr_zero,
      oddGluedIndexEquiv_symm_inr_inr, Sum.inr.injEq, Fin.ext_iff] <;> lia

/-- Reindexed into the odd gluing layout, the original graded form has middle block
`diag(1_X, -N, 1)`. -/
theorem reindex_gradedGram_oddGlued [Zero R] [One R] [Neg R] [DecidableEq X]
    (r : ℕ) (N : R) :
    reindex (oddGluedIndexEquiv X r) (oddGluedIndexEquiv X r)
        (gradedGram (X ⊕ Unit) (2 * r + 1) N) =
      splitGram r (fromBlocks (1 : Matrix X X R) 0 0 !![-N, 0; 0, 1]) := by
  rw [reindex_apply, gradedGram_eq_submatrix_splitGram, submatrix_submatrix]
  ext (a | (x | i) | b) (c | (y | j) | d) <;>
    (try fin_cases i) <;> (try fin_cases j) <;>
    simp [gradedSplitEquiv_inr, Matrix.one_apply, Fin.ext_iff] <;>
    split_ifs <;> simp [Matrix.one_apply, Fin.ext_iff] <;> lia

/-- Reindexed into the odd gluing layout, the extension of `H` by the identity on the string
is the identity on the two outer `Fin r` string blocks. On the middle block `X ⊕ Fin 2` it is
`H`, with the last definite vector moved to slot `1`, and slot `0` (the middle string vector)
is a unit coordinate vector. -/
theorem reindex_fromBlocks_oddGluedIndexEquiv [Zero R] [One R] (r : ℕ)
    (H : Matrix (X ⊕ Unit) (X ⊕ Unit) R) :
    reindex (oddGluedIndexEquiv X r) (oddGluedIndexEquiv X r) (fromBlocks H 0 0 1) =
      fromBlocks (1 : Matrix (Fin r) (Fin r) R) 0 0
        (fromBlocks (fromBlocks (of fun i j : X ↦ H (.inl i) (.inl j))
          (of fun i (j : Fin 2) ↦ if j = 0 then 0 else H (.inl i) (.inr ()))
          (of fun (i : Fin 2) j ↦ if i = 0 then 0 else H (.inr ()) (.inl j))
          !![1, 0; 0, H (.inr ()) (.inr ())]) 0 0 (1 : Matrix (Fin r) (Fin r) R)) := by
  ext (a | (x | i) | b) (c | (y | j) | d) <;>
    (try fin_cases i) <;> (try fin_cases j) <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, reindex_apply, submatrix_apply,
      oddGluedIndexEquiv_symm_inl, oddGluedIndexEquiv_symm_inr_inl_inl,
      oddGluedIndexEquiv_symm_inr_inl_inr_zero, oddGluedIndexEquiv_symm_inr_inl_inr_one,
      oddGluedIndexEquiv_symm_inr_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.ext_iff, ite_true]
  -- The remaining goals compare positions on the string, which `omega` decides.
  all_goals split_ifs <;> first | rfl | omega

section
variable [MonoidWithZero R] [StarMul R] [DecidableEq X]

/-- The columns of the glued basis in split coordinates, with the middle string vector and
the last definite vector indexed by `0` and `1` of the two-coordinate block inside the middle
summand. The string vectors are scaled by `u`. The new last definite vector `y′` has
coefficient `u * (↑π⁻¹ * star (↑π⁻¹ : R))` along the middle string vector `z` and
coefficient `star (↑π⁻¹ : R)` along the original last definite vector `y`. -/
def oddGluedBasis (r : ℕ) (u : unitary R) (π : Rˣ) :
    Matrix (SplitIndex r (X ⊕ Fin 2)) (SplitIndex r (X ⊕ Fin 2)) R :=
  fromBlocks ((u : R) • 1) 0 0 (fromBlocks
    (fromBlocks 1 0 0 !![(u : R), (u : R) * (↑π⁻¹ * star (↑π⁻¹ : R));
      0, star (↑π⁻¹ : R)])
    0 0 ((u : R) • 1))

/-- Block formula for the change to the glued basis. -/
theorem oddGluedBasis_def (r : ℕ) (u : unitary R) (π : Rˣ) :
    oddGluedBasis (X := X) r u π =
      fromBlocks ((u : R) • 1) 0 0 (fromBlocks
        (fromBlocks 1 0 0 !![(u : R), (u : R) * (↑π⁻¹ * star (↑π⁻¹ : R));
          0, star (↑π⁻¹ : R)])
        0 0 ((u : R) • 1)) := (rfl)

/-- Entries of the change of basis, reducing on each summand by the block-entry simp rules. -/
@[simp]
theorem oddGluedBasis_apply (r : ℕ) (u : unitary R) (π : Rˣ)
    (i j : SplitIndex r (X ⊕ Fin 2)) :
    oddGluedBasis r u π i j =
      fromBlocks (diagonal fun _ ↦ (u : R)) 0 0 (fromBlocks
        (fromBlocks 1 0 0 !![(u : R), (u : R) * (↑π⁻¹ * star (↑π⁻¹ : R));
          0, star (↑π⁻¹ : R)])
        0 0 (diagonal fun _ ↦ (u : R))) i j := by
  simp only [oddGluedBasis_def, ← diagonal_one, ← diagonal_smul, Pi.smul_def, smul_eq_mul, mul_one]

end

/-- The action of the odd glued basis on a vector in split coordinates: it scales the string
coordinates by `u`, fixes the ordinary definite coordinates, scales the last definite coordinate by
`star π⁻¹`, and adds `u * (π⁻¹ * star π⁻¹)` times it to the middle string coordinate. -/
theorem oddGluedBasis_mulVec [Fintype X] [DecidableEq X] [Semiring R] [StarMul R] (r : ℕ)
    (u : unitary R) (π : Rˣ) (y : SplitIndex r (X ⊕ Fin 2) → R) :
    oddGluedBasis r u π *ᵥ y =
      Sum.elim (fun a ↦ (u : R) * y (.inl a)) (Sum.elim
        (Sum.elim (fun x ↦ y (.inr (.inl (.inl x))))
          ![(u : R) * y (.inr (.inl (.inr 0))) +
              (u : R) * (↑π⁻¹ * star (↑π⁻¹ : R)) * y (.inr (.inl (.inr 1))),
            star (↑π⁻¹ : R) * y (.inr (.inl (.inr 1)))])
        fun b ↦ (u : R) * y (.inr (.inr b))) := by
  simp only [oddGluedBasis_def, fromBlocks_mulVec, smul_mulVec, one_mulVec, zero_mulVec,
    add_zero, zero_add]
  ext (a | (x | i) | b)
  · simp
  · simp
  · fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]
  · simp

/-- The odd glued Gram block formula with middle string norm `-N`, using the split index
layout. For `N = π * star π` this is the Gram matrix in the basis `oddGluedBasis r u π`.
The row and column at slot `1` of the two-coordinate block vanish except for the pairing
`-1` of the normalized definite vector `y′` with the scaled middle string vector. -/
def oddGluedGram [Zero R] [One R] [Neg R] [DecidableEq X] (r : ℕ) (N : R) :
    Matrix (SplitIndex r (X ⊕ Fin 2)) (SplitIndex r (X ⊕ Fin 2)) R :=
  splitGram r (fromBlocks 1 0 0 !![-N, -1; -1, 0])

/-- The odd glued Gram formula with split index layout has an identity block on the
ordinary definite coordinates and the displayed two-by-two block on the glued coordinates. -/
theorem oddGluedGram_def [Zero R] [One R] [Neg R] [DecidableEq X] (r : ℕ) (N : R) :
    oddGluedGram (X := X) r N =
      splitGram r (fromBlocks (1 : Matrix X X R) 0 0 !![-N, -1; -1, 0]) := (rfl)

/-- Entries of the glued Gram matrix, reducing on each summand by the split Gram and
block-entry simp rules. -/
@[simp]
theorem oddGluedGram_apply [Zero R] [One R] [Neg R] [DecidableEq X]
    (r : ℕ) (N : R) (i j : SplitIndex r (X ⊕ Fin 2)) :
    oddGluedGram r N i j =
      splitGram r (fromBlocks (1 : Matrix X X R) 0 0 !![-N, -1; -1, 0]) i j := by
  rw [oddGluedGram_def]

/-- The odd glued Gram matrix is compatible with ring homomorphisms. -/
@[simp]
theorem oddGluedGram_map {S : Type*} [NonAssocRing R] [NonAssocRing S] [DecidableEq X]
    (f : R →+* S) (r : ℕ) (N : R) :
    (oddGluedGram (X := X) r N).map f = oddGluedGram (X := X) r (f N) := by
  rw [oddGluedGram_def, oddGluedGram_def, map_splitGram]
  congr 1
  ext (x | i) (y | j)
  · simp [Matrix.one_apply, apply_ite f]
  · simp
  · simp
  · fin_cases i <;> fin_cases j <;> simp

/-- For original middle string norm `-(π * star π)`, the normalized definite vector `y′`
is isotropic and pairs to `-1` with the scaled middle string vector. -/
private theorem conjTranspose_mul_mul_fin_two [CommRing R] [StarMul R]
    (u : unitary R) (π : Rˣ) :
      (!![(u : R), (u : R) * (↑π⁻¹ * star (↑π⁻¹ : R)); 0, star (↑π⁻¹ : R)])ᴴ *
        !![-((π : R) * star (π : R)), 0; 0, 1] *
        !![(u : R), (u : R) * (↑π⁻¹ * star (↑π⁻¹ : R)); 0, star (↑π⁻¹ : R)] =
      !![-((π : R) * star (π : R)), -1; -1, 0] := by
  have hn : ((π : R) * star (π : R)) * (↑π⁻¹ * star (↑π⁻¹ : R)) = 1 := by
    have hs := (star π).mul_inv
    rw [Units.coe_star, Units.coe_star_inv] at hs
    grind [π.mul_inv]
  have hscaled : star (u : R) * ((π : R) * star (π : R)) * (u : R) =
      (π : R) * star (π : R) := by
    calc
      _ = (star (u : R) * u) * ((π : R) * star (π : R)) := by ring
      _ = _ := by rw [Unitary.coe_star_mul_self, one_mul]
  have hAdj := eta_fin_two
    (!![(u : R), (u : R) * (↑π⁻¹ * star (↑π⁻¹ : R)); 0, star (↑π⁻¹ : R)])ᴴ
  rw [hAdj]
  simp only [conjTranspose_apply, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one,
    star_zero_of_starMul, star_mul, star_star, mul_fin_two, zero_mul, mul_zero, add_zero, zero_add,
    mul_one, mul_neg, neg_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, of_apply, cons_val_zero, cons_val_one,
      cons_val_fin_one, neg_inj]
  · exact hscaled
  · rw [← mul_assoc, hscaled, hn]
  · linear_combination (↑π⁻¹ * star (↑π⁻¹ : R)) * hscaled + hn
  · linear_combination -(↑π⁻¹ * star (↑π⁻¹ : R)) ^ 2 * hscaled -
      (↑π⁻¹ * star (↑π⁻¹ : R)) * hn

/-- If the original middle string norm is `-N` with `N = π * star π`, the odd glued basis
has Gram matrix `oddGluedGram r N`. The split hyperbolic pairs and ordinary definite vectors
retain their entries, and `y′` is isotropic and pairs to `-1` with the scaled middle vector. -/
theorem conjTranspose_oddGluedBasis_mul_mul [CommRing R] [StarMul R] [Fintype X] [DecidableEq X]
    (r : ℕ) (u : unitary R) (π : Rˣ) :
    (oddGluedBasis (X := X) r u π)ᴴ *
      splitGram r (fromBlocks (1 : Matrix X X R) 0 0 !![-((π : R) * star (π : R)), 0; 0, 1]) *
      oddGluedBasis (X := X) r u π =
    oddGluedGram (X := X) r ((π : R) * star (π : R)) := by
  have hone : (1 : Matrix X X R)ᴴ = 1 := by
    simpa only [one_smul, star_one] using conjTranspose_smul_one_of_starMul (n := X) (1 : R)
  simp only [oddGluedBasis_def, oddGluedGram_def, hyperbolicGram_eq_fromBlocks,
    fromBlocks_conjTranspose, conjTranspose_zero_of_starMul, hone,
    conjTranspose_smul_one_of_starMul, fromBlocks_multiply, fromCols_mul_fromBlocks,
    fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
    add_zero, zero_add, smul_mul, Matrix.mul_smul, smul_zero, conjTranspose_mul_mul_fin_two]
  congr 1
  · ext i (j | j)
    · simp
    · simp only [Matrix.smul_apply, smul_eq_mul, fromCols_apply_inr,
        ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  · ext (i | i) j
    · simp
    · have hu : (u : R) * star (u : R) = 1 := Unitary.mul_star_self_of_mem u.property
      simp only [Matrix.smul_apply, smul_eq_mul, fromRows_apply_inr, ← mul_assoc, hu, one_mul]

/-- The odd glued Gram matrix is Hermitian precisely when the middle norm is self-adjoint. -/
@[simp]
theorem isHermitian_oddGluedGram_iff [NonAssocRing R] [StarRing R] [DecidableEq X]
    (r : ℕ) {N : R} :
    (oddGluedGram r N : Matrix (SplitIndex r (X ⊕ Fin 2)) (SplitIndex r (X ⊕ Fin 2)) R).IsHermitian
      ↔ star N = N := by
  constructor
  · intro h
    have hN := h.apply (.inr (.inl (.inr 0))) (.inr (.inl (.inr 0)))
    simpa only [oddGluedGram_apply, hyperbolicGram_middle_middle, fromBlocks_apply₂₂, of_apply,
      cons_val_zero, star_neg, neg_inj] using hN
  · intro hN
    rw [oddGluedGram_def]
    apply isHermitian_hyperbolicGram
    refine IsHermitian.fromBlocks isHermitian_one (by simp) (IsHermitian.ext ?_)
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hN]

/-- Over any commutative ring, the odd glued Gram determinant is a unit for arbitrary `N`. -/
theorem isUnit_det_oddGluedGram [CommRing R] [Fintype X] [DecidableEq X]
    (r : ℕ) (N : R) :
    IsUnit (oddGluedGram (X := X) r N).det := by
  rw [oddGluedGram_def]
  apply isUnit_det_of_right_inverse (B := splitGram r
    (fromBlocks (1 : Matrix X X R) 0 0 !![0, -1; -1, N]))
  have h : (!![-N, -1; -1, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, -1; -1, N] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp
  simp only [splitGram_mul_splitGram, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, add_zero, zero_add, h, fromBlocks_one]

/-- The change of basis for the odd gluing is invertible over the ring containing the
units `u` and `π`. -/
theorem isUnit_det_oddGluedBasis [CommRing R] [StarMul R] [Fintype X] [DecidableEq X]
    (r : ℕ) (u : unitary R) (π : Rˣ) : IsUnit (oddGluedBasis (X := X) r u π).det := by
  simp only [oddGluedBasis_def, det_fromBlocks_zero₂₁, det_smul, det_one, mul_one,
    det_fin_two_of, mul_zero, sub_zero, one_mul]
  have hπ : IsUnit (star (↑π⁻¹ : R)) := by
    rw [← Units.coe_star]
    exact (star π⁻¹).isUnit
  have hu : IsUnit (u : R) := Unitary.isUnit_coe
  exact (hu.pow _).mul ((hu.mul hπ).mul (hu.pow _))

end TauCeti
