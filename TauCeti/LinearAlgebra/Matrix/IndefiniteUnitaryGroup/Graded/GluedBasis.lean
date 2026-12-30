/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.EvenGluedBasis
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.OddGluedBasis
public import TauCeti.LinearAlgebra.Matrix.WeightSupport.Submodule

/-!
# The glued basis of a graded space for either parity of the string

A graded space with definite block `X ⊕ Unit` and a string of length `s` has a glued basis for
units `a`, `π` and a unitary `u` of the coefficient ring. For even `s` it is
`TauCeti.evenGluedBasis`, which rescales the two halves of the string. For odd `s` it is
`TauCeti.oddGluedBasis`, which mixes the last definite vector with the middle string vector.
This file packages the two cases on the common index set `(X ⊕ Unit) ⊕ Fin s`.

When `N = π * star π`, the Gram matrix of the glued basis is `TauCeti.gradedGluedGram`: the
graded Gram matrix itself for even `s`, and `TauCeti.oddGluedGram` for odd `s`. Its entries
are `0`, `1`, `-1` and `-N`, so it is defined over any ring containing `N`. It is hermitian when
`N` is self-adjoint, and its determinant is a unit for every `N`.

## Main definitions

* `TauCeti.gradedGluedBasis X s u a π`: the glued basis on `(X ⊕ Unit) ⊕ Fin s`.
* `TauCeti.gradedGluedGram X s N`: its Gram matrix.
* `TauCeti.gradedGluedEvenEquiv`, `TauCeti.gradedGluedOddEquiv`: the index set
  `(X ⊕ Unit) ⊕ Fin s` in the layouts of the even and the odd glued basis.

## Main results

* `TauCeti.gradedGluedBasis_eq_diagonal_of_even`: the explicit diagonal entries of the even basis.
* `TauCeti.isUnit_gradedGluedBasis`: the glued basis is invertible.
* `TauCeti.conjTranspose_gradedGluedBasis_mul_gradedGram_mul`: if `N = π * star π`, the
  graded Gram matrix in the glued basis is `gradedGluedGram X s N`.
* `TauCeti.gradedGluedGram_map`, `TauCeti.isHermitian_gradedGluedGram`,
  `TauCeti.isUnit_det_gradedGluedGram`: the glued Gram matrix is compatible with ring
  homomorphisms, hermitian for self-adjoint `N`, and unimodular.
* `TauCeti.gradedGluedBasis_apply_inl_of_even`: for even `s`, the definite rows of the glued basis
  are those of the identity matrix.
* `TauCeti.gradedGluedBasis_mulVec_inl_inl`, `TauCeti.gradedGluedBasis_mulVec_inl_inr_of_odd`,
  `TauCeti.gradedGluedBasis_mulVec_inr_of_odd`: the action of the glued basis on vectors.
* `TauCeti.gradedGluedBasis_mem_weightSubmodule_zero`: the glued basis has weight zero for the
  grading `TauCeti.gradedGrade`.

## Attribution

This follows `New.gradedLatticeBasis` and `New.Seesaw.isUnimodular_gradedLatticeBasis_gram` in
`grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of lsernau/grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC,
revision `72fead1`).
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} (X : Type*) [DecidableEq X] (s : ℕ)

/-- For even `s`, the string `Fin s` read as `Fin (2 * (s / 2))`. -/
def gradedGluedEvenEquiv (hs : Even s) : (X ⊕ Unit) ⊕ Fin s ≃ (X ⊕ Unit) ⊕ Fin (2 * (s / 2)) :=
  Equiv.sumCongr (Equiv.refl _) (finCongr (Nat.two_mul_div_two_of_even hs).symm)

/-- For odd `s`, the index set `(X ⊕ Unit) ⊕ Fin s` in the split layout of the odd gluing. -/
def gradedGluedOddEquiv (hs : ¬ Even s) :
    (X ⊕ Unit) ⊕ Fin s ≃ SplitIndex (s / 2) (X ⊕ Fin 2) :=
  (Equiv.sumCongr (Equiv.refl _)
    (finCongr (Nat.two_mul_div_two_add_one_of_odd (Nat.not_even_iff_odd.mp hs)).symm)).trans
    (oddGluedIndexEquiv X (s / 2))

variable {X s}

omit [DecidableEq X] in
/-- `gradedGluedEvenEquiv` is the identity on `X ⊕ Unit` and `Fin.cast` on the string. -/
@[simp]
theorem gradedGluedEvenEquiv_apply (hs : Even s) (k : (X ⊕ Unit) ⊕ Fin s) :
    gradedGluedEvenEquiv X s hs k = Sum.map id (Fin.cast (Nat.two_mul_div_two_of_even hs).symm) k :=
  -- `Equiv.sumCongr` and `finCongr` act by `Sum.map` and `Fin.cast`.
  (rfl)

omit [DecidableEq X] in
/-- `gradedGluedOddEquiv` is `oddGluedIndexEquiv` after `Fin.cast` on the string. -/
@[simp]
theorem gradedGluedOddEquiv_apply (hs : ¬ Even s) (k : (X ⊕ Unit) ⊕ Fin s) :
    gradedGluedOddEquiv X s hs k = oddGluedIndexEquiv X (s / 2) (Sum.map id
      (Fin.cast (Nat.two_mul_div_two_add_one_of_odd (Nat.not_even_iff_odd.mp hs)).symm) k) :=
  -- `Equiv.trans`, `Equiv.sumCongr` and `finCongr` act by composition, `Sum.map` and `Fin.cast`.
  (rfl)

/-- For even `s`, the graded Gram matrix is that of the string of length `2 * (s / 2)`. -/
theorem gradedGram_submatrix_gradedGluedEvenEquiv [Zero R] [One R] [Neg R] (hs : Even s)
    (N : R) :
    (gradedGram (X ⊕ Unit) (2 * (s / 2)) N).submatrix (gradedGluedEvenEquiv X s hs)
        (gradedGluedEvenEquiv X s hs) = gradedGram (X ⊕ Unit) s N :=
  gradedGram_submatrix_finCongr _ N

/-- For odd `s`, the graded Gram matrix is the split Gram matrix with middle block
`diag(1, -N, 1)`, read along `gradedGluedOddEquiv`. -/
theorem splitGram_submatrix_gradedGluedOddEquiv [Zero R] [One R] [Neg R] (hs : ¬ Even s)
    (N : R) :
    (splitGram (s / 2) (fromBlocks (1 : Matrix X X R) 0 0 !![-N, 0; 0, 1])).submatrix
        (gradedGluedOddEquiv X s hs) (gradedGluedOddEquiv X s hs) = gradedGram (X ⊕ Unit) s N := by
  rw [← reindex_gradedGram_oddGlued]
  simp only [gradedGluedOddEquiv, reindex_apply, submatrix_submatrix, Equiv.coe_trans,
    Function.comp_def, Equiv.symm_apply_apply]
  -- `Equiv.sumCongr` and `finCongr` act by `Sum.map` and `Fin.cast`.
  exact gradedGram_submatrix_finCongr _ N

variable (X s)

/-- **The glued basis of a graded space.** On the definite block `X ⊕ Unit` and a string of
length `s`, it is `TauCeti.evenGluedBasis (s / 2) u a` for even `s` and
`TauCeti.oddGluedBasis (s / 2) u π` for odd `s`, read on `(X ⊕ Unit) ⊕ Fin s`. Only the even
case uses `a`, and only the odd case uses `π`. -/
def gradedGluedBasis [Fintype X] [Semiring R] [StarMul R] (u : unitary R) (a π : Rˣ) :
    Matrix ((X ⊕ Unit) ⊕ Fin s) ((X ⊕ Unit) ⊕ Fin s) R :=
  if hs : Even s then
    (evenGluedBasis (X := X ⊕ Unit) (s / 2) u a).val.submatrix (gradedGluedEvenEquiv X s hs)
      (gradedGluedEvenEquiv X s hs)
  else
    (oddGluedBasis (X := X) (s / 2) u π).submatrix (gradedGluedOddEquiv X s hs)
      (gradedGluedOddEquiv X s hs)

/-- **The Gram matrix of the glued basis.** It is the graded Gram matrix for even `s` and
`TauCeti.oddGluedGram (s / 2) N` for odd `s`, read on `(X ⊕ Unit) ⊕ Fin s`. -/
def gradedGluedGram [Zero R] [One R] [Neg R] (N : R) :
    Matrix ((X ⊕ Unit) ⊕ Fin s) ((X ⊕ Unit) ⊕ Fin s) R :=
  if hs : Even s then gradedGram (X ⊕ Unit) s N
  else (oddGluedGram (X := X) (s / 2) N).submatrix (gradedGluedOddEquiv X s hs)
    (gradedGluedOddEquiv X s hs)

variable {X s}

/-- For even `s` the glued basis is the even glued basis. -/
theorem gradedGluedBasis_of_even [Fintype X] [Semiring R] [StarMul R] (hs : Even s)
    (u : unitary R) (a π : Rˣ) :
    gradedGluedBasis X s u a π = (evenGluedBasis (X := X ⊕ Unit) (s / 2) u a).val.submatrix
      (gradedGluedEvenEquiv X s hs) (gradedGluedEvenEquiv X s hs) :=
  by simp only [gradedGluedBasis, hs, ↓reduceDIte]

/-- At even string length, the glued basis is diagonal. Its definite entries are `1`, and the
string entries are `u * a⁻¹` in the first half and `u * star a` in the second half. -/
@[simp]
theorem gradedGluedBasis_eq_diagonal_of_even [Fintype X] [Semiring R] [StarMul R]
    (hs : Even s) (u : unitary R) (a π : Rˣ) :
    gradedGluedBasis X s u a π = diagonal (fun
      | .inl _ => 1
      | .inr b => (u : R) * (if b.val < s / 2 then ↑a⁻¹ else star (a : R))) := by
  rw [gradedGluedBasis_of_even hs, evenGluedBasis_val, submatrix_diagonal_equiv]
  congr 1
  funext i
  rcases i with i | b <;> simp [gradedGluedEvenEquiv_apply]

/-- For odd `s` the glued basis is the odd glued basis. -/
theorem gradedGluedBasis_of_not_even [Fintype X] [Semiring R] [StarMul R] (hs : ¬ Even s)
    (u : unitary R) (a π : Rˣ) :
    gradedGluedBasis X s u a π = (oddGluedBasis (X := X) (s / 2) u π).submatrix
      (gradedGluedOddEquiv X s hs) (gradedGluedOddEquiv X s hs) :=
  by simp only [gradedGluedBasis, hs, ↓reduceDIte]

/-- For even `s` the glued Gram matrix is the graded Gram matrix. -/
@[simp]
theorem gradedGluedGram_of_even [Zero R] [One R] [Neg R] (hs : Even s) (N : R) :
    gradedGluedGram X s N = gradedGram (X ⊕ Unit) s N :=
  by simp only [gradedGluedGram, hs, ↓reduceDIte]

/-- For odd `s` the glued Gram matrix is the odd glued Gram matrix. -/
theorem gradedGluedGram_of_not_even [Zero R] [One R] [Neg R] (hs : ¬ Even s) (N : R) :
    gradedGluedGram X s N = (oddGluedGram (X := X) (s / 2) N).submatrix
      (gradedGluedOddEquiv X s hs) (gradedGluedOddEquiv X s hs) :=
  by simp only [gradedGluedGram, hs, ↓reduceDIte]

/-- The glued basis is invertible. -/
theorem isUnit_gradedGluedBasis [Fintype X] [CommRing R] [StarMul R] (u : unitary R)
    (a π : Rˣ) : IsUnit (gradedGluedBasis X s u a π) := by
  by_cases hs : Even s
  · rw [gradedGluedBasis_of_even hs]
    exact (isUnit_submatrix_equiv _ _).2 (evenGluedBasis (s / 2) u a).isUnit
  · rw [gradedGluedBasis_of_not_even hs]
    exact (isUnit_submatrix_equiv _ _).2
      ((isUnit_iff_isUnit_det _).2 (isUnit_det_oddGluedBasis (s / 2) u π))

/-- **The Gram matrix in the glued basis.** If `N = π * star π`, the graded Gram matrix with
middle norm `-N` reads `gradedGluedGram X s N` in the glued basis. -/
theorem conjTranspose_gradedGluedBasis_mul_gradedGram_mul [Fintype X] [CommRing R]
    [StarRing R] {π : Rˣ} {N : R} (hN : (π : R) * star (π : R) = N) (u : unitary R) (a : Rˣ) :
    (gradedGluedBasis X s u a π)ᴴ * gradedGram (X ⊕ Unit) s N * gradedGluedBasis X s u a π =
      gradedGluedGram X s N := by
  by_cases hs : Even s
  · -- The even glued basis preserves the graded Gram matrix.
    rw [gradedGluedBasis_of_even hs, gradedGluedGram_of_even hs,
      ← gradedGram_submatrix_gradedGluedEvenEquiv hs N, conjTranspose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_evenGluedBasis_mul_gradedGram_mul]
  · -- In the split layout the graded Gram matrix has middle block `diag(1, -N, 1)`, which the
    -- odd glued basis carries to `oddGluedGram`.
    rw [gradedGluedBasis_of_not_even hs, gradedGluedGram_of_not_even hs,
      ← splitGram_submatrix_gradedGluedOddEquiv hs N, conjTranspose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv, ← hN, conjTranspose_oddGluedBasis_mul_mul]

/-- The glued Gram matrix is compatible with ring homomorphisms. -/
@[simp]
theorem gradedGluedGram_map {S : Type*} [NonAssocRing R] [NonAssocRing S] (f : R →+* S)
    (N : R) : (gradedGluedGram X s N).map f = gradedGluedGram X s (f N) := by
  by_cases hs : Even s
  · rw [gradedGluedGram_of_even hs, gradedGluedGram_of_even hs, gradedGram_map]
  · rw [gradedGluedGram_of_not_even hs, gradedGluedGram_of_not_even hs, ← submatrix_map,
      oddGluedGram_map]

/-- The glued Gram matrix is hermitian when `N` is self-adjoint. -/
theorem isHermitian_gradedGluedGram [NonAssocRing R] [StarRing R] {N : R}
    (hN : star N = N) : (gradedGluedGram X s N).IsHermitian := by
  by_cases hs : Even s
  · rw [gradedGluedGram_of_even hs]
    exact isHermitian_gradedGram hN
  · rw [gradedGluedGram_of_not_even hs]
    exact ((isHermitian_oddGluedGram_iff (s / 2)).2 hN).submatrix _

/-- The glued Gram matrix is unimodular for every `N`. -/
theorem isUnit_det_gradedGluedGram [Fintype X] [CommRing R] (N : R) :
    IsUnit (gradedGluedGram X s N).det := by
  by_cases hs : Even s
  · rw [gradedGluedGram_of_even hs]
    exact isUnit_det_gradedGram_of_even hs N
  · rw [gradedGluedGram_of_not_even hs, det_submatrix_equiv_self]
    exact isUnit_det_oddGluedGram (s / 2) N

/-- For even `s`, the rows of the glued basis at the definite indices `X ⊕ Unit` are those of
the identity matrix. -/
theorem gradedGluedBasis_apply_inl_of_even [Fintype X] [Semiring R] [StarMul R] (hs : Even s)
    (u : unitary R) (a π : Rˣ) (i : X ⊕ Unit) (j : (X ⊕ Unit) ⊕ Fin s) :
    gradedGluedBasis X s u a π (.inl i) j = if (.inl i : (X ⊕ Unit) ⊕ Fin s) = j then 1 else 0 := by
  simp [hs, diagonal_apply]

/-- The glued basis acts as the identity on the ordinary definite coordinates `X`, for any string
length `s`. -/
@[simp]
theorem gradedGluedBasis_mulVec_inl_inl [Fintype X] [Semiring R] [StarMul R]
    (u : unitary R) (a π : Rˣ) (y : (X ⊕ Unit) ⊕ Fin s → R) (i : X) :
    (gradedGluedBasis X s u a π *ᵥ y) (.inl (.inl i)) = y (.inl (.inl i)) := by
  by_cases hs : Even s
  · simp [mulVec, dotProduct, gradedGluedBasis_apply_inl_of_even hs]
  · rw [gradedGluedBasis_of_not_even hs, submatrix_mulVec_equiv, oddGluedBasis_mulVec]
    simp [gradedGluedOddEquiv]

/-- For odd `s`, the glued basis scales the last definite coordinate by `star π⁻¹`. -/
theorem gradedGluedBasis_mulVec_inl_inr_of_odd [Fintype X] [Semiring R] [StarMul R] (hs : Odd s)
    (u : unitary R) (a π : Rˣ) (y : (X ⊕ Unit) ⊕ Fin s → R) :
    (gradedGluedBasis X s u a π *ᵥ y) (.inl (.inr ())) = star (↑π⁻¹ : R) * y (.inl (.inr ())) := by
  rw [gradedGluedBasis_of_not_even (Nat.not_even_iff_odd.2 hs), submatrix_mulVec_equiv,
    oddGluedBasis_mulVec]
  simp [gradedGluedOddEquiv]

/-- For odd `s`, the glued basis scales each string coordinate by `u`, and at the middle string
vector `2 * b + 1 = s` adds `u * (π⁻¹ * star π⁻¹)` times the last definite coordinate. -/
theorem gradedGluedBasis_mulVec_inr_of_odd [Fintype X] [Semiring R] [StarMul R] (hs : Odd s)
    (u : unitary R) (a π : Rˣ) (y : (X ⊕ Unit) ⊕ Fin s → R) (b : Fin s) :
    (gradedGluedBasis X s u a π *ᵥ y) (.inr b) =
      if 2 * b.val + 1 = s then
        (u : R) * y (.inr b) + (u : R) * (↑π⁻¹ * star (↑π⁻¹ : R)) * y (.inl (.inr ()))
      else (u : R) * y (.inr b) := by
  have hs_eq : 2 * (s / 2) + 1 = s := Nat.two_mul_div_two_add_one_of_odd hs
  have hb_lt : b.val < s := b.isLt
  rw [gradedGluedBasis_of_not_even (Nat.not_even_iff_odd.2 hs), submatrix_mulVec_equiv,
    oddGluedBasis_mulVec]
  simp only [Function.comp_apply, gradedGluedOddEquiv_apply, Sum.map_inr, oddGluedIndexEquiv_inr,
    Fin.val_cast]
  split_ifs with hlt hmid hmid'
  · omega
  · simp [gradedGluedOddEquiv]
  · simp [gradedGluedOddEquiv,
      show (⟨s / 2, by omega⟩ : Fin s) = b from Fin.ext (by dsimp; omega)]
  · omega
  · omega
  · simp [gradedGluedOddEquiv,
      show (⟨2 * (s / 2) - (2 * (s / 2) - b.val), by omega⟩ : Fin s) = b from
        Fin.ext (by dsimp; omega)]

/-- The glued basis has weight zero for the grading `gradedGrade`: its entries between indices of
different grades vanish. In an odd string the last definite vector and the middle string vector,
which can mix, both have grade zero. -/
theorem gradedGluedBasis_mem_weightSubmodule_zero [Fintype X] [Semiring R] [StarMul R]
    (u : unitary R) (a π : Rˣ) :
    gradedGluedBasis X s u a π ∈ weightSubmodule R (gradedGrade (X ⊕ Unit) s) 0 := by
  by_cases hs : Even s
  · rw [gradedGluedBasis_of_even hs, evenGluedBasis_val, submatrix_diagonal_equiv]
    exact diagonal_mem_weightSubmodule_zero _ _
  have ho : Odd s := Nat.not_even_iff_odd.mp hs
  refine mem_weightSubmodule.mpr fun i j hij ↦ ?_
  have hne : i ≠ j := fun h ↦ hij (by rw [h, sub_self])
  have hsingle : Pi.single (M := fun _ ↦ R) j 1 i = 0 := by
    rw [Pi.single_eq_of_ne hne]
  rw [← col_apply (gradedGluedBasis X s u a π) j i, ← mulVec_single_one]
  rcases i with (i | ⟨⟩) | b
  · rw [gradedGluedBasis_mulVec_inl_inl, hsingle]
  · rw [gradedGluedBasis_mulVec_inl_inr_of_odd ho, hsingle, mul_zero]
  · rw [gradedGluedBasis_mulVec_inr_of_odd ho, hsingle, mul_zero]
    by_cases hb : 2 * b.val + 1 = s
    · have hgrade : gradedGrade (X ⊕ Unit) s (.inr b) = 0 := by
        rw [gradedGrade_inr]
        omega
      have hlast : (.inl (.inr ()) : (X ⊕ Unit) ⊕ Fin s) ≠ j := by
        intro h
        apply hij
        rw [← h, hgrade, gradedGrade_inl, sub_self]
      simp only [ite_eq_left hb, Pi.single_eq_of_ne hlast, mul_zero, zero_add]
    · simp only [ite_eq_right hb]

end TauCeti
