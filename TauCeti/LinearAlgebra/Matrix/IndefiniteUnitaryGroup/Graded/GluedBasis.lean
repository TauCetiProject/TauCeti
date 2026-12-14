/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.EvenGluedBasis
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.OddGluedBasis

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

## Main results

* `TauCeti.isUnit_gradedGluedBasis`: the glued basis is invertible.
* `TauCeti.conjTranspose_gradedGluedBasis_mul_gradedGram_mul`: if `N = π * star π`, the
  graded Gram matrix in the glued basis is `gradedGluedGram X s N`.
* `TauCeti.gradedGluedGram_map`, `TauCeti.isHermitian_gradedGluedGram`,
  `TauCeti.isUnit_det_gradedGluedGram`: the glued Gram matrix is compatible with ring
  homomorphisms, hermitian for self-adjoint `N`, and unimodular.

## Attribution

This follows `New.gradedLatticeBasis` and `New.Seesaw.isUnimodular_gradedLatticeBasis_gram` in
`New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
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

/-- Changing the length of the string along an equality does not change the graded Gram
matrix. -/
theorem gradedGram_submatrix_finCongr [Zero R] [One R] [Neg R] {s' : ℕ} (h : s = s') (N : R) :
    (gradedGram X s' N).submatrix (Equiv.sumCongr (Equiv.refl X) (finCongr h))
        (Equiv.sumCongr (Equiv.refl X) (finCongr h)) = gradedGram X s N := by
  subst h
  simp

/-- For even `s`, the graded Gram matrix is that of the string of length `2 * (s / 2)`. -/
theorem gradedGram_submatrix_gradedGluedEvenEquiv [Zero R] [One R] [Neg R] (hs : Even s)
    (N : R) :
    (gradedGram (X ⊕ Unit) (2 * (s / 2)) N).submatrix (gradedGluedEvenEquiv X s hs)
        (gradedGluedEvenEquiv X s hs) = gradedGram (X ⊕ Unit) s N :=
  gradedGram_submatrix_finCongr _ N

variable (X s)

/-- **The glued basis of a graded space.** On the definite block `X ⊕ Unit` and a string of
length `s`, it is `TauCeti.evenGluedBasis (s / 2) u a` for even `s` and
`TauCeti.oddGluedBasis (s / 2) u π` for odd `s`, read on `(X ⊕ Unit) ⊕ Fin s`. -/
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

/-- The glued basis is invertible. -/
theorem isUnit_gradedGluedBasis [Fintype X] [CommRing R] [StarMul R] (u : unitary R)
    (a π : Rˣ) : IsUnit (gradedGluedBasis X s u a π) := by
  unfold gradedGluedBasis
  split_ifs with hs
  · exact (isUnit_submatrix_equiv _ _).2 (evenGluedBasis (s / 2) u a).isUnit
  · exact (isUnit_submatrix_equiv _ _).2
      ((isUnit_iff_isUnit_det _).2 (isUnit_det_oddGluedBasis (s / 2) u π))

/-- **The Gram matrix in the glued basis.** If `N = π * star π`, the graded Gram matrix with
middle norm `-N` reads `gradedGluedGram X s N` in the glued basis. -/
theorem conjTranspose_gradedGluedBasis_mul_gradedGram_mul [Fintype X] [CommRing R]
    [StarRing R] (u : unitary R) (a : Rˣ) {π : Rˣ} {N : R} (hN : (π : R) * star (π : R) = N) :
    (gradedGluedBasis X s u a π)ᴴ * gradedGram (X ⊕ Unit) s N * gradedGluedBasis X s u a π =
      gradedGluedGram X s N := by
  unfold gradedGluedBasis gradedGluedGram
  split_ifs with hs
  · -- The even case: the even glued basis preserves the graded Gram matrix.
    rw [← gradedGram_submatrix_gradedGluedEvenEquiv hs N, conjTranspose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_evenGluedBasis_mul_gradedGram_mul]
  · -- The odd case: in the split layout the graded Gram matrix has middle block
    -- `diag(1, -N, 1)`, which the odd glued basis carries to `oddGluedGram`.
    have hodd := Nat.two_mul_div_two_add_one_of_odd (Nat.not_even_iff_odd.mp hs)
    have hG : gradedGram (X ⊕ Unit) s N =
        (splitGram (s / 2) (fromBlocks (1 : Matrix X X R) 0 0
          !![-((π : R) * star (π : R)), 0; 0, 1])).submatrix (gradedGluedOddEquiv X s hs)
          (gradedGluedOddEquiv X s hs) := by
      rw [hN, ← reindex_gradedGram_oddGlued, reindex_apply, submatrix_submatrix,
        gradedGluedOddEquiv, Equiv.coe_trans, ← Function.comp_assoc, Equiv.symm_comp_self,
        Function.id_comp, gradedGram_submatrix_finCongr hodd.symm]
    rw [hG, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      conjTranspose_oddGluedBasis_mul_mul, hN]

/-- The glued Gram matrix is compatible with ring homomorphisms. -/
@[simp]
theorem gradedGluedGram_map {S : Type*} [NonAssocRing R] [NonAssocRing S] (f : R →+* S)
    (N : R) : (gradedGluedGram X s N).map f = gradedGluedGram X s (f N) := by
  unfold gradedGluedGram
  split_ifs with hs
  · exact gradedGram_map f N
  · rw [← submatrix_map, oddGluedGram_def, oddGluedGram_def, map_splitGram]
    congr 2
    ext (x | i) (y | j)
    · simp [Matrix.one_apply, apply_ite f]
    · simp
    · simp
    · fin_cases i <;> fin_cases j <;> simp

/-- The glued Gram matrix is hermitian when `N` is self-adjoint. -/
theorem isHermitian_gradedGluedGram [NonAssocRing R] [StarRing R] {N : R}
    (hN : star N = N) : (gradedGluedGram X s N).IsHermitian := by
  unfold gradedGluedGram
  split_ifs with hs
  · exact isHermitian_gradedGram hN
  · exact ((isHermitian_oddGluedGram_iff (s / 2)).2 hN).submatrix _

/-- The glued Gram matrix is unimodular for every `N`. -/
theorem isUnit_det_gradedGluedGram [Fintype X] [CommRing R] (N : R) :
    IsUnit (gradedGluedGram X s N).det := by
  unfold gradedGluedGram
  split_ifs with hs
  · exact isUnit_det_gradedGram_of_even hs N
  · rw [det_submatrix_equiv_self]
    exact isUnit_det_oddGluedGram (s / 2) N

end TauCeti
