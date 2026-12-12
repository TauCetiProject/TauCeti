/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Basic

/-!
# Symplectic similitudes in genus one

The equivalence `TauCeti.GSp.mulEquivGeneralLinearGroup` identifies `GSp (Fin 1) R` with
`GL (Fin 2) R`, with the first coordinate in the left summand and the second in the right summand.
It preserves the underlying matrix entries and identifies the multiplier with the determinant.
The comparison commutes with ring homomorphisms, so it also identifies reduction maps.
The inclusion `Matrix.SpecialLinearGroup.toGSp` sends special linear matrices to
genus-one similitudes of multiplier one.

This is the genus-one form identity of Scholze, *On torsion in the cohomology of locally
symmetric varieties* (2015), §3.1, expressed in the two matrix indexing conventions.
-/

public section

open Matrix

namespace TauCeti.GSp

variable (R : Type*) [CommRing R]

/-- In genus one the symplectic similitude group is `GL₂`, with the left coordinate first. -/
def mulEquivGeneralLinearGroup : GSp (Fin 1) R ≃* GL (Fin 2) R :=
  ((MulEquiv.subgroupCongr (eq_top_of_unique (Fin 1) R)).trans Subgroup.topEquiv).trans
    (GeneralLinearGroup.reindex R finSumFinEquiv)

variable {R}

/-- The matrix of the genus-one comparison is obtained by concatenating the two coordinates. -/
@[simp]
theorem coe_mulEquivGeneralLinearGroup (M : GSp (Fin 1) R) :
    (mulEquivGeneralLinearGroup R M : Matrix (Fin 2) (Fin 2) R) =
      ((M : GL (Fin 1 ⊕ Fin 1) R) : Matrix _ _ R).submatrix
        (finSumFinEquiv (m := 1) (n := 1)).symm (finSumFinEquiv (m := 1) (n := 1)).symm :=
  (rfl)

/-- The inverse genus-one comparison reads the first coordinate into the left summand. -/
@[simp]
theorem coe_mulEquivGeneralLinearGroup_symm (M : GL (Fin 2) R) :
    (((mulEquivGeneralLinearGroup R).symm M : GSp (Fin 1) R) : GL (Fin 1 ⊕ Fin 1) R).val =
      (M : Matrix (Fin 2) (Fin 2) R).submatrix finSumFinEquiv finSumFinEquiv :=
  (rfl)

/-- In the genus-one comparison the similitude multiplier is the determinant. -/
@[simp]
theorem det_mulEquivGeneralLinearGroup (M : GSp (Fin 1) R) :
    GeneralLinearGroup.det (mulEquivGeneralLinearGroup R M) = multiplier (Fin 1) R M := by
  apply Units.ext
  simp [GeneralLinearGroup.val_det_apply, multiplier_eq_det, Matrix.det_submatrix_equiv_self]

/-- The genus-one identification commutes with change of coefficient ring. -/
@[simp]
theorem mulEquivGeneralLinearGroup_map {S : Type*} [CommRing S] (f : R →+* S)
    (M : GSp (Fin 1) R) :
    mulEquivGeneralLinearGroup S (map (Fin 1) f M) =
      GeneralLinearGroup.map f (mulEquivGeneralLinearGroup R M) := by
  apply Units.ext
  ext i j
  simp

/-- The inverse genus-one identification commutes with change of coefficient ring. -/
@[simp]
theorem map_mulEquivGeneralLinearGroup_symm {S : Type*} [CommRing S] (f : R →+* S)
    (M : GL (Fin 2) R) :
    map (Fin 1) f ((mulEquivGeneralLinearGroup R).symm M) =
      (mulEquivGeneralLinearGroup S).symm (GeneralLinearGroup.map f M) := by
  apply (mulEquivGeneralLinearGroup S).injective
  simp

end TauCeti.GSp

namespace Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

/-- The genus-one inclusion `SL₂(R) → GSp₂(R)`, with the first coordinate in the left summand. -/
def toGSp : SpecialLinearGroup (Fin 2) R →* TauCeti.GSp (Fin 1) R :=
  (TauCeti.GSp.mulEquivGeneralLinearGroup R).symm.toMonoidHom.comp toGL

/-- The matrix of the genus-one inclusion, in sum coordinates. -/
@[simp]
theorem coe_toGSp (M : SpecialLinearGroup (Fin 2) R) :
    ((toGSp M : TauCeti.GSp (Fin 1) R) : GL (Fin 1 ⊕ Fin 1) R).val =
      (M : Matrix (Fin 2) (Fin 2) R).submatrix finSumFinEquiv finSumFinEquiv := by
  simp [toGSp]

/-- The genus-one comparison sends the inclusion of a special linear matrix to its underlying
invertible matrix. -/
@[simp]
theorem mulEquivGeneralLinearGroup_toGSp (M : SpecialLinearGroup (Fin 2) R) :
    TauCeti.GSp.mulEquivGeneralLinearGroup R (toGSp M) = toGL M := by
  simp [toGSp]

/-- The genus-one inclusion is injective. -/
theorem toGSp_injective : Function.Injective (toGSp (R := R)) :=
  (TauCeti.GSp.mulEquivGeneralLinearGroup R).symm.injective.comp toGL_injective

/-- A special linear matrix has similitude multiplier one. -/
@[simp]
theorem multiplier_toGSp (M : SpecialLinearGroup (Fin 2) R) :
    TauCeti.GSp.multiplier (Fin 1) R (toGSp M) = 1 := by
  rw [← TauCeti.GSp.det_mulEquivGeneralLinearGroup]
  simp

/-- The inclusion of `SL₂` into `GSp₂` commutes with ring homomorphisms. -/
@[simp]
theorem map_toGSp (M : SpecialLinearGroup (Fin 2) R) {S : Type*} [CommRing S]
    (f : R →+* S) :
    TauCeti.GSp.map (Fin 1) f (toGSp M) = toGSp (map f M) := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  simp

end Matrix.SpecialLinearGroup
