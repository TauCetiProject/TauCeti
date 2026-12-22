/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import TauCeti.Algebra.Group.Conj
public import TauCeti.LinearAlgebra.Charpoly.Semisimple

/-!
# Conjugacy of semisimple matrices

`Matrix.isConj_iff_charpoly_eq_of_isSemisimple` applies the semisimple endomorphism
classification to matrices. Its `Matrix.GeneralLinearGroup` version uses `IsConj.units_val_iff`.
-/

public section

namespace Matrix

/-- Two square matrices `A` and `B` over a field, with semisimple associated
endomorphisms, are conjugate by an invertible matrix exactly when their characteristic
polynomials agree. -/
theorem isConj_iff_charpoly_eq_of_isSemisimple {K n : Type*}
    [Field K] [Fintype n] [DecidableEq n] (A : Matrix n n K) {B : Matrix n n K}
    (hA : Module.End.IsSemisimple A.toLin') (hB : Module.End.IsSemisimple B.toLin') :
    IsConj A B ↔ A.charpoly = B.charpoly := by
  constructor
  · rintro ⟨P, hP⟩
    exact (Matrix.charpoly_eq_of_mul_eq_mul (Matrix.isUnits_det_units P).ne_zero hP.eq.symm).symm
  · intro h
    obtain ⟨e, he⟩ := (hA.exists_linearEquiv_comp_eq_iff_charpoly_eq hB).2
      (by simpa only [toLin'_apply', charpoly_mulVecLin] using h)
    let E : Matrix n n K ≃ₐ[K] Module.End K (n → K) := toLinAlgEquiv'
    have hc : IsConj (E A) (E B) := by
      refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e, LinearMap.ext fun x ↦ ?_⟩
      simpa only [E, mul_apply_eq_comp, LinearMap.GeneralLinearGroup.coe_ofLinearEquiv,
        toLinAlgEquiv'_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        toLin'_apply', mulVecLin_apply] using LinearMap.congr_fun he x
    exact E.toMulEquiv.isConj_apply_iff.mp hc

/-- Two invertible matrices with semisimple endomorphisms are conjugate in the general
linear group exactly when their underlying matrices have equal characteristic polynomials. -/
theorem GeneralLinearGroup.isConj_iff_charpoly_eq_of_isSemisimple {K n : Type*}
    [Field K] [Fintype n] [DecidableEq n] (A : GeneralLinearGroup n K) {B : GeneralLinearGroup n K}
    (hA : Module.End.IsSemisimple A.val.toLin') (hB : Module.End.IsSemisimple B.val.toLin') :
    IsConj A B ↔ A.val.charpoly = B.val.charpoly :=
  IsConj.units_val_iff.symm.trans (A.val.isConj_iff_charpoly_eq_of_isSemisimple hA hB)

end Matrix
