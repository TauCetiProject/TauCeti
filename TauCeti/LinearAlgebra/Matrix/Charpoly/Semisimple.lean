/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import TauCeti.Algebra.Group.Conj
public import TauCeti.LinearAlgebra.Charpoly.Semisimple
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.LinearAlgebra.Eigenspace.Diagonalizable

/-!
# Conjugacy of semisimple matrices

`Matrix.isConj_iff_charpoly_eq_of_isSemisimple` applies the semisimple endomorphism
classification to matrices. Its `Matrix.GeneralLinearGroup` version uses `IsConj.units_val_iff`.
A semisimple invertible matrix whose characteristic polynomial splits is conjugate to a diagonal one
(`Matrix.GeneralLinearGroup.exists_isConj_diagonal_of_isSemisimple`).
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

/-- An invertible matrix with semisimple endomorphism whose characteristic polynomial splits is
conjugate in the general linear group to a diagonal matrix. -/
theorem GeneralLinearGroup.exists_isConj_diagonal_of_isSemisimple {K n : Type*} [Field K]
    [Fintype n] [DecidableEq n] {A : GeneralLinearGroup n K}
    (hA : Module.End.IsSemisimple A.val.toLin') (hs : A.val.charpoly.Splits) :
    ∃ d : n → Kˣ, IsConj A (GeneralLinearGroup.diagonal d) := by
  have h0 : IsUnit (A.val.charpoly.coeff 0) := by
    refine isUnit_of_mul_isUnit_right (x := (-1) ^ Fintype.card n) ?_
    rw [← det_eq_sign_charpoly_coeff]
    exact A.val.isUnit_iff_isUnit_det.1 A.isUnit
  obtain ⟨a, ha⟩ := hs.exists_eq_prod_X_sub_C_units A.val.charpoly_monic h0
  let e : n ≃ Fin A.val.charpoly.natDegree :=
    Fintype.equivFinOfCardEq A.val.charpoly_natDegree_eq_dim.symm
  refine ⟨a ∘ e, (isConj_iff_charpoly_eq_of_isSemisimple A hA
    (isSemisimple_toLin'_of_inv_mul_mul_eq_diagonal (E := 1) (d := fun i ↦ (a (e i) : K))
      (by simp))).2 ?_⟩
  rw [coe_diagonal_apply, charpoly_diagonal]
  exact ha.trans (e.prod_comp fun i ↦ Polynomial.X - Polynomial.C (a i : K)).symm

end Matrix
