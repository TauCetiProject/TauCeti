/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Charpoly.Semisimple
public import Mathlib.Algebra.Group.Conj
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Conjugacy of semisimple matrices

`Matrix.isConj_iff_charpoly_eq_of_isSemisimple` specializes the characteristic polynomial
classification of semisimple endomorphisms to square matrices.
-/

public section

namespace Matrix

/-- Two square matrices `A` and `B` over a field, with semisimple associated
endomorphisms, are conjugate by an invertible matrix exactly when their characteristic
polynomials agree. -/
theorem isConj_iff_charpoly_eq_of_isSemisimple {K n : Type*}
    [Field K] [Fintype n] [DecidableEq n] {A B : Matrix n n K}
    (hA : Module.End.IsSemisimple A.toLin') (hB : Module.End.IsSemisimple B.toLin') :
    IsConj A B ↔ A.charpoly = B.charpoly := by
  constructor
  · rintro ⟨P, hP⟩
    have h : P.val * A * (↑(P⁻¹) : Matrix n n K) = B := by
      rw [hP.eq, mul_assoc, Units.mul_inv, mul_one]
    rw [← h, coe_units_inv, charpoly_units_conj]
  · intro h
    obtain ⟨e, he⟩ := (hA.exists_linearEquiv_comp_eq_iff_charpoly_eq hB).2
      (by simpa only [charpoly_toLin'] using h)
    let E : Matrix n n K ≃ₐ[K] Module.End K (n → K) := toLinAlgEquiv'
    have hc : IsConj (E A) (E B) :=
      ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e, he⟩
    have hm : IsConj (E.symm (E A)) (E.symm (E B)) :=
      E.symm.toMulEquiv.toMonoidHom.map_isConj hc
    simpa only [AlgEquiv.symm_apply_apply] using hm

end Matrix
