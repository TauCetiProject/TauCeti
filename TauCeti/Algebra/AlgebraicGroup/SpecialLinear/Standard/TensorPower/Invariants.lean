/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.TensorPower.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
import TauCeti.Algebra.Coalgebra.Comodule.Fixed.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Flat
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Intertwiner

/-!
# The number of invariants of `SLₙ` in a tensor power of the standard representation

Let `V` be the standard representation of `SLₙ`. The dimension of the space of `SLₙ`-invariants of
`V^{⊗ m}` over a field of characteristic zero is at most the dimension over any other field. The
reason is that `V^{⊗ m}` is defined over `ℤ`: the rank of the invariants over `ℤ` is the dimension
in characteristic zero, and the reduction of the invariants to a field stays linearly independent.

Classically the two dimensions are equal, because the tensor powers of `V` have good filtrations.
This file does not prove the other inequality.

## Main results

* `TauCeti.SpecialLinear.finrank_fixedSubcomodule_standardTensorPow_le_of_charZero`: the comparison
  of the two dimensions.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.10 and I.4.18.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u v

attribute [local instance] standardComodule Comodule.tensor

section BaseChange

variable (R : Type u) (K : Type max u v) [CommRing R] [Field K] [Algebra R K] (n m : ℕ)

attribute [local instance] Comodule.baseChange

/-- The invariants of a tensor power of the standard representation over `K` have the dimension of
the invariants of the base change of the tensor power over `R`. -/
private theorem finrank_fixedSubcomodule_standardTensorPow_baseChange :
    Module.finrank K (Comodule.fixedSubcomodule K (K ⊗[R] coordinateHopfAlgebra R n)
        (K ⊗[R] standardTensorPow R n m)).toSubmodule =
      Module.finrank K (Comodule.fixedSubcomodule K (coordinateHopfAlgebra K n)
        (standardTensorPow K n m)).toSubmodule := by
  let b := (standardTensorPowBasis R n m).baseChange K
  let b' := standardTensorPowBasis K n m
  let e := coordinateHopfAlgebraBaseChangeIso R K n
  have he : Function.Injective e.hom.hom := (ConcreteCategory.bijective_of_isIso e.hom).injective
  have hcoeff (i j : Fin n) : e.hom.hom (1 ⊗ₜ Comodule.coefficientMatrix
      (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n)) i j) = Comodule.coefficientMatrix
      (C := coordinateHopfAlgebra K n) (Pi.basisFun K (Fin n)) i j := by
    rw [coefficientMatrix_basisFun, coefficientMatrix_basisFun]
    exact coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix R K n i j
  have hmat (i j : Fin m → Fin n) : e.hom.hom (Comodule.coefficientMatrix
      (C := K ⊗[R] coordinateHopfAlgebra R n) b i j) =
        Comodule.coefficientMatrix (C := coordinateHopfAlgebra K n) b' i j := by
    rw [Comodule.coefficientMatrix_baseChange, Matrix.map_apply, TensorProduct.mk_apply,
      coefficientMatrix_standardTensorPowBasis, coefficientMatrix_standardTensorPowBasis,
      ← Algebra.TensorProduct.includeRight_apply, map_prod, map_prod]
    exact Finset.prod_congr rfl fun s _ ↦ hcoeff (i s) (j s)
  have halg (c : K) : e.hom.hom (algebraMap K (K ⊗[R] coordinateHopfAlgebra R n) c) =
      algebraMap K (coordinateHopfAlgebra K n) c := AlgHomClass.commutes e.hom.hom c
  have key (y : (Fin m → Fin n) → K) :
      b.equivFun.symm y ∈ Comodule.fixedSubcomodule K (K ⊗[R] coordinateHopfAlgebra R n)
          (K ⊗[R] standardTensorPow R n m) ↔
        b'.equivFun.symm y ∈ Comodule.fixedSubcomodule K (coordinateHopfAlgebra K n)
          (standardTensorPow K n m) := by
    rw [Comodule.mem_fixedSubcomodule, Comodule.mem_fixedSubcomodule,
      b.coact_equivFun_symm_eq_tmul_one_iff, b'.coact_equivFun_symm_eq_tmul_one_iff, funext_iff,
      funext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [← he.eq_iff]
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, map_sum, map_mul, hmat, halg]
  refine ((b.equivFun.trans b'.equivFun.symm).ofSubmodules _ _ ?_).finrank_eq
  ext z
  obtain ⟨y, rfl⟩ := b'.equivFun.symm.surjective z
  rw [Submodule.mem_map_equiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
  exact key y

end BaseChange

/-- **The dimension of the `SLₙ`-invariants of a tensor power of the standard representation is
smallest in characteristic zero.** -/
theorem finrank_fixedSubcomodule_standardTensorPow_le_of_charZero (F : Type u) (K : Type v)
    [Field F] [CharZero F] [Field K] (n m : ℕ) :
    Module.finrank F (Comodule.fixedSubcomodule F (coordinateHopfAlgebra F n)
        (standardTensorPow F n m)).toSubmodule ≤
      Module.finrank K (Comodule.fixedSubcomodule K (coordinateHopfAlgebra K n)
        (standardTensorPow K n m)).toSubmodule := by
  have : Module.Free ℤ (standardTensorPow ℤ n m) := .of_basis (standardTensorPowBasis ℤ n m)
  rw [← finrank_fixedSubcomodule_standardTensorPow_baseChange.{0, u} ℤ F,
    ← finrank_fixedSubcomodule_standardTensorPow_baseChange.{0, v} ℤ K,
    Comodule.finrank_fixedSubcomodule_baseChange]
  exact Comodule.finrank_fixedSubcomodule_le_baseChange ℤ _ _ K

end TauCeti.SpecialLinear
