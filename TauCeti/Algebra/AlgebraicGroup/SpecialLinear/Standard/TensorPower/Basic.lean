/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Tensor.PowerMatrix
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.BaseChange

/-!
# Tensor powers of the standard representation of `SLₙ`

Let `V = Rⁿ` be the standard representation of `SLₙ` over a commutative ring `R`. This file fixes
names for `V` and for its tensor powers `V^{⊗ m}` as objects of the category of finitely generated
representations. The tensors of standard basis vectors form a basis of `V^{⊗ m}`, in which the
matrix coefficients are the products of `m` entries of the generic matrix.

## Main definitions

* `TauCeti.SpecialLinear.standardRep`: the standard representation.
* `TauCeti.SpecialLinear.standardTensorPow`: its tensor powers.
* `TauCeti.SpecialLinear.standardTensorPowBasis`: the basis of tensors of standard basis vectors.

## Main results

* `TauCeti.SpecialLinear.coefficientMatrix_standardTensorPowBasis`: the matrix coefficients of
  `V^{⊗ m}` in this basis.
* `TauCeti.SpecialLinear.coordinateHopfAlgebraBaseChangeIso_hom_coefficientMatrix`: these matrix
  coefficients are compatible with base change.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u v

attribute [local instance] standardComodule Comodule.tensor

variable (R : Type u) [CommRing R]

/-- The standard representation of `SLₙ` on `Rⁿ`, as an object of the category of finitely generated
representations. -/
noncomputable abbrev standardRep (n : ℕ) : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n) :=
  FGComoduleCat.of (Fin n → R)

/-- The `m`-th tensor power of the standard representation of `SLₙ`. -/
noncomputable abbrev standardTensorPow (n m : ℕ) :
    FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n) :=
  tensorPow (standardRep R n) m

/-- The basis of the `m`-th tensor power of the standard representation of `SLₙ` which consists of
the tensors `e_{i 0} ⊗ ⋯ ⊗ e_{i (m - 1)}` of standard basis vectors. -/
noncomputable abbrev standardTensorPowBasis (n m : ℕ) :
    Module.Basis (Fin m → Fin n) R (standardTensorPow R n m) :=
  Module.Basis.tensorPowBasis (V := standardRep R n) (Pi.basisFun R (Fin n)) m

/-- In the basis of tensors of standard basis vectors, the matrix coefficients of a tensor power of
the standard representation of `SLₙ` are the products of the entries of the generic matrix. -/
theorem coefficientMatrix_standardTensorPowBasis (n m : ℕ) (i j : Fin m → Fin n) :
    Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (standardTensorPowBasis R n m) i j =
      ∏ s, Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n))
        (i s) (j s) :=
  -- The comodule underlying `standardRep R n` is `Fin n → R` by definition of `FGComoduleCat.of`.
  (congrFun₂ (Module.Basis.coefficientMatrix_tensorPowBasis (V := standardRep R n) _ m) i j).trans
    (Matrix.kroneckerPower_apply ..)

attribute [local instance] Comodule.baseChange in
/-- The base change of the coordinate Hopf algebra of `SLₙ` takes the matrix coefficients of the
base change of `V^{⊗ m}` to those of the `m`-th tensor power of the standard representation over the
new base ring. -/
theorem coordinateHopfAlgebraBaseChangeIso_hom_coefficientMatrix (K : Type max u v) [CommRing K]
    [Algebra R K] (n m : ℕ) (i j : Fin m → Fin n) :
    (coordinateHopfAlgebraBaseChangeIso R K n).hom.hom (Comodule.coefficientMatrix
        (C := K ⊗[R] coordinateHopfAlgebra R n) ((standardTensorPowBasis R n m).baseChange K) i j) =
      Comodule.coefficientMatrix (C := coordinateHopfAlgebra K n)
        (standardTensorPowBasis K n m) i j := by
  rw [Comodule.coefficientMatrix_baseChange, Matrix.map_apply, TensorProduct.mk_apply,
    coefficientMatrix_standardTensorPowBasis, coefficientMatrix_standardTensorPowBasis,
    ← Algebra.TensorProduct.includeRight_apply, map_prod, map_prod]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [coefficientMatrix_basisFun, coefficientMatrix_basisFun]
  exact coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix R K n (i s) (j s)

end TauCeti.SpecialLinear
