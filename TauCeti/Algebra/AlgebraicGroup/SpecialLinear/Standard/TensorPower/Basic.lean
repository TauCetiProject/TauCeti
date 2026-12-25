/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.ChangeBasis
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Tensor.Product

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

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u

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
noncomputable def standardTensorPowBasis (n : ℕ) :
    (m : ℕ) → Module.Basis (Fin m → Fin n) R (standardTensorPow R n m)
  | 0 => Module.Basis.singleton _ R
  | m + 1 =>
    let b : Module.Basis (Fin n) R (standardRep R n) := Pi.basisFun R (Fin n)
    (b.tensorProduct (standardTensorPowBasis n m)).reindex (Fin.consEquiv fun _ ↦ Fin n)

/-- In the basis of tensors of standard basis vectors, the matrix coefficients of a tensor power of
the standard representation of `SLₙ` are the products of the entries of the generic matrix. -/
theorem coefficientMatrix_standardTensorPowBasis (n m : ℕ) (i j : Fin m → Fin n) :
    Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (standardTensorPowBasis R n m) i j =
      ∏ s, Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n) (Pi.basisFun R (Fin n))
        (i s) (j s) := by
  induction m with
  | zero =>
    rw [Fin.prod_univ_zero, Comodule.coefficientMatrix_apply]
    refine (Comodule.matrixCoefficient_trivial _ _).trans ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Subsingleton.elim i j,
      Finsupp.single_eq_same, one_smul]
  | succ m ih =>
    rw [Fin.prod_univ_succ, ← Fin.cons_self_tail i, ← Fin.cons_self_tail j]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← ih, standardTensorPowBasis]
    refine (congrFun₂ (Comodule.coefficientMatrix_reindex _ _) _ _).trans ?_
    exact congrFun₂ (Comodule.coefficientMatrix_tensorProduct (Pi.basisFun R (Fin n))
      (standardTensorPowBasis R n m)) (i 0, Fin.tail i) (j 0, Fin.tail j)

end TauCeti.SpecialLinear
