/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Bifunctor.TwoTermSupport
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Coefficients

/-!
# Tensoring with a module of coefficients placed in degree zero

Let `P` be a cochain complex of modules over a commutative ring `A` and `N` an `A`-module. The
complex `N ⊗_A P` with terms `N ⊗_A Pⁿ` (`HomologicalComplex.tensorCoefficients`) is the tensor
product of complexes of `N`, placed in degree zero, with `P`. So for K-flat `P` it computes the
derived tensor product of `N` with `P`.

## Main definitions

* `CochainComplex.tensorCoefficientsIsoSingleTensor`: the isomorphism between the two complexes.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex

universe u

namespace CochainComplex

variable {A : Type u} [CommRing A] (P : CochainComplex (ModuleCat.{u} A) ℤ)

/-- The complex `N ⊗_A P` is the tensor product of `P` with `N` placed in degree zero. -/
def tensorCoefficientsIsoSingleTensor (N : ModuleCat.{u} A) :
    P.tensorCoefficients.obj N ≅ (single (ModuleCat.{u} A) (.up ℤ) 0).obj N ⊗ P :=
  (((curriedTensor (ModuleCat.{u} A)).mapBifunctorSingleRowZeroNatIso N).app P).symm

/-- In degree `n`, `tensorCoefficientsIsoSingleTensor` identifies `N` with the term in degree zero
of the single complex and includes the summand of bidegree `(0, n)`. -/
@[simp]
theorem tensorCoefficientsIsoSingleTensor_hom_f (N : ModuleCat.{u} A) (n : ℤ) :
    (P.tensorCoefficientsIsoSingleTensor N).hom.f n =
      (singleObjXSelf (.up ℤ) 0 N).inv ▷ P.X n ≫ ιTensorObj _ P 0 n n (zero_add n) :=
  (curriedTensor (ModuleCat.{u} A)).mapBifunctorSingleRowZeroNatIso_inv_app_f N P n

/-- On the summand of bidegree `(0, n)`, the inverse of `tensorCoefficientsIsoSingleTensor` is the
identification of the term in degree zero of the single complex with `N`. -/
@[reassoc (attr := simp)]
theorem ι_tensorCoefficientsIsoSingleTensor_inv_f (N : ModuleCat.{u} A) (n : ℤ) :
    ιTensorObj ((single (ModuleCat.{u} A) (.up ℤ) 0).obj N) P 0 n n (zero_add n) ≫
        (P.tensorCoefficientsIsoSingleTensor N).inv.f n =
      (singleObjXSelf (.up ℤ) 0 N).hom ▷ P.X n :=
  (curriedTensor (ModuleCat.{u} A)).ι_mapBifunctorSingleRowZeroNatIso_hom_app_f N P n

end CochainComplex
