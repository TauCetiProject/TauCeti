/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal.Braided
public import TauCeti.Algebra.Category.HopfModuleCat.RMatrixEquiv

import TauCeti.CategoryTheory.Monoidal.Ext
import TauCeti.CategoryTheory.Monoidal.Subcategory.Braided

/-!
# Braidings on finite-dimensional modules over a finite-dimensional bialgebra

Let `H` be a finite-dimensional bialgebra over a field `k`. Then the regular module is an object of
the category of finite-dimensional `H`-modules, and evaluation of a braiding at `1 ⊗ 1` recovers an
R-matrix, as for the category of all modules. So the braidings on finite-dimensional `H`-modules are
exactly the maps `m ⊗ n ↦ Σ bᵢ • n ⊗ aᵢ • m` for the R-matrices `Σ aᵢ ⊗ bᵢ` of `H`.

This uses that `H` is finite-dimensional; over an infinite-dimensional bialgebra the regular module
is not an object of the category.

## Main definitions

* `TauCeti.FiniteHopfModuleCat.rMatrixEquivBraidedCategory`: R-matrices of `H` are equivalent to
  braidings on `FiniteHopfModuleCat k H`.

## Main statements

* `TauCeti.FiniteHopfModuleCat.rMatrixEquivBraidedCategory_symm_R`: the R-matrix of a braiding `β`
  is the flip of `β (1 ⊗ 1)`.
* `TauCeti.FiniteHopfModuleCat.tensorEquiv_braiding_eq_rMatrix`: every braiding is the flip after
  the action of its R-matrix.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995,
  Proposition XIII.1.4.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 8.3.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.FiniteHopfModuleCat

open BialgebraModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H] [Module.Finite k H]

variable (k H) in
/-- R-matrices of a finite-dimensional bialgebra `H` are equivalent to braidings on the category of
finite-dimensional `H`-modules. The R-matrix `r` corresponds to `braidedCategory r`, and a braiding
`β` to the flip of `β (1 ⊗ 1)`, computed on the regular module. -/
def rMatrixEquivBraidedCategory : RMatrix k H ≃ BraidedCategory (FiniteHopfModuleCat k H) :=
  HopfModuleCat.rMatrixEquivBraidedCategoryFullSubcategory (P := HopfModuleCat.isFinite k H)
    (A := ofShrink k H H) (ofShrinkEquiv k H H).symm

/-- The braiding of an R-matrix `r` under `rMatrixEquivBraidedCategory` is `braidedCategory r`. -/
@[simp]
theorem rMatrixEquivBraidedCategory_apply (r : RMatrix k H) :
    rMatrixEquivBraidedCategory k H r = braidedCategory r := by
  refine (HopfModuleCat.rMatrixEquivBraidedCategoryFullSubcategory_apply _ r).trans <|
    BraidedCategory.ext fun M N => ObjectProperty.hom_ext _ <| HopfModuleCat.hom_ext ?_
  rw [ObjectProperty.fullBraidedSubcategory_braiding_hom_hom, braidedCategory_braiding_hom_hom,
    HopfModuleCat.braidedCategory_braiding_hom_hom]

/-- The R-matrix of a braiding `β` on finite-dimensional modules is the flip of `β (1 ⊗ 1)`,
computed on any copy of the regular module. -/
theorem rMatrixEquivBraidedCategory_symm_R (B : BraidedCategory (FiniteHopfModuleCat k H))
    {A : FiniteHopfModuleCat k H} (e : H ≃ₗ[H] A) :
    (((rMatrixEquivBraidedCategory k H).symm B).R : H ⊗[k] H) =
      flipCoord k e ((B.braiding A A).hom.hom.hom (tmul k H (e 1) (e 1))) :=
  HopfModuleCat.rMatrixEquivBraidedCategoryFullSubcategory_symm_R _ B e

/-- Every braiding on the category of finite-dimensional modules is the flip after the action of its
R-matrix. -/
theorem tensorEquiv_braiding_eq_rMatrix (B : BraidedCategory (FiniteHopfModuleCat k H))
    (M N : FiniteHopfModuleCat k H) (x : Tensor k H M N) :
    tensorEquiv k H N M ((B.braiding M N).hom.hom.hom x) =
      TensorProduct.comm k M N (tensorPairAction k M N
        (((rMatrixEquivBraidedCategory k H).symm B).R : H ⊗[k] H) (tensorEquiv k H M N x)) :=
  HopfModuleCat.tensorEquiv_fullSubcategory_braiding_eq_rMatrix _ B M N x

end TauCeti.FiniteHopfModuleCat
