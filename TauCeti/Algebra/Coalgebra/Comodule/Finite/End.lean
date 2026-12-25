/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.EndMatrix

/-!
# The endomorphism algebra of an object of the category of finite comodules

For a finitely generated right comodule `M` over a coalgebra `C` over a commutative ring `R`, the
endomorphism algebra of `M` in the category `TauCeti.FGComoduleCat R C` is the algebra
`TauCeti.Comodule.Hom R C M M` of comodule endomorphisms (`TauCeti.FGComoduleCat.endAlgEquiv`). The
products agree: in both algebras `f * g` applies `g` first.

If `C` is an algebra and `M` has a finite basis, the matrices of the endomorphisms are those that
commute with the coefficient matrix (`Module.Basis.range_endToMatrix_comp_endAlgEquiv`).

## Main definitions

* `TauCeti.FGComoduleCat.endAlgEquiv`: the equivalence with the comodule endomorphisms.

## Main results

* `Module.Basis.range_endToMatrix_comp_endAlgEquiv`: the image in the matrices.
-/

public section

open CategoryTheory

universe u v w

variable {R : Type u} [CommRing R] {C : Type v}

namespace TauCeti.FGComoduleCat

variable [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The endomorphism algebra of an object of the category of finite comodules is the algebra of its
comodule endomorphisms. -/
def endAlgEquiv (M : FGComoduleCat.{u, v, w} R C) :
    CategoryTheory.End M ≃ₐ[R] Comodule.Hom R C M M where
  toFun f := f.asHom.hom
  invFun f := .of (ObjectProperty.homMk f)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The equivalence takes the underlying comodule morphism. -/
@[simp]
theorem endAlgEquiv_apply (M : FGComoduleCat.{u, v, w} R C) (f : CategoryTheory.End M) :
    endAlgEquiv M f = f.asHom.hom := (rfl)

/-- The inverse of the equivalence bundles a comodule morphism. -/
@[simp]
theorem endAlgEquiv_symm_apply (M : FGComoduleCat.{u, v, w} R C) (f : Comodule.Hom R C M M) :
    (endAlgEquiv M).symm f = .of (ObjectProperty.homMk f) := (rfl)

end TauCeti.FGComoduleCat

open TauCeti

/-- The matrices of the endomorphisms of an object of the category of finite comodules are the
matrices over `R` whose entrywise images under `algebraMap R C` commute with the coefficient
matrix. -/
theorem Module.Basis.range_endToMatrix_comp_endAlgEquiv [Semiring C] [Algebra R C] [Coalgebra R C]
    {M : FGComoduleCat.{u, v, w} R C} {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R M) :
    (b.endToMatrix.comp (FGComoduleCat.endAlgEquiv M).toAlgHom).range =
      (Subalgebra.centralizer R {Comodule.coefficientMatrix (C := C) b}).comap
        (Algebra.ofId R C).mapMatrix := by
  rw [← range_endToMatrix, AlgHom.range_comp, (AlgHom.range_eq_top _).2
    (FGComoduleCat.endAlgEquiv M).surjective, Algebra.map_top]
