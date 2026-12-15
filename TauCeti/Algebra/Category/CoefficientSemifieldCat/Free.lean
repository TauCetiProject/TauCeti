/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import TauCeti.Algebra.Category.CoefficientSemifieldCat.Basic
public import TauCeti.Algebra.Cluster.CoefficientSemifield.Universal

/-!
# The free coefficient semifield

The universal coefficient semifield `TauCeti.Qsf K` of subtraction-free rational functions is the
free coefficient semifield on `K`: renaming the variables makes it a functor from types to
`TauCeti.CoefficientSemifieldCat`, left adjoint to the forgetful functor. The hom-set bijection
of the adjunction restricts a homomorphism to the variables, and its inverse is evaluation
`TauCeti.Qsf.eval`. Its naturality in the two variables is the compatibility of evaluation with
renaming and with maps of the target.

## Main definitions and results

* `TauCeti.CoefficientSemifieldCat.free`: the functor `K ↦ Qsf K` on types, acting on maps by
  `TauCeti.Qsf.rename`.
* `TauCeti.CoefficientSemifieldCat.adj`: `free` is left adjoint to the forgetful functor.
* `TauCeti.CoefficientSemifieldCat.adj_homEquiv_apply`,
  `TauCeti.CoefficientSemifieldCat.adj_homEquiv_symm_apply_hom`: the hom-set bijection is
  restriction to the variables, with inverse evaluation.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §2, Definition 2.2.
* Mathlib's `ModuleCat.adj` and `CommRingCat.adj`, for the naming.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.CoefficientSemifieldCat

open Qsf

/-- The free coefficient semifield functor: `K ↦ Qsf K`, acting on maps by renaming the
variables. -/
-- `@[expose]`: the statements below need `free.obj K` to unfold to `of (Qsf K)`. Without it,
-- `free_map_hom` fails with `Type mismatch: rename ⇑(ConcreteCategory.hom r) has type
-- CoefficientSemifieldHom (Qsf K) (Qsf L) but is expected to have type
-- CoefficientSemifieldHom ↑(free.obj K) ↑(free.obj L)`, and `adj_homEquiv_apply` with
-- `Application type mismatch: The argument X i has type Qsf K but is expected to have type
-- ↑(free.obj K)`.
@[expose, simps obj]
noncomputable def free : Type u ⥤ CoefficientSemifieldCat.{u} where
  obj K := of (Qsf K)
  map r := ofHom (rename r)
  map_id _ := hom_ext rename_id
  map_comp _ _ := hom_ext (Qsf.hom_ext fun _ ↦ by simp)

/-- The free functor acts on maps by renaming the variables. -/
@[simp]
theorem free_map_hom {K L : Type u} (r : K ⟶ L) : (free.map r).hom = rename r :=
  hom_ofHom _

/-- **`Qsf K` is the free coefficient semifield on `K`.** Evaluation identifies homomorphisms
`Qsf K → P` with maps `K → P`, naturally in `K` and `P`. -/
noncomputable def adj : free.{u} ⊣ forget CoefficientSemifieldCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv K P :=
        { toFun f := TypeCat.ofHom fun i ↦ f.hom (X i)
          invFun y := ConcreteCategory.ofHom (C := CoefficientSemifieldCat) (X := free.obj K)
            (Y := P) (eval y)
          left_inv f := hom_ext <| Qsf.hom_ext fun i ↦ eval_X _ i
          right_inv y := by
            ext i
            exact eval_X _ i }
      homEquiv_naturality_left_symm r y := hom_ext <| Qsf.hom_ext fun i ↦
        (eval_X (r ≫ y) i).trans <| ((CoefficientSemifieldHom.comp_apply _ _ _).trans <|
          (congrArg (eval y) (rename_X r i)).trans (eval_X y (r i))).symm
      homEquiv_naturality_right f g := by
        ext i
        exact CoefficientSemifieldHom.comp_apply _ _ _ }

/-- The hom-set bijection of `adj` restricts a homomorphism to the variables. -/
@[simp]
theorem adj_homEquiv_apply {K : Type u} {P : CoefficientSemifieldCat.{u}} (f : free.obj K ⟶ P)
    (i : K) : adj.homEquiv K P f i = f.hom (X i) := by
  simp only [adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
  -- `TypeCat.ofHom g i` is `g i` by definition.
  rfl

/-- The inverse of the hom-set bijection of `adj` is evaluation. -/
@[simp]
theorem adj_homEquiv_symm_apply_hom {K : Type u} {P : CoefficientSemifieldCat.{u}}
    (y : K ⟶ (forget CoefficientSemifieldCat).obj P) :
    ((adj.homEquiv K P).symm y).hom = eval (P := P) y := by
  simp only [adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_symm_mk]
  -- `Hom.hom (ConcreteCategory.ofHom g)` is `g` by definition.
  rfl

end TauCeti.CoefficientSemifieldCat
