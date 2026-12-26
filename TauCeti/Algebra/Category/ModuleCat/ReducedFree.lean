/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.CategoryTheory.Category.Pointed
public import TauCeti.LinearAlgebra.Finsupp.ReducedFree.Basic

/-!
# The reduced free module functor

For a ring `R`, the reduced free module on a pointed type `X` is the free `R`-module on `X` modulo
the generator of the basepoint. This file defines it as a functor from pointed types to `R`-modules,
the left adjoint of the functor sending a module to its underlying type pointed at `0`. It is the
analogue for pointed types of `ModuleCat.free`, with which it agrees on the types with a disjoint
basepoint.

Postcomposition with this functor turns pointed simplicial sets and cyclic pointed sets into
simplicial and cyclic modules of reduced chains. The functor `TauCeti.PointedSSet.reducedFree`
records the underlying pointed simplicial set of the former.

## Main definitions

* `ModuleCat.reducedFree R : Pointed ⥤ ModuleCat R`: the reduced free module functor.
* `ModuleCat.reducedFreeMk x`: the generator of a point `x`, and `ModuleCat.reducedFreeDesc f`: the
  linear map with given values on the generators.
* `ModuleCat.reducedFreeBasis`: the basis of generators of the points other than the basepoint.
* `ModuleCat.forgetToPointed R : ModuleCat R ⥤ Pointed`: the underlying type, pointed at `0`.
* `ModuleCat.reducedFreeAdj R : reducedFree R ⊣ forgetToPointed R`: the adjunction.
* `ModuleCat.typeToPointedCompReducedFreeIso R`: the reduced free module on a type with a disjoint
  basepoint is the free module on the type.
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti

namespace ModuleCat

section Ring
variable (R : Type u) [Ring R]

/-- The reduced free module functor, sending a pointed type `X` to the free `R`-module on `X` modulo
the generator of the basepoint. -/
def reducedFree : Pointed.{u} ⥤ ModuleCat.{u} R where
  obj X := .of R (ReducedFreeModule R X.point)
  map f := ofHom (ReducedFreeModule.map R f.toFun f.map_point)
  map_id X := by ext; simp
  map_comp f g := by ext; simp

variable {R} {X Y : Pointed.{u}} {M : ModuleCat.{u} R}

/-- The generator of a point of `X` in the reduced free module on `X`. -/
def reducedFreeMk (x : X) : (reducedFree R).obj X := ReducedFreeModule.mk R x

@[simp]
lemma reducedFreeMk_point : reducedFreeMk X.point = (0 : (reducedFree R).obj X) :=
  ReducedFreeModule.mk_self R

/-- Linear maps out of the reduced free module agree if they agree on the generators. -/
@[ext 1200]
lemma reducedFree_hom_ext {f g : (reducedFree R).obj X ⟶ M}
    (h : ∀ x : X, f.hom (reducedFreeMk x) = g.hom (reducedFreeMk x)) : f = g :=
  ModuleCat.hom_ext (ReducedFreeModule.linearMap_ext h)

@[simp]
lemma reducedFree_map_mk (f : X ⟶ Y) (x : X) :
    ((reducedFree R).map f).hom (reducedFreeMk x) = reducedFreeMk (f.toFun x) :=
  ReducedFreeModule.map_mk R _ f.map_point x

variable (R) in
/-- The functor sending a module to its underlying type, pointed at `0`. -/
@[expose, simps]
def forgetToPointed : ModuleCat.{u} R ⥤ Pointed.{u} where
  obj M := .of (0 : M)
  map f := ⟨f.hom, map_zero _⟩

/-- The generators of the points other than the basepoint form a basis. -/
def reducedFreeBasis : Module.Basis {x : X // x ≠ X.point} R ((reducedFree R).obj X) :=
  ReducedFreeModule.basis R X.point

@[simp]
lemma reducedFreeBasis_apply (x : {x : X // x ≠ X.point}) :
    reducedFreeBasis (R := R) x = reducedFreeMk (x : X) :=
  ReducedFreeModule.basis_apply R X.point x

/-- The linear map out of the reduced free module with given values on the generators. -/
def reducedFreeDesc (f : X ⟶ (forgetToPointed R).obj M) : (reducedFree R).obj X ⟶ M :=
  ofHom (ReducedFreeModule.lift R ⟨f.toFun, f.map_point⟩)

@[simp]
lemma reducedFreeDesc_mk (f : X ⟶ (forgetToPointed R).obj M) (x : X) :
    (reducedFreeDesc f).hom (reducedFreeMk x) = f.toFun x :=
  ReducedFreeModule.lift_mk R _ x

variable (R) in
/-- The reduced free module functor is left adjoint to the functor sending a module to its
underlying type, pointed at `0`. -/
def reducedFreeAdj : reducedFree R ⊣ forgetToPointed R :=
  Adjunction.mkOfHomEquiv
    { homEquiv X M :=
        { toFun f := ⟨fun x ↦ f.hom (reducedFreeMk x),
            (congrArg f.hom reducedFreeMk_point).trans (map_zero _)⟩
          invFun f := reducedFreeDesc f
          left_inv f := reducedFree_hom_ext fun x ↦ reducedFreeDesc_mk _ x
          right_inv f := Pointed.Hom.ext (funext fun x ↦ reducedFreeDesc_mk f x) }
      homEquiv_naturality_left_symm f g := reducedFree_hom_ext fun x ↦ by
        rw [ModuleCat.hom_comp, LinearMap.comp_apply, reducedFree_map_mk]
        exact (reducedFreeDesc_mk _ x).trans (reducedFreeDesc_mk g _).symm }

@[simp]
lemma reducedFreeAdj_homEquiv_apply_toFun (f : (reducedFree R).obj X ⟶ M) (x : X) :
    ((reducedFreeAdj R).homEquiv X M f).toFun x = f.hom (reducedFreeMk x) := by
  rw [reducedFreeAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

@[simp]
lemma reducedFreeAdj_homEquiv_symm_apply (f : X ⟶ (forgetToPointed R).obj M) :
    ((reducedFreeAdj R).homEquiv X M).symm f = reducedFreeDesc f := by
  simp [reducedFreeAdj]

instance : (reducedFree R).IsLeftAdjoint := (reducedFreeAdj R).isLeftAdjoint

/-! ### Disjoint basepoints -/

/-- The linear map from the reduced free module on `X` with a disjoint basepoint to the free module
on `X`. -/
private def fromReducedFree (X : Type u) :
    (reducedFree R).obj (typeToPointed.obj X) ⟶ (free R).obj X :=
  reducedFreeDesc ⟨fun x : Option X ↦ x.elim (0 : (free R).obj X) freeMk, rfl⟩

private lemma fromReducedFree_mk_some {X : Type u} (x : X) :
    (fromReducedFree (R := R) X).hom (reducedFreeMk (X := typeToPointed.obj X) (some x)) =
      freeMk x :=
  reducedFreeDesc_mk (X := typeToPointed.obj X) _ (some x)

/-- The linear map from the free module on `X` to the reduced free module on `X` with a disjoint
basepoint. -/
private def toReducedFree (X : Type u) :
    (free R).obj X ⟶ (reducedFree R).obj (typeToPointed.obj X) :=
  freeDesc (↾fun x ↦ reducedFreeMk (X := typeToPointed.obj X) (some x))

private lemma toReducedFree_freeMk {X : Type u} (x : X) :
    (toReducedFree (R := R) X).hom (freeMk x) =
      reducedFreeMk (X := typeToPointed.obj X) (some x) :=
  freeDesc_apply ..

/-- Linear maps out of the reduced free module on a type with a disjoint basepoint agree if they
agree on the generators of the elements of that type. -/
lemma reducedFree_typeToPointed_hom_ext {X : Type u}
    {f g : (reducedFree R).obj (typeToPointed.obj X) ⟶ M}
    (h : ∀ x : X, f.hom (reducedFreeMk (X := typeToPointed.obj X) (some x)) =
      g.hom (reducedFreeMk (X := typeToPointed.obj X) (some x))) : f = g := by
  refine reducedFree_hom_ext fun x ↦ ?_
  rcases x with _ | x
  · -- The basepoint of `typeToPointed.obj X` is `none` by definition.
    exact ((congrArg f.hom reducedFreeMk_point).trans (map_zero _)).trans
      ((congrArg g.hom reducedFreeMk_point).trans (map_zero _)).symm
  · exact h x

variable (R) in
/-- The reduced free module on a type with a disjoint basepoint is the free module on the type. -/
def typeToPointedCompReducedFreeIso : typeToPointed ⋙ reducedFree R ≅ free R :=
  NatIso.ofComponents
    (fun X ↦
      { hom := fromReducedFree X
        inv := toReducedFree X
        -- Composites and identities of `ModuleCat R` are evaluated by definition.
        hom_inv_id := reducedFree_typeToPointed_hom_ext fun x ↦
          (congrArg (toReducedFree X).hom (fromReducedFree_mk_some x)).trans
            (toReducedFree_freeMk x)
        inv_hom_id := free_hom_ext fun x ↦
          (congrArg (fromReducedFree X).hom (toReducedFree_freeMk x)).trans
            (fromReducedFree_mk_some x) })
    fun {_ Y} f ↦ reducedFree_typeToPointed_hom_ext fun x ↦
      -- `typeToPointed.map f` sends `some x` to `some (f x)` by definition.
      (congrArg (fromReducedFree Y).hom
        (reducedFree_map_mk (typeToPointed.map f) (some x))).trans <|
        (fromReducedFree_mk_some (f x)).trans <|
          (free_map_apply f x).symm.trans
            (congrArg ((free R).map f).hom (fromReducedFree_mk_some x).symm)

/-- The isomorphism sends generators to generators. -/
lemma typeToPointedCompReducedFreeIso_hom_app_mk_some {X : Type u} (x : X) :
    ((typeToPointedCompReducedFreeIso R).hom.app X).hom
      (reducedFreeMk (X := typeToPointed.obj X) (some x)) = freeMk x :=
  fromReducedFree_mk_some x

/-- The inverse isomorphism sends generators to generators. -/
lemma typeToPointedCompReducedFreeIso_inv_app_freeMk {X : Type u} (x : X) :
    ((typeToPointedCompReducedFreeIso R).inv.app X).hom (freeMk x) =
      reducedFreeMk (X := typeToPointed.obj X) (some x) :=
  toReducedFree_freeMk x

end Ring

end ModuleCat

