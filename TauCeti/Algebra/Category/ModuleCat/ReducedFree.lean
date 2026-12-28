/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.CategoryTheory.Category.Pointed
public import TauCeti.LinearAlgebra.Finsupp.ReducedFree.Basic
import Mathlib.CategoryTheory.Adjunction.Unique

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
* `ModuleCat.reducedFreeEquiv R X`: the identification of its values with
  `TauCeti.ReducedFreeModule`.
* `ModuleCat.reducedFreeMk x`: the generator of a point `x`, and `ModuleCat.reducedFreeDesc f`: the
  linear map with given values on the generators.
* `ModuleCat.reducedFreeBasis`: the basis of generators of the points other than the basepoint.
* `ModuleCat.forgetToPointed R : ModuleCat R ⥤ Pointed`: the underlying type, pointed at `0`.
* `ModuleCat.reducedFreeAdj R : reducedFree R ⊣ forgetToPointed R`: the adjunction.
* `ModuleCat.typeToPointedCompReducedFreeIso R`: the reduced free module on a type with a disjoint
  basepoint is the free module on the type.
* `ModuleCat.reducedFreeToFree R`: the natural map from the reduced free module on a pointed type to
  the free module on its underlying type, sending the generator of `x` to the difference of the
  generators of `x` and of the basepoint.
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

variable (R X) in
/-- The value of the functor `reducedFree R` at `X` is the reduced free module
`TauCeti.ReducedFreeModule` on `X`. -/
def reducedFreeEquiv : (reducedFree R).obj X ≃ₗ[R] ReducedFreeModule R X.point :=
  .refl R _

@[simp]
lemma reducedFreeEquiv_mk (x : X) :
    reducedFreeEquiv R X (reducedFreeMk x) = ReducedFreeModule.mk R x :=
  (rfl)

@[simp]
lemma reducedFreeEquiv_symm_mk (x : X) :
    (reducedFreeEquiv R X).symm (ReducedFreeModule.mk R x) = reducedFreeMk x :=
  (rfl)

/-- The identification with `TauCeti.ReducedFreeModule` is natural. -/
@[simp]
lemma reducedFreeEquiv_map (f : X ⟶ Y) (v : (reducedFree R).obj X) :
    reducedFreeEquiv R Y (((reducedFree R).map f).hom v) =
      ReducedFreeModule.map R f.toFun f.map_point (reducedFreeEquiv R X v) :=
  (rfl)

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

@[simp]
lemma reducedFreeBasis_repr_mk {x : X} (hx : x ≠ X.point) :
    (reducedFreeBasis (R := R)).repr (reducedFreeMk x) = Finsupp.single ⟨x, hx⟩ 1 :=
  ReducedFreeModule.basis_repr_mk R X.point hx

variable (R X) in
/-- The reduced free module on a pointed type with only one element is zero. -/
lemma isZero_reducedFree_obj [Subsingleton X] : Limits.IsZero ((reducedFree R).obj X) :=
  (Limits.IsZero.iff_id_eq_zero _).2 <| reducedFree_hom_ext fun x ↦ by
    rw [Subsingleton.elim x X.point, reducedFreeMk_point, map_zero, map_zero]

variable (R) in
/-- The image of an induced map is spanned by the generators of its set-theoretic image. -/
lemma range_reducedFree_map (f : X ⟶ Y) :
    LinearMap.range ((reducedFree R).map f).hom =
      Submodule.span R (reducedFreeMk '' Set.range f.toFun) :=
  ReducedFreeModule.range_map R f.toFun f.map_point

variable (R X) in
/-- The generators of all points span the reduced free module. -/
lemma span_range_reducedFreeMk :
    Submodule.span R (Set.range (reducedFreeMk : X → (reducedFree R).obj X)) = ⊤ :=
  ReducedFreeModule.span_range_mk R

variable (R) in
/-- If two sets of points have at most the basepoint in common, then the spans of their generators
are disjoint. -/
lemma disjoint_span_reducedFreeMk_image {s t : Set X} (h : s ∩ t ⊆ {X.point}) :
    Disjoint (Submodule.span R ((reducedFreeMk : X → (reducedFree R).obj X) '' s))
      (Submodule.span R (reducedFreeMk '' t)) :=
  ReducedFreeModule.disjoint_span_mk_image R h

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
        dsimp only [Equiv.coe_fn_symm_mk]
        rw [ModuleCat.hom_comp, LinearMap.comp_apply, reducedFree_map_mk, reducedFreeDesc_mk,
          reducedFreeDesc_mk, Pointed.Hom.comp_toFun', Function.comp_apply] }

@[simp]
lemma reducedFreeAdj_homEquiv_apply_toFun (f : (reducedFree R).obj X ⟶ M) (x : X) :
    ((reducedFreeAdj R).homEquiv X M f).toFun x = f.hom (reducedFreeMk x) := by
  rw [reducedFreeAdj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]

@[simp]
lemma reducedFreeAdj_homEquiv_symm_apply (f : X ⟶ (forgetToPointed R).obj M) :
    ((reducedFreeAdj R).homEquiv X M).symm f = reducedFreeDesc f := by
  simp [reducedFreeAdj]

instance : (reducedFree R).IsLeftAdjoint := (reducedFreeAdj R).isLeftAdjoint

/-! ### Disjoint basepoints -/

variable (R) in
/-- The reduced free module on a type with a disjoint basepoint is the free module on the type. -/
def typeToPointedCompReducedFreeIso : typeToPointed ⋙ reducedFree R ≅ free R :=
  -- Forgetting the zero of the underlying pointed type of a module gives its underlying type, by
  -- definition, so both functors are left adjoint to the forgetful functor.
  (typeToPointedForgetAdjunction.comp (reducedFreeAdj R)).leftAdjointUniq (adj R)

/-- The isomorphism sends generators to generators. -/
@[simp]
lemma typeToPointedCompReducedFreeIso_hom_app_mk_some {X : Type u} (x : X) :
    Hom.hom (A := (reducedFree R).obj (typeToPointed.obj X))
      ((typeToPointedCompReducedFreeIso R).hom.app X)
        (reducedFreeMk (X := typeToPointed.obj X) (some x)) = freeMk x := by
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (typeToPointedForgetAdjunction.comp (reducedFreeAdj R)) (adj R) X
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, ← Adjunction.homEquiv_id, adj_homEquiv] at h
  -- The adjunction with disjoint basepoints restricts a pointed map, by definition.
  have h' {Y : Pointed.{u}} (f : typeToPointed.obj X ⟶ Y) :
      typeToPointedForgetAdjunction.homEquiv X Y f x = f.toFun (some x) := rfl
  have h₁ := ConcreteCategory.congr_hom h x
  rw [h'] at h₁
  -- `freeHomEquiv` evaluates a morphism on generators by definition.
  exact (reducedFreeAdj_homEquiv_apply_toFun (X := typeToPointed.obj X) _ (some x)).symm.trans h₁

/-- The inverse isomorphism sends generators to generators. -/
@[simp]
lemma typeToPointedCompReducedFreeIso_inv_app_freeMk {X : Type u} (x : X) :
    Hom.hom (B := (reducedFree R).obj (typeToPointed.obj X))
      ((typeToPointedCompReducedFreeIso R).inv.app X) (freeMk x) =
        reducedFreeMk (X := typeToPointed.obj X) (some x) := by
  rw [← typeToPointedCompReducedFreeIso_hom_app_mk_some]
  exact (typeToPointedCompReducedFreeIso R).hom_inv_id_app_apply X _

/-! ### The map to the free module -/

variable (R) in
/-- The natural map from the reduced free module on a pointed type `X` to the free module on `X`
sending the generator of `x` to the difference of the generators of `x` and of the basepoint. -/
def reducedFreeToFree : reducedFree R ⟶ forget Pointed ⋙ free R where
  app X := reducedFreeDesc (M := (free R).obj X)
    ⟨fun x ↦ (freeMk x - freeMk X.point : (free R).obj X),
      sub_self (freeMk X.point : (free R).obj X)⟩
  naturality X Y f := reducedFree_hom_ext fun x ↦ by
    have h : ((free R).map ((forget Pointed).map f)).hom (freeMk X.point) = freeMk Y.point :=
      (free_map_apply _ _).trans (congrArg freeMk f.map_point)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, reducedFree_map_mk, reducedFreeDesc_mk]
    exact ((map_sub _ _ _).trans (congrArg₂ (· - ·) (free_map_apply _ x) h)).symm

@[simp]
lemma reducedFreeToFree_app_mk (x : X) :
    Hom.hom (B := (free R).obj X) ((reducedFreeToFree R).app X) (reducedFreeMk x) =
      freeMk x - freeMk X.point :=
  reducedFreeDesc_mk _ x

/-- The linear map out of the free module with given values `φ` on the generators, as a composite
with the counit of the free-forgetful adjunction. -/
lemma free_map_comp_adj_counit_app {X : Type u} (φ : X ⟶ (forget (ModuleCat R)).obj M) :
    (free R).map φ ≫ (adj R).counit.app M = freeDesc φ := by
  refine ((adj R).homEquiv_counit (g := φ)).symm.trans ?_
  simp

/-- The linear extension of a map `φ` of types to the free module sends the image of the generator
of `x` under `ModuleCat.reducedFreeToFree` to the difference of the values of `φ` at `x` and at the
basepoint. -/
lemma reducedFreeToFree_app_comp_freeDesc_mk
    (φ : (forget Pointed).obj X ⟶ (forget (ModuleCat R)).obj M) (x : X) :
    ((reducedFreeToFree R).app X ≫ freeDesc φ).hom (reducedFreeMk x) = (φ x - φ X.point : M) := by
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, reducedFreeToFree_app_mk]
  exact (map_sub _ _ _).trans (congrArg₂ _ (freeDesc_apply φ x) (freeDesc_apply φ X.point))

end Ring

end ModuleCat

