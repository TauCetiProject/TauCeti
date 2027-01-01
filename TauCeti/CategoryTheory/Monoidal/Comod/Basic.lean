/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Comon_

/-!
# Comodules over a comonoid object

Let a monoidal category `C` act on the left on a category `D`, and let `H` be a comonoid object of
`C`. A comodule over `H` in `D` is an object `X` of `D` with a coaction `X ⟶ H ⊙ₗ X` which is
counital and coassociative. This is the dual of Mathlib's category `CategoryTheory.Mod D A` of
modules over a monoid object. As there, comodules on the other side are the comodules for the
action of the monoidal opposite: a right comodule `X ⟶ X ⊗ H` in `C` is an object of
`TauCeti.Comod Cᴹᵒᵖ (mop H)`.

A morphism of comonoids `f : H ⟶ K` turns `H`-comodules into `K`-comodules by composing the
coaction with `f`. This is the functor `TauCeti.Comod.corestrict f`, and it is compatible with
identities and composition.

## Main definitions

* `TauCeti.Comod`: comodules over a comonoid object, with their category structure.
* `TauCeti.Comod.forget`: the forgetful functor. It is faithful and reflects isomorphisms.
* `TauCeti.Comod.isoMk`: an isomorphism of comodules from one of the underlying objects.
* `TauCeti.Comod.transport`: transport of a comodule structure along an isomorphism.
* `TauCeti.Comod.regular`: a comonoid as a comodule over itself.
* `CategoryTheory.IsComonHom.hom_comul_actionHomLeft`: the iterated action of a comultiplication is
  natural in the comonoid.
* `TauCeti.Comod.corestrict`, `TauCeti.Comod.corestrictId`, `TauCeti.Comod.corestrictComp`:
  corestriction along morphisms of comonoids.

## References

* The definitions dualize `Mathlib/CategoryTheory/Monoidal/Mod.lean`.
-/

public section

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory ComonObj
open scoped MonoidalLeftAction

/-- For a comonoid object `H`, the morphism `H ⊙ₗ X ⟶ H ⊙ₗ H ⊙ₗ X` defined by the comultiplication
is natural in `H`, for morphisms of comonoids. -/
@[reassoc]
theorem CategoryTheory.IsComonHom.hom_comul_actionHomLeft {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D] {H K : C}
    [ComonObj H] [ComonObj K] (f : H ⟶ K) [IsComonHom f] (X : D) :
    f ⊵ₗ X ≫ Δ[K] ⊵ₗ X ≫ (αₗ K K X).hom =
      Δ[H] ⊵ₗ X ≫ (αₗ H H X).hom ≫ f ⊵ₗ (H ⊙ₗ X) ≫ K ⊴ₗ f ⊵ₗ X := by
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, IsComonHom.hom_comul, tensorHom_def]
  simp

namespace TauCeti

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A comodule over a comonoid object `H` of `C`, in a category `D` on which `C` acts. -/
structure Comod (D : Type u₂) [Category.{v₂} D] [MonoidalLeftAction C D] (H : C) [ComonObj H] where
  /-- The underlying object. -/
  X : D
  /-- The coaction. -/
  coact : X ⟶ H ⊙ₗ X
  coact_counit : coact ≫ ε[H] ⊵ₗ X = (λₗ X).inv := by cat_disch
  coact_comul : coact ≫ Δ[H] ⊵ₗ X = coact ≫ H ⊴ₗ coact ≫ (αₗ H H X).inv := by cat_disch

namespace Comod

attribute [reassoc (attr := simp)] coact_counit coact_comul

variable {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D] {H K L : C} [ComonObj H]
  [ComonObj K] [ComonObj L]

/-- A morphism of comodules is a morphism of the underlying objects which commutes with the
coactions. -/
@[ext]
structure Hom (M N : Comod D H) where
  /-- The underlying morphism. -/
  hom : M.X ⟶ N.X
  hom_coact : hom ≫ N.coact = M.coact ≫ H ⊴ₗ hom := by cat_disch

attribute [reassoc (attr := simp)] Hom.hom_coact

section Self

/-! The axioms for comodules in `C` itself, on which `C` acts by the tensor product. -/

/-- The counit axiom for a comodule in `C` itself, in terms of the tensor product. -/
@[reassoc (attr := simp)]
theorem coact_counit_self (M : Comod C H) : M.coact ≫ ε[H] ▷ M.X = (λ_ M.X).inv := by
  simpa only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] using M.coact_counit

/-- Coassociativity of a comodule in `C` itself, in terms of the tensor product. -/
@[reassoc (attr := simp)]
theorem coact_comul_self (M : Comod C H) :
    M.coact ≫ Δ[H] ▷ M.X = M.coact ≫ H ◁ M.coact ≫ (α_ H H M.X).inv := by
  simpa only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
    selfLeftAction_actionAssocIso] using M.coact_comul

/-- A morphism of comodules in `C` itself commutes with the coactions, in terms of the tensor
product. -/
@[reassoc]
theorem Hom.hom_coact_self {M N : Comod C H} (f : Hom M N) :
    f.hom ≫ N.coact = M.coact ≫ H ◁ f.hom := by
  simpa only [selfLeftAction_actionHomRight] using f.hom_coact

end Self

@[simps id_hom comp_hom]
instance : Category (Comod D H) where
  Hom := Hom
  id M := { hom := 𝟙 M.X }
  comp f g := { hom := f.hom ≫ g.hom }

@[ext]
lemma hom_ext {M N : Comod D H} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

variable (D H) in
/-- The functor from comodules to the underlying objects. -/
@[expose, simps]
def forget : Comod D H ⥤ D where
  obj M := M.X
  map f := f.hom

instance : (forget D H).Faithful where
  map_injective h := hom_ext h

/-- An isomorphism between the underlying objects of two comodules which commutes with the
coactions is an isomorphism of comodules. -/
@[expose, simps]
def isoMk {M N : Comod D H} (e : M.X ≅ N.X)
    (h : e.hom ≫ N.coact = M.coact ≫ H ⊴ₗ e.hom := by cat_disch) : M ≅ N where
  hom := { hom := e.hom }
  inv :=
    { hom := e.inv
      hom_coact := by
        rw [Iso.inv_comp_eq, reassoc_of% h, ← MonoidalLeftAction.actionHomRight_comp,
          e.hom_inv_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id] }

/-- Transport of the structure of a comodule `M` along an isomorphism with its underlying object. -/
@[expose, simps]
def transport (M : Comod D H) {X : D} (e : X ≅ M.X) : Comod D H where
  X := X
  coact := e.hom ≫ M.coact ≫ H ⊴ₗ e.inv
  coact_counit := by
    simp [MonoidalLeftAction.action_exchange]
  coact_comul := by
    simp only [Category.assoc, MonoidalLeftAction.action_exchange, coact_comul_assoc,
      MonoidalLeftAction.tensor_actionHomRight, Iso.inv_hom_id_assoc,
      MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_inv_hom_assoc]

/-- A comodule is isomorphic to its transport along an isomorphism of underlying objects. -/
def transportIso (M : Comod D H) {X : D} (e : X ≅ M.X) : M.transport e ≅ M :=
  isoMk (M := M.transport e) (N := M) e <| by
    -- Write out the transported coaction, whose source is `X` and not `(M.transport e).X`, so that
    -- the terms can be reassociated.
    change e.hom ≫ M.coact = (e.hom ≫ M.coact ≫ H ⊴ₗ e.inv) ≫ H ⊴ₗ e.hom
    simp

@[simp]
lemma transportIso_hom_hom (M : Comod D H) {X : D} (e : X ≅ M.X) :
    (M.transportIso e).hom.hom = e.hom :=
  (rfl)

@[simp]
lemma transportIso_inv_hom (M : Comod D H) {X : D} (e : X ≅ M.X) :
    (M.transportIso e).inv.hom = e.inv :=
  (rfl)

instance : (forget D H).ReflectsIsomorphisms where
  reflects {M N} f hf :=
    have : IsIso f.hom := by rwa [forget_map] at hf
    (isoMk (M := M) (N := N) (asIso f.hom) f.hom_coact).isIso_hom

variable (H) in
/-- A comonoid object is a comodule over itself. -/
@[expose, simps]
def regular : Comod C H where
  X := H
  coact := Δ[H]
  coact_counit := counit_comul H
  coact_comul := by simp

/-- Corestriction of comodules along a morphism of comonoids `f : H ⟶ K`: the coaction is
composed with `f`. -/
@[expose, simps]
def corestrict (f : H ⟶ K) [IsComonHom f] : Comod D H ⥤ Comod D K where
  obj M :=
    { X := M.X
      coact := M.coact ≫ f ⊵ₗ M.X
      coact_counit := by
        rw [Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft, IsComonHom.hom_counit,
          coact_counit]
      coact_comul := by
        rw [← cancel_mono (αₗ K K M.X).hom]
        simp [IsComonHom.hom_comul_actionHomLeft, MonoidalLeftAction.action_exchange_assoc,
          -MonoidalLeftAction.actionHomLeft_action] }
  map g :=
    { hom := g.hom
      hom_coact := by
        rw [Category.assoc, Hom.hom_coact_assoc, MonoidalLeftAction.action_exchange] }

instance (f : H ⟶ K) [IsComonHom f] : (corestrict (D := D) f).Faithful where
  map_injective h := hom_ext (congrArg (forget D K).map h)

variable (D H) in
/-- Corestriction along the identity is the identity functor. -/
def corestrictId : corestrict (D := D) (𝟙 H) ≅ 𝟭 (Comod D H) :=
  NatIso.ofComponents
    (fun M => isoMk (M := (corestrict (𝟙 H)).obj M) (N := M) (Iso.refl M.X) <| by
      -- Write out the coaction corestricted along the identity.
      change 𝟙 M.X ≫ M.coact = (M.coact ≫ 𝟙 H ⊵ₗ M.X) ≫ H ⊴ₗ 𝟙 M.X
      simp)
    fun _ => by ext; simp [corestrict, isoMk]

@[simp]
lemma corestrictId_hom_app_hom (M : Comod D H) : ((corestrictId D H).hom.app M).hom = 𝟙 M.X :=
  (rfl)

@[simp]
lemma corestrictId_inv_app_hom (M : Comod D H) : ((corestrictId D H).inv.app M).hom = 𝟙 M.X :=
  (rfl)

variable (D) in
/-- Corestriction along a composite is the composite of the corestrictions. -/
def corestrictComp (f : H ⟶ K) (g : K ⟶ L) [IsComonHom f] [IsComonHom g] :
    corestrict (D := D) (f ≫ g) ≅ corestrict f ⋙ corestrict g :=
  NatIso.ofComponents
    (fun M => isoMk (M := (corestrict (f ≫ g)).obj M)
      (N := (corestrict g).obj ((corestrict f).obj M)) (Iso.refl M.X) <| by
        -- Write out the two corestricted coactions.
        change 𝟙 M.X ≫ (M.coact ≫ f ⊵ₗ M.X) ≫ g ⊵ₗ M.X =
          (M.coact ≫ (f ≫ g) ⊵ₗ M.X) ≫ L ⊴ₗ 𝟙 M.X
        simp)
    fun _ => by ext; simp [corestrict, isoMk]

@[simp]
lemma corestrictComp_hom_app_hom (f : H ⟶ K) (g : K ⟶ L) [IsComonHom f] [IsComonHom g]
    (M : Comod D H) : ((corestrictComp D f g).hom.app M).hom = 𝟙 M.X :=
  (rfl)

@[simp]
lemma corestrictComp_inv_app_hom (f : H ⟶ K) (g : K ⟶ L) [IsComonHom f] [IsComonHom g]
    (M : Comod D H) : ((corestrictComp D f g).inv.app M).hom = 𝟙 M.X :=
  (rfl)

end Comod

end TauCeti
