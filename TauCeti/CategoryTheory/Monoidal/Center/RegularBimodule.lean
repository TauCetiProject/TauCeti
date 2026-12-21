/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Center.Basic

/-!
# Bimodule endofunctors of the regular bimodule are the Drinfeld centre

A monoidal category `C` is a bimodule category over itself, acting on the left and on the right
by the tensor product (Mathlib's `MonoidalCategory.selfLeftAction` and
`MonoidalCategory.selfRightAction`). A bimodule endofunctor of this regular bimodule
(`TauCeti.RegularBimoduleFunctor C`) is a functor `F : C ⥤ C` with left lineators
`μₗ F c m : c ⊗ F m ≅ F (c ⊗ m)` and right lineators `μᵣ F m d : F m ⊗ d ≅ F (m ⊗ d)`, coherent
in the sense of Mathlib's `Functor.LeftLinear` and `Functor.RightLinear`, which commute with
each other through the associator. Its morphisms are the natural transformations commuting with
both families of lineators.

This file proves that these bimodule endofunctors are the objects of the Drinfeld centre
(`TauCeti.RegularBimoduleFunctor.centerEquivalence : Center C ≌ RegularBimoduleFunctor C`):

* an object `Z` of the centre gives the functor `tensorRight Z.1`, whose left lineators are
  associators and whose right lineators move `Z` past the new tensor factor with the
  half-braiding of `Z` (`TauCeti.RegularBimoduleFunctor.ofCenter`);
* a bimodule endofunctor `F` gives the object `F 𝟙` of the centre, with half-braiding
  `F 𝟙 ⊗ U ≅ F U ≅ U ⊗ F 𝟙` built from the right and left lineators at the unit
  (`TauCeti.RegularBimoduleFunctor.halfBraiding`, `TauCeti.RegularBimoduleFunctor.toCenter`);
* every bimodule endofunctor `F` is tensoring on the right with `F 𝟙`, through the natural
  isomorphism `U ⊗ F 𝟙 ≅ F U` given by the left lineators at the unit
  (`TauCeti.RegularBimoduleFunctor.leftUnitNatIso`), which is the counit of the equivalence.

No linearity, rigidity or finiteness is assumed. For tensor categories this is the description
of the centre as the dual category of `C` with respect to its regular bimodule structure. The
compatibility of the equivalence with composition of functors, which identifies the bimodule
autoequivalences of the regular bimodule with the invertible objects of the centre, is not treated
here.

The left lineators of `tensorRight Z.1` are those of `MonoidalCategory.tensorRightLeftLinear`;
its right lineators are `CategoryTheory.HalfBraiding.tensorRightRightLinear`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 7.1.7
  (bimodule categories) and §7.13 (the centre as a dual category).
-/

public section

namespace TauCeti

open CategoryTheory MonoidalCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section SelfAction

/-! The lineator laws of Mathlib's `Functor.LaxLeftLinear` and `Functor.LaxRightLinear`, for the
actions of `C` on itself, restated with `⊗`, `◁` and `▷`. The general statements use the action
notation `⊙ₗ`, `⊴ₗ`, …, which agrees with these definitionally but which `simp` and `rw` do not
match against the tensor notation. -/

variable {F : C ⥤ C}

@[reassoc]
private lemma μₗ_naturality_left' [F.LaxLeftLinear C] {c c' : C} (f : c ⟶ c') (d : C) :
    f ▷ F.obj d ≫ μₗ F c' d = μₗ F c d ≫ F.map (f ▷ d) :=
  μₗ_naturality_left F f d

@[reassoc]
private lemma μₗ_naturality_right' [F.LaxLeftLinear C] (c : C) {d d' : C} (f : d ⟶ d') :
    c ◁ F.map f ≫ μₗ F c d' = μₗ F c d ≫ F.map (c ◁ f) :=
  μₗ_naturality_right F c f

@[reassoc]
private lemma μₗ_associativity' [F.LaxLeftLinear C] (c c' d : C) :
    μₗ F (c ⊗ c') d ≫ F.map (α_ c c' d).hom =
      (α_ c c' (F.obj d)).hom ≫ c ◁ μₗ F c' d ≫ μₗ F c (c' ⊗ d) :=
  μₗ_associativity F c c' d

@[reassoc]
private lemma μᵣ_naturality_left' [F.LaxRightLinear C] {d d' : C} (f : d ⟶ d') (c : C) :
    F.map f ▷ c ≫ μᵣ F d' c = μᵣ F d c ≫ F.map (f ▷ c) :=
  μᵣ_naturality_left F f c

@[reassoc]
private lemma μᵣ_naturality_right' [F.LaxRightLinear C] (d : C) {c c' : C} (f : c ⟶ c') :
    F.obj d ◁ f ≫ μᵣ F d c' = μᵣ F d c ≫ F.map (d ◁ f) :=
  μᵣ_naturality_right F d f

@[reassoc]
private lemma μᵣ_associativity' [F.LaxRightLinear C] (d c c' : C) :
    μᵣ F d (c ⊗ c') ≫ F.map (α_ d c c').inv =
      (α_ (F.obj d) c c').inv ≫ μᵣ F d c ▷ c' ≫ μᵣ F (d ⊗ c) c' :=
  μᵣ_associativity F d c c'

end SelfAction

end TauCeti

namespace CategoryTheory.HalfBraiding

open MonoidalCategory Functor.LaxRightLinear

variable {C : Type*} [Category* C] [MonoidalCategory C] {X : C}

/-- The lax right-linear structure on `tensorRight X` induced by a half-braiding on `X`; its
lineators are invertible, see `CategoryTheory.HalfBraiding.tensorRightRightLinear`. -/
@[instance_reducible]
private def tensorRightLaxRightLinear (b : HalfBraiding X) :
    (tensorRight X).LaxRightLinear C where
  μᵣ m d := (α_ m X d).hom ≫ m ◁ (b.β d).hom ≫ (α_ m d X).inv
  μᵣ_naturality_right m c c' f := by
    dsimp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfRightAction_actionObj,
      selfRightAction_actionHomRight, Functor.flip_obj_map, curriedTensor_map_app]
    calc _ = (α_ m X c).hom ≫ m ◁ (X ◁ f ≫ (b.β c').hom) ≫ (α_ m c' X).inv := by monoidal
      _ = _ := by rw [b.naturality]; monoidal
  μᵣ_naturality_left f c := by
    dsimp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfRightAction_actionObj,
      Functor.flip_obj_map, curriedTensor_map_app, selfRightAction_actionHomLeft]
    simp only [Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left]
  μᵣ_associativity m c c' := by
    dsimp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfRightAction_actionObj,
      selfRightAction_actionAssocIso_hom, Functor.flip_obj_map, curriedTensor_map_app,
      selfRightAction_actionHomLeft]
    rw [b.monoidal]
    monoidal
  μᵣ_unitality m := by
    dsimp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfRightAction_actionObj,
      selfRightAction_actionUnitIso, Functor.flip_obj_map, curriedTensor_map_app]
    rw [b.β_tensorUnit_hom]
    monoidal

private theorem isIso_tensorRightLaxRightLinear_μᵣ (b : HalfBraiding X) (m d : C) :
    letI := b.tensorRightLaxRightLinear
    IsIso (μᵣ (tensorRight X) m d) :=
  inferInstanceAs (IsIso ((α_ m X d).hom ≫ m ◁ (b.β d).hom ≫ (α_ m d X).inv))

/-- Tensoring on the right with an object `X` carrying a half-braiding `b` is right-linear for the
right action of `C` on itself: the lineator `(m ⊗ X) ⊗ d ≅ (m ⊗ d) ⊗ X` moves `X` past `d` with
`b.β d`. -/
@[instance_reducible]
noncomputable def tensorRightRightLinear (b : HalfBraiding X) :
    (tensorRight X).RightLinear C :=
  letI := b.tensorRightLaxRightLinear
  haveI := b.isIso_tensorRightLaxRightLinear_μᵣ
  Functor.RightLinear.ofLaxRightLinear (tensorRight X)

/-- The lineators of `CategoryTheory.HalfBraiding.tensorRightRightLinear`. -/
theorem tensorRightRightLinear_μᵣ (b : HalfBraiding X) (m d : C) :
    letI := b.tensorRightRightLinear
    μᵣ (tensorRight X) m d = (α_ m X d).hom ≫ m ◁ (b.β d).hom ≫ (α_ m d X).inv := by
  let := b.tensorRightLaxRightLinear
  have := b.isIso_tensorRightLaxRightLinear_μᵣ
  exact Functor.RightLinear.ofLaxRightLinear_μᵣ (tensorRight X) m d

end CategoryTheory.HalfBraiding

namespace TauCeti

open CategoryTheory MonoidalCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable (C) in
/-- A bimodule endofunctor of the regular `C`-bimodule `C`: a functor with coherent left and right
lineators for the actions of `C` on itself by the tensor product, which commute with each other
through the associator. -/
structure RegularBimoduleFunctor where
  /-- The underlying functor. -/
  toFunctor : C ⥤ C
  /-- The left lineators `c ⊗ F m ≅ F (c ⊗ m)` and their coherence. -/
  [leftLinear : toFunctor.LeftLinear C]
  /-- The right lineators `F m ⊗ d ≅ F (m ⊗ d)` and their coherence. -/
  [rightLinear : toFunctor.RightLinear C]
  /-- The left and right lineators commute through the associators of `C`. -/
  μₗ_whiskerRight_μᵣ (c m d : C) :
    μₗ toFunctor c m ▷ d ≫ μᵣ toFunctor (c ⊗ m) d ≫ toFunctor.map (α_ c m d).hom =
      (α_ c (toFunctor.obj m) d).hom ≫ c ◁ μᵣ toFunctor m d ≫ μₗ toFunctor c (m ⊗ d)

attribute [instance] RegularBimoduleFunctor.leftLinear RegularBimoduleFunctor.rightLinear

namespace RegularBimoduleFunctor

attribute [reassoc] μₗ_whiskerRight_μᵣ

/-- A morphism of bimodule endofunctors of the regular bimodule: a natural transformation
commuting with the left and the right lineators. -/
@[ext]
structure Hom (F G : RegularBimoduleFunctor C) where
  /-- The underlying natural transformation. -/
  hom : F.toFunctor ⟶ G.toFunctor
  /-- The natural transformation commutes with the left lineators. -/
  [isLeftLinear : NatTrans.IsLeftLinear hom C]
  /-- The natural transformation commutes with the right lineators. -/
  μᵣ_comp_app (m d : C) :
    μᵣ F.toFunctor m d ≫ hom.app (m ⊗ d) = hom.app m ▷ d ≫ μᵣ G.toFunctor m d

attribute [instance] Hom.isLeftLinear
attribute [reassoc (attr := simp)] Hom.μᵣ_comp_app

/-- Bimodule endofunctors of the regular bimodule form a category, with the identity and the
composition of natural transformations. -/
instance category : Category (RegularBimoduleFunctor C) where
  Hom := Hom
  id F := { hom := 𝟙 F.toFunctor, μᵣ_comp_app := fun _ _ ↦ by simp }
  comp τ σ :=
    { hom := τ.hom ≫ σ.hom
      μᵣ_comp_app := fun m d ↦ by
        simp [τ.μᵣ_comp_app_assoc, σ.μᵣ_comp_app] }

@[ext]
theorem hom_ext {F G : RegularBimoduleFunctor C} {τ σ : F ⟶ G} (h : τ.hom = σ.hom) : τ = σ :=
  Hom.ext h

@[simp]
theorem id_hom (F : RegularBimoduleFunctor C) : Hom.hom (𝟙 F) = 𝟙 F.toFunctor := rfl

@[simp]
theorem comp_hom {F G H : RegularBimoduleFunctor C} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).hom = τ.hom ≫ σ.hom := rfl

/-- An isomorphism of bimodule endofunctors of the regular bimodule, from a natural isomorphism
whose forward map commutes with the left and the right lineators. -/
def isoMk {F G : RegularBimoduleFunctor C} (e : F.toFunctor ≅ G.toFunctor)
    [he : NatTrans.IsLeftLinear e.hom C]
    (h : ∀ m d : C,
      μᵣ F.toFunctor m d ≫ e.hom.app (m ⊗ d) = e.hom.app m ▷ d ≫ μᵣ G.toFunctor m d) :
    F ≅ G where
  hom := { hom := e.hom, μᵣ_comp_app := h }
  inv :=
    { hom := e.inv
      μᵣ_comp_app m d := by
        rw [← cancel_epi (e.hom.app m ▷ d), ← reassoc_of% (h m d), Iso.hom_inv_id_app]
        dsimp only [selfRightAction_actionObj]
        rw [Category.comp_id, ← comp_whiskerRight_assoc, Iso.hom_inv_id_app, id_whiskerRight,
          Category.id_comp] }
  hom_inv_id := by ext1; exact e.hom_inv_id
  inv_hom_id := by ext1; exact e.inv_hom_id

@[simp]
theorem isoMk_hom_hom {F G : RegularBimoduleFunctor C} (e : F.toFunctor ≅ G.toFunctor)
    [NatTrans.IsLeftLinear e.hom C]
    (h : ∀ m d : C,
      μᵣ F.toFunctor m d ≫ e.hom.app (m ⊗ d) = e.hom.app m ▷ d ≫ μᵣ G.toFunctor m d) :
    (isoMk e h).hom.hom = e.hom := (rfl)

@[simp]
theorem isoMk_inv_hom {F G : RegularBimoduleFunctor C} (e : F.toFunctor ≅ G.toFunctor)
    [NatTrans.IsLeftLinear e.hom C]
    (h : ∀ m d : C,
      μᵣ F.toFunctor m d ≫ e.hom.app (m ⊗ d) = e.hom.app m ▷ d ≫ μᵣ G.toFunctor m d) :
    (isoMk e h).inv.hom = e.inv := (rfl)

@[reassoc]
private lemma μₗ_comp_app' {F G : RegularBimoduleFunctor C} (τ : F ⟶ G) (c d : C) :
    μₗ F.toFunctor c d ≫ τ.hom.app (c ⊗ d) = c ◁ τ.hom.app d ≫ μₗ G.toFunctor c d :=
  NatTrans.IsLeftLinear.μₗ_comp_app τ.hom c d

section UnitIso

variable (F : RegularBimoduleFunctor C)

/-- The left lineator at the unit, `U ⊗ F 𝟙 ≅ F (U ⊗ 𝟙) ≅ F U`. Naturally in `U`, it identifies
`F` with tensoring on the right with `F 𝟙` (`TauCeti.RegularBimoduleFunctor.leftUnitNatIso`). -/
def leftUnitIso (U : C) : U ⊗ F.toFunctor.obj (𝟙_ C) ≅ F.toFunctor.obj U :=
  Functor.LeftLinear.μₗIso F.toFunctor U (𝟙_ C) ≪≫ F.toFunctor.mapIso (ρ_ U)

/-- The right lineator at the unit, `F 𝟙 ⊗ U ≅ F (𝟙 ⊗ U) ≅ F U`. -/
def rightUnitIso (U : C) : F.toFunctor.obj (𝟙_ C) ⊗ U ≅ F.toFunctor.obj U :=
  Functor.RightLinear.μᵣIso F.toFunctor (𝟙_ C) U ≪≫ F.toFunctor.mapIso (λ_ U)

theorem leftUnitIso_hom (U : C) :
    (F.leftUnitIso U).hom = μₗ F.toFunctor U (𝟙_ C) ≫ F.toFunctor.map (ρ_ U).hom := (rfl)

theorem leftUnitIso_inv (U : C) :
    (F.leftUnitIso U).inv = F.toFunctor.map (ρ_ U).inv ≫ δₗ F.toFunctor U (𝟙_ C) := (rfl)

theorem rightUnitIso_hom (U : C) :
    (F.rightUnitIso U).hom = μᵣ F.toFunctor (𝟙_ C) U ≫ F.toFunctor.map (λ_ U).hom := (rfl)

theorem rightUnitIso_inv (U : C) :
    (F.rightUnitIso U).inv = F.toFunctor.map (λ_ U).inv ≫ δᵣ F.toFunctor (𝟙_ C) U := (rfl)

@[reassoc (attr := simp)]
theorem leftUnitIso_hom_naturality {U U' : C} (f : U ⟶ U') :
    f ▷ F.toFunctor.obj (𝟙_ C) ≫ (F.leftUnitIso U').hom =
      (F.leftUnitIso U).hom ≫ F.toFunctor.map f := by
  simp only [leftUnitIso_hom, μₗ_naturality_left'_assoc, ← Functor.map_comp,
    rightUnitor_naturality, Category.assoc]

@[reassoc (attr := simp)]
theorem rightUnitIso_hom_naturality {U U' : C} (f : U ⟶ U') :
    F.toFunctor.obj (𝟙_ C) ◁ f ≫ (F.rightUnitIso U').hom =
      (F.rightUnitIso U).hom ≫ F.toFunctor.map f := by
  simp only [rightUnitIso_hom, μᵣ_naturality_right'_assoc, ← Functor.map_comp,
    leftUnitor_naturality, Category.assoc]

/-- `F.leftUnitIso` at a tensor product is computed by the left lineators. -/
@[reassoc]
theorem leftUnitIso_hom_tensor (U U' : C) :
    (F.leftUnitIso (U ⊗ U')).hom =
      (α_ U U' _).hom ≫ U ◁ (F.leftUnitIso U').hom ≫ μₗ F.toFunctor U U' := by
  rw [leftUnitIso_hom, leftUnitIso_hom]
  dsimp only [selfLeftAction_actionObj]
  rw [rightUnitor_tensor_hom, Functor.map_comp,
    μₗ_associativity'_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    μₗ_naturality_right']

/-- `F.rightUnitIso` at a tensor product is computed by the right lineators. -/
@[reassoc]
theorem rightUnitIso_hom_tensor (U U' : C) :
    (F.rightUnitIso (U ⊗ U')).hom =
      (α_ _ U U').inv ≫ (F.rightUnitIso U).hom ▷ U' ≫ μᵣ F.toFunctor U U' := by
  rw [rightUnitIso_hom, rightUnitIso_hom]
  dsimp only [selfRightAction_actionObj]
  rw [leftUnitor_tensor_hom, Functor.map_comp,
    μᵣ_associativity'_assoc, comp_whiskerRight, Category.assoc, μᵣ_naturality_left']

/-- The left and right lineators at the unit are related by the middle compatibility of `F`. -/
@[reassoc]
theorem leftUnitIso_hom_whiskerRight_μᵣ (U U' : C) :
    (F.leftUnitIso U).hom ▷ U' ≫ μᵣ F.toFunctor U U' =
      (α_ U _ U').hom ≫ U ◁ (F.rightUnitIso U').hom ≫ μₗ F.toFunctor U U' := by
  rw [leftUnitIso_hom, rightUnitIso_hom]
  dsimp only [selfLeftAction_actionObj, selfRightAction_actionObj]
  rw [comp_whiskerRight, Category.assoc,
    μᵣ_naturality_left', ← triangle, Functor.map_comp, F.μₗ_whiskerRight_μᵣ_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, μₗ_naturality_right']

variable {F} in
@[reassoc (attr := simp)]
theorem whiskerLeft_app_comp_leftUnitIso_hom {G : RegularBimoduleFunctor C} (τ : F ⟶ G)
    (U : C) :
    U ◁ τ.hom.app (𝟙_ C) ≫ (G.leftUnitIso U).hom = (F.leftUnitIso U).hom ≫ τ.hom.app U := by
  rw [leftUnitIso_hom, leftUnitIso_hom]
  dsimp only [selfLeftAction_actionObj]
  rw [← μₗ_comp_app'_assoc, Category.assoc, τ.hom.naturality]

variable {F} in
@[reassoc (attr := simp)]
theorem app_whiskerRight_comp_rightUnitIso_hom {G : RegularBimoduleFunctor C} (τ : F ⟶ G)
    (U : C) :
    τ.hom.app (𝟙_ C) ▷ U ≫ (G.rightUnitIso U).hom = (F.rightUnitIso U).hom ≫ τ.hom.app U := by
  rw [rightUnitIso_hom, rightUnitIso_hom]
  dsimp only [selfRightAction_actionObj]
  rw [← τ.μᵣ_comp_app_assoc, Category.assoc, τ.hom.naturality]

@[reassoc (attr := simp)]
theorem leftUnitIso_inv_naturality {U U' : C} (f : U ⟶ U') :
    F.toFunctor.map f ≫ (F.leftUnitIso U').inv =
      (F.leftUnitIso U).inv ≫ f ▷ F.toFunctor.obj (𝟙_ C) := by
  rw [Iso.comp_inv_eq, Category.assoc, leftUnitIso_hom_naturality, Iso.inv_hom_id_assoc]

variable {F} in
@[reassoc (attr := simp)]
theorem app_comp_leftUnitIso_inv {G : RegularBimoduleFunctor C} (τ : F ⟶ G) (U : C) :
    τ.hom.app U ≫ (G.leftUnitIso U).inv = (F.leftUnitIso U).inv ≫ U ◁ τ.hom.app (𝟙_ C) := by
  rw [Iso.comp_inv_eq, Category.assoc, whiskerLeft_app_comp_leftUnitIso_hom,
    Iso.inv_hom_id_assoc]

/-- The half-braiding `F 𝟙 ⊗ U ≅ F U ≅ U ⊗ F 𝟙` on the value of `F` at the unit, composed of
the right lineator and the inverse of the left lineator at the unit. -/
def halfBraiding : HalfBraiding (F.toFunctor.obj (𝟙_ C)) where
  β U := F.rightUnitIso U ≪≫ (F.leftUnitIso U).symm
  monoidal U U' := by
    rw [← cancel_mono (F.leftUnitIso (U ⊗ U')).hom]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [rightUnitIso_hom_tensor, leftUnitIso_hom_tensor,
      MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_inv_hom_assoc,
      ← leftUnitIso_hom_whiskerRight_μᵣ, comp_whiskerRight_assoc, inv_hom_whiskerRight_assoc,
      Iso.inv_hom_id_assoc]
  naturality {U U'} f := by
    simp only [Iso.trans_hom, Iso.symm_hom, rightUnitIso_hom_naturality_assoc,
      leftUnitIso_inv_naturality, Category.assoc]

@[simp]
theorem halfBraiding_β_hom (U : C) :
    (F.halfBraiding.β U).hom = (F.rightUnitIso U).hom ≫ (F.leftUnitIso U).inv := (rfl)

end UnitIso

variable (C) in
/-- The functor sending a bimodule endofunctor `F` of the regular bimodule to its value `F 𝟙` at
the unit, with the half-braiding `TauCeti.RegularBimoduleFunctor.halfBraiding`. -/
@[expose, simps]
def toCenter : RegularBimoduleFunctor C ⥤ Center C where
  obj F := ⟨F.toFunctor.obj (𝟙_ C), F.halfBraiding⟩
  map {F G} τ :=
    { f := τ.hom.app (𝟙_ C)
      comm U := by
        simp only [halfBraiding_β_hom, app_whiskerRight_comp_rightUnitIso_hom_assoc,
          app_comp_leftUnitIso_inv, Category.assoc] }

/-- The half-braiding of `(toCenter C).obj F`. -/
theorem toCenter_obj_β_hom (F : RegularBimoduleFunctor C) (U : C) :
    (((toCenter C).obj F).2.β U).hom = (F.rightUnitIso U).hom ≫ (F.leftUnitIso U).inv := (rfl)

variable (C) in
/-- The functor sending an object `Z` of the centre to tensoring on the right with `Z`, as a
bimodule endofunctor of the regular bimodule: the left lineators are associators and the right
lineators use the half-braiding of `Z`. -/
@[expose, simps! obj_toFunctor_obj obj_toFunctor_map map_hom_app]
noncomputable def ofCenter : Center C ⥤ RegularBimoduleFunctor C where
  obj Z :=
    { toFunctor := tensorRight Z.1
      rightLinear := Z.2.tensorRightRightLinear
      μₗ_whiskerRight_μᵣ c m d := by
        rw [tensorRight_μₗ, tensorRight_μₗ, Z.2.tensorRightRightLinear_μᵣ,
          Z.2.tensorRightRightLinear_μᵣ]
        dsimp only [Functor.flip_obj_map, curriedTensor_map_app]
        monoidal }
  map {Z Z'} f :=
    { hom := (tensoringRight C).map f.f
      isLeftLinear := ⟨fun c m ↦ by
        dsimp only [Functor.flip_map_app, curriedTensor_obj_map, selfLeftAction_actionObj,
          selfLeftAction_actionHomRight]
        rw [tensorRight_μₗ, tensorRight_μₗ, associator_inv_naturality_right]⟩
      μᵣ_comp_app m d := by
        rw [Z.2.tensorRightRightLinear_μᵣ, Z'.2.tensorRightRightLinear_μᵣ]
        dsimp only [Functor.flip_map_app, curriedTensor_obj_map]
        calc _ = (α_ m Z.1 d).hom ≫ m ◁ ((Z.2.β d).hom ≫ d ◁ f.f) ≫ (α_ m d Z'.1).inv := by
              monoidal
          _ = _ := by rw [← f.comm]; monoidal }

@[simp]
theorem ofCenter_obj_μₗ (Z : Center C) (c m : C) :
    μₗ ((ofCenter C).obj Z).toFunctor c m = (α_ c m Z.1).inv := (rfl)

@[simp]
theorem ofCenter_obj_δₗ (Z : Center C) (c m : C) :
    δₗ ((ofCenter C).obj Z).toFunctor c m = (α_ c m Z.1).hom := (rfl)

@[simp]
theorem ofCenter_obj_μᵣ (Z : Center C) (m d : C) :
    μᵣ ((ofCenter C).obj Z).toFunctor m d =
      (α_ m Z.1 d).hom ≫ m ◁ (Z.2.β d).hom ≫ (α_ m d Z.1).inv :=
  Z.2.tensorRightRightLinear_μᵣ m d

variable (C) in
/-- The unit of `TauCeti.RegularBimoduleFunctor.centerEquivalence`: an object `Z` of the centre
is isomorphic to `𝟙 ⊗ Z` with the half-braiding recovered from `tensorRight Z`, by the inverse of
the left unitor. -/
noncomputable def centerUnitIso : 𝟭 (Center C) ≅ ofCenter C ⋙ toCenter C :=
  NatIso.ofComponents
    (fun Z ↦
      letI f : Z ⟶ (toCenter C).obj ((ofCenter C).obj Z) :=
        { f := (λ_ Z.1).inv
          comm U := by
            rw [toCenter_obj_β_hom, rightUnitIso_hom, leftUnitIso_inv,
              ofCenter_obj_μᵣ, ofCenter_obj_δₗ, ofCenter_obj_toFunctor_map,
              ofCenter_obj_toFunctor_map]
            monoidal }
      haveI : IsIso f.f := inferInstanceAs (IsIso (λ_ Z.1).inv)
      Center.isoMk f)
    (fun f ↦ by
      ext
      dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map]
      simp only [Center.comp_f, Center.isoMk_hom, toCenter_map_f, ofCenter_map_hom_app,
        id_whiskerLeft]
      exact (Iso.inv_hom_id_assoc _ _).symm)

/-- Every bimodule endofunctor `F` of the regular bimodule is tensoring on the right with `F 𝟙`,
through the left lineators at the unit (`TauCeti.RegularBimoduleFunctor.leftUnitIso`). -/
noncomputable def leftUnitNatIso (F : RegularBimoduleFunctor C) :
    tensorRight (F.toFunctor.obj (𝟙_ C)) ≅ F.toFunctor :=
  NatIso.ofComponents F.leftUnitIso fun f ↦ F.leftUnitIso_hom_naturality f

@[simp]
theorem leftUnitNatIso_hom_app (F : RegularBimoduleFunctor C) (U : C) :
    F.leftUnitNatIso.hom.app U = (F.leftUnitIso U).hom := (rfl)

/-- The identification of `F` with tensoring on the right with `F 𝟙` is left-linear. -/
instance (F : RegularBimoduleFunctor C) : NatTrans.IsLeftLinear F.leftUnitNatIso.hom C where
  μₗ_comp_app c m := by
    dsimp only [selfLeftAction_actionObj, selfLeftAction_actionHomRight]
    rw [tensorRight_μₗ, leftUnitNatIso_hom_app, leftUnitNatIso_hom_app, leftUnitIso_hom_tensor,
      Iso.inv_hom_id_assoc]

/-- The right lineators of `F` are those induced by the half-braiding of `F(𝟙)`, transported
along `leftUnitIso`. -/
private lemma halfBraiding_μᵣ_comp_leftUnitIso_hom (F : RegularBimoduleFunctor C) (m d : C) :
    ((α_ m (F.toFunctor.obj (𝟙_ C)) d).hom ≫ m ◁ (F.halfBraiding.β d).hom ≫
        (α_ m d (F.toFunctor.obj (𝟙_ C))).inv) ≫ (F.leftUnitIso (m ⊗ d)).hom =
      (F.leftUnitIso m).hom ▷ d ≫ μᵣ F.toFunctor m d := by
  rw [halfBraiding_β_hom, leftUnitIso_hom_tensor, leftUnitIso_hom_whiskerRight_μᵣ]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc]

variable (C) in
/-- The counit of `TauCeti.RegularBimoduleFunctor.centerEquivalence`: a bimodule endofunctor `F`
is isomorphic, as a bimodule endofunctor, to tensoring on the right with the object `F 𝟙` of the
centre, by `TauCeti.RegularBimoduleFunctor.leftUnitNatIso`. -/
noncomputable def centerCounitIso : toCenter C ⋙ ofCenter C ≅ 𝟭 (RegularBimoduleFunctor C) :=
  NatIso.ofComponents
    (fun F ↦ isoMk (F := (ofCenter C).obj ((toCenter C).obj F)) (G := F) F.leftUnitNatIso
      (he := inferInstanceAs (NatTrans.IsLeftLinear F.leftUnitNatIso.hom C))
      fun m d ↦ by
        -- The lineator of `ofCenter (toCenter F)` is computed from the half-braiding of `F(𝟙)`.
        have h : μᵣ ((ofCenter C).obj ((toCenter C).obj F)).toFunctor m d =
            (α_ m (F.toFunctor.obj (𝟙_ C)) d).hom ≫ m ◁ (F.halfBraiding.β d).hom ≫
              (α_ m d (F.toFunctor.obj (𝟙_ C))).inv :=
          ofCenter_obj_μᵣ ((toCenter C).obj F) m d
        rw [h]
        exact F.halfBraiding_μᵣ_comp_leftUnitIso_hom m d)
    fun {F G} τ ↦ by
      ext m
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map]
      rw [comp_hom, comp_hom, NatTrans.comp_app, NatTrans.comp_app, ofCenter_map_hom_app,
        toCenter_map_f]
      -- The components of the counit are the `leftUnitIso`s, up to the `Center` projections.
      exact whiskerLeft_app_comp_leftUnitIso_hom τ m

@[simp]
theorem centerUnitIso_hom_app_f (Z : Center C) :
    ((centerUnitIso C).hom.app Z).f = (λ_ Z.1).inv := (rfl)

@[simp]
theorem centerCounitIso_hom_app_hom_app (F : RegularBimoduleFunctor C) (U : C) :
    ((centerCounitIso C).hom.app F).hom.app U = (F.leftUnitIso U).hom := (rfl)

variable (C) in
/-- The Drinfeld centre of `C` is equivalent to the category of bimodule endofunctors of the
regular `C`-bimodule: an object `Z` of the centre corresponds to tensoring on the right with `Z`,
and a bimodule endofunctor `F` to its value `F 𝟙` at the unit. -/
@[expose, simps! functor inverse counitIso]
noncomputable def centerEquivalence : Center C ≌ RegularBimoduleFunctor C :=
  .mk (ofCenter C) (toCenter C) (centerUnitIso C) (centerCounitIso C)

instance : (ofCenter C).IsEquivalence := (centerEquivalence C).isEquivalence_functor

instance : (toCenter C).IsEquivalence := (centerEquivalence C).isEquivalence_inverse

end RegularBimoduleFunctor

end TauCeti
