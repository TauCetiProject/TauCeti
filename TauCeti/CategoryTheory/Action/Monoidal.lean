/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Monoidal
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Action.Restriction

/-!
# Restricting an action along a monoid homomorphism is a monoidal functor

For a monoidal category `V` and a monoid homomorphism `f : G →* H`, Mathlib's
`Action.res V f : Action V H ⥤ Action V G` reindexes an action of `H` along `f`,
keeping the underlying object of `V` and precomposing the action homomorphism with `f`. It is
already known to be additive (`Action.res_additive`). This file records that it is
also **monoidal**, and monoidal in the strictest possible way: restricting a tensor product is
*the same object* as the tensor product of the restrictions, because `(X ⊗ Y).ρ g` is
`X.ρ g ⊗ₘ Y.ρ g` on the nose, so precomposing with `f` distributes over the tensor product without
any comparison map. The unit and the tensorator of `Action.res V f` are therefore identities.

Consequently the natural isomorphisms `Action.resId`, `Action.resComp` and `Action.resCongr` of
Mathlib are monoidal natural isomorphisms, and so is the square of `Action.res` with
`Functor.mapAction` for a lax monoidal functor. These express that restriction is compatible with
identities, composition, equal homomorphisms and change of the monoidal category.

This is the structure a Grothendieck-ring construction needs of a functor before it induces a ring
homomorphism, and it is what makes restriction of representations a homomorphism of representation
rings in `TauCeti/RepresentationTheory/RepresentationRing/Restriction.lean`.

## Main definitions

* `Action.resMonoidal : (Action.res V f).Monoidal`: the monoidal structure, whose unit and
  tensorator are isomorphisms with identity components, exactly as for Mathlib's
  `Action.forget`.

## Main statements

* `Action.res_ε_hom`, `Action.res_μ_hom`, `Action.res_η_hom`, `Action.res_δ_hom`: all four
  structure maps of the monoidal functor are identities on the underlying objects of `V`. These
  mirror Mathlib's `Action.forget_ε`, `Action.forget_μ`, `Action.forget_η`, `Action.forget_δ`.
* `Action.resId_isMonoidal`, `Action.resComp_isMonoidal`, `Action.resCongr_isMonoidal`: the
  natural isomorphisms `Action.resId`, `Action.resComp` and `Action.resCongr` are monoidal.
* `CategoryTheory.Functor.mapActionResIso_isMonoidal`: the natural isomorphism
  `Functor.mapActionResIso` of `F.mapAction` with `Action.res` is monoidal when `F` is
  lax monoidal.
* `Action.comp_forget_ε`, `Action.comp_forget_μ`, `Action.comp_forget_η`,
  `Action.comp_forget_δ`, `Action.comp_comp_forget_ε`, `Action.comp_comp_forget_μ`: the structure
  maps of a lax or oplax monoidal functor into actions, followed by `Action.forget`, are the
  underlying morphisms of the structure maps of the functor.
* `Action.comp_res_ε_hom`, `Action.comp_res_μ_hom`, `Action.comp_res_η_hom`,
  `Action.comp_res_δ_hom`: restricting the actions does not change the underlying morphisms of the
  structure maps of a functor into actions.
* `Action.tensorUnit_hom_comp_ρ`, `Action.ρ_comp_tensorUnit_hom`: morphisms of actions out of and
  into the tensor unit are invariant, because the tensor unit carries the trivial action.
-/

public section

universe u w

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Action

section TensorUnit

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] {G : Type*} [Monoid G] {M : Action V G}

/-- A morphism of actions out of the tensor unit is invariant under the action on its target. -/
@[reassoc]
theorem tensorUnit_hom_comp_ρ (c : 𝟙_ (Action V G) ⟶ M) (g : G) :
    c.hom ≫ (M.ρ g).asHom = c.hom := by
  rw [← c.comm, tensorUnit_ρ, End.one_asHom]
  exact Category.id_comp _

/-- A morphism of actions into the tensor unit is invariant under the action on its source. -/
@[reassoc]
theorem ρ_comp_tensorUnit_hom (d : M ⟶ 𝟙_ (Action V G)) (g : G) :
    (M.ρ g).asHom ≫ d.hom = d.hom := by
  rw [d.comm, tensorUnit_ρ, End.one_asHom]
  exact Category.comp_id _

end TensorUnit

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] {G H : Type*} [Monoid G] [Monoid H]
  (f : G →* H)

/-- **Restriction of an action along a monoid homomorphism is a monoidal functor.** Its unit and
tensorator are identities: restricting the tensor unit, or a tensor product, gives the same object
of `Action V G` as the tensor unit, or the tensor product of the restrictions. -/
instance resMonoidal : (res V f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := mkIso (Iso.refl _) fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      μIso _ _ := mkIso (Iso.refl _) fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      -- Each naturality and coherence axiom reduces to the corresponding identity in `V`. The
      -- `exact` restates that identity with `X.V` in place of the definitionally equal
      -- `((res V f).obj X).V`: `simp` cannot make that replacement itself, since the object
      -- whiskered by occurs in the *type* of the surrounding composite.
      μIso_hom_natural_left {X Y} g Z := by
        ext
        simp only [comp_hom, whiskerRight_hom, res_map_hom]
        exact (show g.hom ▷ Z.V ≫ 𝟙 (Y.V ⊗ Z.V) = 𝟙 (X.V ⊗ Z.V) ≫ g.hom ▷ Z.V by simp)
      μIso_hom_natural_right {X Y} Z g := by
        ext
        simp only [comp_hom, whiskerLeft_hom, res_map_hom]
        exact (show Z.V ◁ g.hom ≫ 𝟙 (Z.V ⊗ Y.V) = 𝟙 (Z.V ⊗ X.V) ≫ Z.V ◁ g.hom by simp)
      associativity X Y Z := by
        ext
        simp only [comp_hom, whiskerRight_hom, res_map_hom, associator_hom_hom, whiskerLeft_hom]
        exact (show 𝟙 (X.V ⊗ Y.V) ▷ Z.V ≫ 𝟙 ((X.V ⊗ Y.V) ⊗ Z.V) ≫ (α_ X.V Y.V Z.V).hom =
            (α_ X.V Y.V Z.V).hom ≫ X.V ◁ 𝟙 (Y.V ⊗ Z.V) ≫ 𝟙 (X.V ⊗ Y.V ⊗ Z.V) by simp)
      left_unitality X := by
        ext
        simp only [leftUnitor_hom_hom, comp_hom, whiskerRight_hom, res_map_hom]
        exact (show (λ_ X.V).hom = 𝟙 (𝟙_ V) ▷ X.V ≫ 𝟙 (𝟙_ V ⊗ X.V) ≫ (λ_ X.V).hom by simp)
      right_unitality X := by
        ext
        simp only [rightUnitor_hom_hom, comp_hom, whiskerLeft_hom, res_map_hom]
        exact (show (ρ_ X.V).hom = X.V ◁ 𝟙 (𝟙_ V) ≫ 𝟙 (X.V ⊗ 𝟙_ V) ≫ (ρ_ X.V).hom by simp) }

/-- The lax unit of the monoidal structure on restriction is the identity on the underlying
object of `V`: restricting the tensor unit gives back the tensor unit. -/
@[simp]
theorem res_ε_hom : (ε (res V f)).hom = 𝟙 (𝟙_ V) :=
  (rfl)

/-- The oplax counit of the monoidal structure on restriction is the identity on the underlying
object of `V`, being the inverse of `Action.res_ε_hom`. -/
@[simp]
theorem res_η_hom : (η (res V f)).hom = 𝟙 (𝟙_ V) :=
  (rfl)

/-- The lax tensorator of the monoidal structure on restriction is the identity on the underlying
object of `V`: the tensor product of two restrictions is the restriction of the tensor product. -/
@[simp]
theorem res_μ_hom (X Y : Action V H) : (μ (res V f) X Y).hom = 𝟙 (X.V ⊗ Y.V) :=
  (rfl)

/-- The oplax tensorator of the monoidal structure on restriction is the identity on the
underlying object of `V`, being the inverse of `Action.res_μ_hom`. -/
@[simp]
theorem res_δ_hom (X Y : Action V H) : (δ (res V f) X Y).hom = 𝟙 (X.V ⊗ Y.V) :=
  (rfl)

section Comp

variable {V} {B C : Type*} [Category* B] [MonoidalCategory B] [Category* C] [MonoidalCategory C]

-- The lemmas below are not `simp` lemmas: `simp` rewrites their left sides with
-- `Functor.LaxMonoidal.comp_ε`, `Functor.LaxMonoidal.comp_μ`, `Functor.OplaxMonoidal.comp_η` and
-- `Functor.OplaxMonoidal.comp_δ` first.

/-- The unit map of a functor into actions, followed by forgetting the action, is the underlying
morphism of the unit map of the functor. -/
theorem comp_forget_ε (A : C ⥤ Action V G) [A.LaxMonoidal] :
    ε (A ⋙ Action.forget V G) = (ε A).hom := by
  simp only [Functor.LaxMonoidal.comp_ε, forget_ε, forget_map]
  -- `Action.forget_obj` and `Action.tensorUnit_V` identify the objects of the identity.
  exact Category.id_comp _

/-- The tensor maps of a functor into actions, followed by forgetting the action, are the underlying
morphisms of the tensor maps of the functor. -/
theorem comp_forget_μ (A : C ⥤ Action V G) [A.LaxMonoidal] (X Y : C) :
    μ (A ⋙ Action.forget V G) X Y = (μ A X Y).hom := by
  simp only [Functor.LaxMonoidal.comp_μ, forget_μ, forget_map]
  -- `Action.forget_obj` and `Action.tensorObj_V` identify the objects of the identity.
  exact Category.id_comp _

/-- The counit map of a functor into actions, followed by forgetting the action, is the underlying
morphism of the counit map of the functor. -/
theorem comp_forget_η (A : C ⥤ Action V G) [A.OplaxMonoidal] :
    η (A ⋙ Action.forget V G) = (η A).hom := by
  simp only [Functor.OplaxMonoidal.comp_η, forget_η, forget_map]
  -- `Action.forget_obj` and `Action.tensorUnit_V` identify the objects of the identity.
  exact Category.comp_id _

/-- The oplax tensor structure maps of a functor into actions, followed by forgetting the action,
are the underlying morphisms of the oplax tensor structure maps of the functor. -/
theorem comp_forget_δ (A : C ⥤ Action V G) [A.OplaxMonoidal] (X Y : C) :
    δ (A ⋙ Action.forget V G) X Y = (δ A X Y).hom := by
  simp only [Functor.OplaxMonoidal.comp_δ, forget_δ, forget_map]
  -- `Action.forget_obj` and `Action.tensorObj_V` identify the objects of the identity.
  exact Category.comp_id _

/-- The unit map of a composite functor into actions, followed by forgetting the action, is the
underlying morphism of the unit map of the composite. -/
theorem comp_comp_forget_ε (K : B ⥤ C) [K.LaxMonoidal] (A : C ⥤ Action V G) [A.LaxMonoidal] :
    ε (K ⋙ A ⋙ Action.forget V G) = (ε (K ⋙ A)).hom := by
  rw [Functor.LaxMonoidal.comp_ε K (A ⋙ Action.forget V G), comp_forget_ε,
    Functor.LaxMonoidal.comp_ε K A, comp_hom, Functor.comp_map, forget_map]

/-- The tensor maps of a composite functor into actions, followed by forgetting the action, are the
underlying morphisms of the tensor maps of the composite. -/
theorem comp_comp_forget_μ (K : B ⥤ C) [K.LaxMonoidal] (A : C ⥤ Action V G) [A.LaxMonoidal]
    (X Y : B) : μ (K ⋙ A ⋙ Action.forget V G) X Y = (μ (K ⋙ A) X Y).hom := by
  rw [Functor.LaxMonoidal.comp_μ K (A ⋙ Action.forget V G), comp_forget_μ,
    Functor.LaxMonoidal.comp_μ K A, comp_hom, Functor.comp_map, forget_map]

/-- Restricting the actions does not change the underlying morphism of the unit map of a functor
into actions. -/
theorem comp_res_ε_hom (A : C ⥤ Action V H) [A.LaxMonoidal] :
    (ε (A ⋙ res V f)).hom = (ε A).hom := by
  simp only [Functor.LaxMonoidal.comp_ε, comp_hom, res_ε_hom, res_map_hom]
  -- `Action.res_obj_V` and `Action.tensorUnit_V` identify the objects of the identity.
  exact Category.id_comp _

/-- Restricting the actions does not change the underlying morphisms of the tensor maps of a functor
into actions. -/
theorem comp_res_μ_hom (A : C ⥤ Action V H) [A.LaxMonoidal] (X Y : C) :
    (μ (A ⋙ res V f) X Y).hom = (μ A X Y).hom := by
  simp only [Functor.LaxMonoidal.comp_μ, comp_hom, res_μ_hom, res_map_hom]
  -- `Action.res_obj_V` and `Action.tensorObj_V` identify the objects of the identity.
  exact Category.id_comp _

/-- Restricting the actions does not change the underlying morphism of the counit map of a functor
into actions. -/
theorem comp_res_η_hom (A : C ⥤ Action V H) [A.OplaxMonoidal] :
    (η (A ⋙ res V f)).hom = (η A).hom := by
  simp only [Functor.OplaxMonoidal.comp_η, comp_hom, res_η_hom, res_map_hom]
  -- `Action.res_obj_V` and `Action.tensorUnit_V` identify the objects of the identity.
  exact Category.comp_id _

/-- Restricting the actions does not change the underlying morphisms of the oplax tensor structure
maps of a functor into actions. -/
theorem comp_res_δ_hom (A : C ⥤ Action V H) [A.OplaxMonoidal] (X Y : C) :
    (δ (A ⋙ res V f) X Y).hom = (δ A X Y).hom := by
  simp only [Functor.OplaxMonoidal.comp_δ, comp_hom, res_δ_hom, res_map_hom]
  -- `Action.res_obj_V` and `Action.tensorObj_V` identify the objects of the identity.
  exact Category.comp_id _

end Comp

-- In the three instances below, `exact (show … by simp)` restates the goal with `X.V` in place of
-- `((res V f).obj X).V`, as in `Action.resMonoidal`. After the `simp only`, the composites contain
-- both forms as objects. They agree only after `Action.res` is unfolded, which `dsimp` and `simp`
-- do not do: `dsimp; simp` fails on each goal with "`simp` made no progress".

/-- The natural isomorphism `Action.resId` from restriction along the identity to the identity
functor is monoidal. -/
instance resId_isMonoidal {G : Type*} [Monoid G] : NatTrans.IsMonoidal (resId V (G := G)).hom where
  unit := by
    ext
    simp only [comp_hom, res_ε_hom, resId_hom_app_hom, Functor.LaxMonoidal.id_ε, id_hom]
    exact (show 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V) = 𝟙 (𝟙_ V) by simp)
  tensor X Y := by
    ext
    simp only [comp_hom, tensorHom_hom, res_μ_hom, resId_hom_app_hom, Functor.LaxMonoidal.id_μ,
      id_hom]
    exact (show 𝟙 (X.V ⊗ Y.V) ≫ 𝟙 (X.V ⊗ Y.V) = (𝟙 X.V ⊗ₘ 𝟙 Y.V) ≫ 𝟙 (X.V ⊗ Y.V) by simp)

/-- The natural isomorphism `Action.resComp` from successive restrictions to restriction along
a composite is monoidal. -/
instance resComp_isMonoidal {K : Type*} [Monoid K] (f : G →* H) (g : H →* K) :
    NatTrans.IsMonoidal (resComp V f g).hom where
  unit := by
    ext
    simp only [comp_hom, Functor.LaxMonoidal.comp_ε, res_map_hom, res_ε_hom, resComp_hom_app_hom]
    exact (show (𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V)) ≫ 𝟙 (𝟙_ V) = 𝟙 (𝟙_ V) by simp)
  tensor X Y := by
    ext
    simp only [comp_hom, tensorHom_hom, Functor.LaxMonoidal.comp_μ, res_map_hom, res_μ_hom,
      resComp_hom_app_hom]
    exact (show (𝟙 (X.V ⊗ Y.V) ≫ 𝟙 (X.V ⊗ Y.V)) ≫ 𝟙 (X.V ⊗ Y.V) =
      (𝟙 X.V ⊗ₘ 𝟙 Y.V) ≫ 𝟙 (X.V ⊗ Y.V) by simp)

/-- The natural isomorphism `Action.resCongr` between restrictions along equal homomorphisms is
monoidal. -/
instance resCongr_isMonoidal {f f' : G →* H} (h : f = f') :
    NatTrans.IsMonoidal (resCongr V h).hom where
  unit := by
    ext
    simp only [comp_hom, res_ε_hom, resCongr_hom]
    exact (show 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V) = 𝟙 (𝟙_ V) by simp)
  tensor X Y := by
    ext
    simp only [comp_hom, tensorHom_hom, res_μ_hom, resCongr_hom]
    exact (show 𝟙 (X.V ⊗ Y.V) ≫ 𝟙 (X.V ⊗ Y.V) = (𝟙 X.V ⊗ₘ 𝟙 Y.V) ≫ 𝟙 (X.V ⊗ Y.V) by simp)

end Action

namespace CategoryTheory.Functor

variable {V W : Type*} [Category V] [Category W] {G H : Type*} [Monoid G] [Monoid H]

/-- The commuting isomorphism of restriction of actions with `F.mapAction` is monoidal when `F`
is a lax monoidal functor, hence also when it is monoidal. -/
instance mapActionResIso_isMonoidal [MonoidalCategory V] [MonoidalCategory W] (F : V ⥤ W)
    [F.LaxMonoidal] (f : G →* H) : NatTrans.IsMonoidal (F.mapActionResIso f).hom where
  -- Each `exact (show … by simp)` restates the goal with `F.obj X.V` in place of the underlying
  -- object of `(F.mapAction H ⋙ Action.res W f).obj X`. The two forms agree only after `Action.res`
  -- and `Functor.mapAction` are unfolded, so `dsimp; simp` makes no progress here.
  unit := by
    ext
    simp only [Action.comp_hom, Functor.LaxMonoidal.comp_ε, Action.res_map_hom,
      Functor.mapAction_map_hom, Action.res_ε_hom, mapAction_ε_hom, mapActionResIso_hom_app_hom]
    exact (show (𝟙 (𝟙_ W) ≫ ε F) ≫ 𝟙 (F.obj (𝟙_ V)) = ε F ≫ F.map (𝟙 (𝟙_ V)) by simp)
  tensor X Y := by
    ext
    simp only [Action.comp_hom, Action.tensorHom_hom, Functor.LaxMonoidal.comp_μ,
      Action.res_map_hom, Functor.mapAction_map_hom, Action.res_μ_hom, mapAction_μ_hom,
      mapActionResIso_hom_app_hom]
    exact (show (𝟙 (F.obj X.V ⊗ F.obj Y.V) ≫ μ F X.V Y.V) ≫ 𝟙 (F.obj (X.V ⊗ Y.V)) =
      (𝟙 (F.obj X.V) ⊗ₘ 𝟙 (F.obj Y.V)) ≫ μ F X.V Y.V ≫ F.map (𝟙 (X.V ⊗ Y.V)) by simp)

end CategoryTheory.Functor
