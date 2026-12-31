/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import TauCeti.CategoryTheory.Monoidal.Action.AlphaInduction
-- Supply the left tensoring instances for alpha-induction on a linear monoidal category.
public import TauCeti.CategoryTheory.Monoidal.Action.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Action.RegularModuleFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.Restriction

/-!
# The right action induced by a braiding

A left module category over a braided monoidal category `B` has a canonical bimodule
structure. Its right action is `m ⊙ᵣ X = X ⊙ₗ m`. To act successively by `X` and `Y` on the
right, the tensor factors must switch places. The comparison from two successive actions
to a single one uses `(β_ Y X).hom`.

* `MonoidalRightAction.braidedRightAction` restricts the given left action along Mathlib's
  monoidal `MonoidalOpposite.unmopFunctor` and then reads the result as a right action.
  Use it locally, since there can be other right actions on the same category.
* `MonoidalLeftAction.braidedMiddleIso` interchanges the left and right actions.
  Its forward map is the lax lineator of `TauCeti.alphaInductionMinus`. The two mixed
  pentagons and both unit triangles allow this bimodule structure to be used in balanced
  products.
* `Functor.braidedRightLinear` equips a left module functor with the corresponding
  right lineators.
* `TauCeti.regularBraidedActionIso` compares this construction on the regular module
  with ordinary right tensoring via `TauCeti.ModuleFunctor.regularEquivalence`.
  This monoidal isomorphism implies that both alpha-inductions are equivalences on the
  regular module.

We use (16) of Davydov–Nikshych for the right action. In the direction of (17) we use
`(β_ Y X).inv` in place of `(β_ X Y).hom`. Thus the middle constraint after the left
associator is exactly the right associator. This convention gives the monoidal comparison
above without a symmetry assumption.

## References

* A. Davydov and D. Nikshych, *The Picard crossed module of a braided tensor category*,
  Algebra Number Theory 7 (2013), arXiv:1202.0061, §§2.6, 2.8–2.9.
-/

public section

namespace CategoryTheory

open MonoidalCategory MonoidalOpposite MonoidalLeftAction
open scoped MonoidalRightAction

variable {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
  {M : Type*} [Category* M] [MonoidalLeftAction B M]

namespace MonoidalCategory.MonoidalRightAction

variable (B M) in
/-- A left action of a braided category gives a right action via the braided monoidal
functor from the monoidal opposite. The abbreviation lets the action on objects and
morphisms reduce to the original left action. -/
abbrev braidedRightAction : MonoidalRightAction B M :=
  letI := (unmopFunctor B).restrictMonoidalLeftAction M
  -- Keep the object formula reducible so mixed composites simplify across both actions.
  { rightActionOfMonoidalOppositeLeftAction B M with actionObj m X := X ⊙ₗ m }

attribute [local instance] braidedRightAction

/-- Right multiplication by `X` is the original action functor of `X`. -/
@[simp] theorem braidedRightAction_actionRight (X : B) :
    actionRight M X = MonoidalLeftAction.actionLeft M X := rfl

@[simp] theorem braidedRightAction_actionObj (m : M) (X : B) :
    m ⊙ᵣ X = X ⊙ₗ m := rfl

@[simp] theorem braidedRightAction_actionHomLeft {m n : M} (f : m ⟶ n) (X : B) :
    f ⊵ᵣ X = X ⊴ₗ f := rfl

@[simp] theorem braidedRightAction_actionHomRight (m : M) {X Y : B} (f : X ⟶ Y) :
    m ⊴ᵣ f = f ⊵ₗ m := rfl

@[simp] theorem braidedRightAction_actionHom {m n : M} {X Y : B} (f : m ⟶ n) (g : X ⟶ Y) :
    f ⊙ᵣₘ g = g ⊙ₗₘ f := by
  simp only [MonoidalRightAction.actionHom_def', braidedRightAction_actionHomRight,
    braidedRightAction_actionHomLeft, MonoidalLeftAction.actionHom_def]

/-- The right associator splits the action of a tensor product in reverse order. -/
@[simp] theorem braidedRightAction_actionAssocIso_hom (m : M) (X Y : B) :
    (αᵣ m X Y).hom = (β_ Y X).inv ⊵ₗ m ≫ (αₗ Y X m).hom :=
  (unmopFunctor B).restrictMonoidalLeftAction_actionAssocIso_hom (mop Y) (mop X) m

/-- The inverse right associator uses the forward braiding on `Y ⊗ X`. -/
@[simp] theorem braidedRightAction_actionAssocIso_inv (m : M) (X Y : B) :
    (αᵣ m X Y).inv = (αₗ Y X m).inv ≫ (β_ Y X).hom ⊵ₗ m :=
  (unmopFunctor B).restrictMonoidalLeftAction_actionAssocIso_inv (mop Y) (mop X) m

/-- The two unitors agree. -/
@[simp] theorem braidedRightAction_actionUnitIso (m : M) :
    ρᵣ[B] m = λₗ[B] m := by
  apply Iso.ext
  exact ((unmopFunctor B).restrictMonoidalLeftAction_actionUnitIso_hom m).trans
    (MonoidalLeftAction.id_actionHomLeft_assoc (𝟙_ B) m _)

end MonoidalCategory.MonoidalRightAction

attribute [local instance] MonoidalRightAction.braidedRightAction

namespace Functor

open LaxLeftLinear OplaxLeftLinear LaxRightLinear OplaxRightLinear

variable {N : Type*} [Category* N] [MonoidalLeftAction B N] (F : M ⥤ N)

variable (B) in
/-- A lax left module functor intertwines the induced right actions with the same lax
lineator. Restriction to the monoidal opposite interchanges the two actors. -/
@[instance_reducible]
def braidedLaxRightLinear [F.LaxLeftLinear B] : F.LaxRightLinear B :=
  letI := (unmopFunctor B).restrictMonoidalLeftAction M
  letI := (unmopFunctor B).restrictMonoidalLeftAction N
  letI := (unmopFunctor B).restrictLaxLeftLinear F
  { μᵣ m X := μₗ F (mop X) m
    μᵣ_naturality_right m _ _ f := μₗ_naturality_left F f.mop m
    μᵣ_naturality_left f X := μₗ_naturality_right F (mop X) f
    μᵣ_associativity m X Y := μₗ_associativity F (mop Y) (mop X) m
    μᵣ_unitality m := μₗ_unitality F (C := Bᴹᵒᵖ) m }

variable (B) in
/-- An oplax left module functor intertwines the induced right actions with the same
oplax lineator. -/
@[instance_reducible]
def braidedOplaxRightLinear [F.OplaxLeftLinear B] : F.OplaxRightLinear B :=
  letI := (unmopFunctor B).restrictMonoidalLeftAction M
  letI := (unmopFunctor B).restrictMonoidalLeftAction N
  letI := (unmopFunctor B).restrictOplaxLeftLinear F
  { δᵣ m X := δₗ F (mop X) m
    δᵣ_naturality_right m _ _ f := δₗ_naturality_left F f.mop m
    δᵣ_naturality_left f X := δₗ_naturality_right F (mop X) f
    δᵣ_associativity m X Y := δₗ_associativity F (mop Y) (mop X) m
    δᵣ_unitality_inv m := δₗ_unitality_inv F (C := Bᴹᵒᵖ) m }

@[simp] theorem braidedLaxRightLinear_μᵣ [F.LaxLeftLinear B] (m : M) (X : B) :
    letI := F.braidedLaxRightLinear B
    μᵣ F m X = μₗ F X m := by
  exact (unmopFunctor B).restrictLaxLeftLinear_μₗ F (mop X) m

@[simp] theorem braidedOplaxRightLinear_δᵣ [F.OplaxLeftLinear B] (m : M) (X : B) :
    letI := F.braidedOplaxRightLinear B
    δᵣ F m X = δₗ F X m := by
  exact (unmopFunctor B).restrictOplaxLeftLinear_δₗ F (mop X) m

variable (B) in
/-- A left module functor intertwines the induced right actions with the same mutually
inverse lineators. -/
@[instance_reducible]
def braidedRightLinear [F.LeftLinear B] : F.RightLinear B :=
  { F.braidedLaxRightLinear B, F.braidedOplaxRightLinear B with
    μᵣ_comp_δᵣ m X := by simp
    δᵣ_comp_μᵣ m X := by simp }

end Functor

namespace MonoidalCategory.MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxRightLinear

section Left

-- Fixing the right actor, use its half-braiding to commute with the left action.
private noncomputable local instance actionLeftOfBraidedLeftLinear (Y : B) :
    (actionLeft M Y).LeftLinear B :=
  HalfBraiding.actionLeftLeftLinear M (Center.ofBraidedObj Y).2

/-- The middle associativity constraint in the direction of Davydov–Nikshych (17),
with the inverse braiding on `Y ⊗ X` as explained above. -/
noncomputable def braidedMiddleIso (X : B) (m : M) (Y : B) :
    X ⊙ₗ (m ⊙ᵣ Y) ≅ (X ⊙ₗ m) ⊙ᵣ Y :=
  Functor.LeftLinear.μₗIso (actionLeft M Y) X m

/-- The middle constraint moves the left actor past the right actor by the inverse braiding. -/
@[simp] theorem braidedMiddleIso_hom (X : B) (m : M) (Y : B) :
    (braidedMiddleIso X m Y).hom =
      (αₗ X Y m).inv ≫ (β_ Y X).inv ⊵ₗ m ≫ (αₗ Y X m).hom :=
  HalfBraiding.actionLeftLeftLinear_μₗ (Center.ofBraidedObj Y).2 X m

/-- The inverse middle constraint uses the inverse of the same crossing. -/
@[simp] theorem braidedMiddleIso_inv (X : B) (m : M) (Y : B) :
    (braidedMiddleIso X m Y).inv =
      (αₗ Y X m).inv ≫ (β_ Y X).hom ⊵ₗ m ≫ (αₗ X Y m).hom :=
  HalfBraiding.actionLeftLeftLinear_δₗ (Center.ofBraidedObj Y).2 X m

/-- Splitting a left action and then moving the second factor across the module
object gives exactly the right action associator. -/
@[simp] theorem actionAssocIso_trans_braidedMiddleIso (X Y : B) (m : M) :
    αₗ X Y m ≪≫ braidedMiddleIso X m Y = αᵣ m X Y := by
  ext
  simp

/-- Naturality of the middle constraint in the left actor. -/
@[reassoc] theorem braidedMiddleIso_hom_naturality_left {X X' : B} (f : X ⟶ X') (m : M)
    (Y : B) :
    f ⊵ₗ (m ⊙ᵣ Y) ≫ (braidedMiddleIso X' m Y).hom =
      (braidedMiddleIso X m Y).hom ≫ (f ⊵ₗ m) ⊵ᵣ Y :=
  μₗ_naturality_left (actionLeft M Y) f m

/-- Naturality of the middle constraint in the module object. -/
@[reassoc] theorem braidedMiddleIso_hom_naturality_middle (X : B) {m n : M} (f : m ⟶ n)
    (Y : B) :
    X ⊴ₗ (f ⊵ᵣ Y) ≫ (braidedMiddleIso X n Y).hom =
      (braidedMiddleIso X m Y).hom ≫ (X ⊴ₗ f) ⊵ᵣ Y :=
  μₗ_naturality_right (actionLeft M Y) X f

/-- The mixed pentagon for a tensor product of left actors. -/
@[reassoc] theorem braidedMiddleIso_tensor_left (X X' : B) (m : M) (Y : B) :
    (braidedMiddleIso (X ⊗ X') m Y).hom ≫ (αₗ X X' m).hom ⊵ᵣ Y =
      (αₗ X X' (m ⊙ᵣ Y)).hom ≫ X ⊴ₗ (braidedMiddleIso X' m Y).hom ≫
        (braidedMiddleIso X (X' ⊙ₗ m) Y).hom :=
  μₗ_associativity (actionLeft M Y) X X' m

/-- The mixed triangle for the left unit. -/
@[reassoc] theorem braidedMiddleIso_tensorUnit_left (m : M) (Y : B) :
    (braidedMiddleIso (𝟙_ B) m Y).hom ≫ (λₗ m).hom ⊵ᵣ Y = (λₗ (m ⊙ᵣ Y)).hom :=
  (μₗ_unitality (actionLeft M Y) (C := B) m).symm

end Left

-- Fixing the left actor instead, the very same crossing is the oplax lineator
-- of positive alpha-induction, transported to the induced right action.
private noncomputable local instance actionLeftOplaxRightLinear (X : B) :
    (actionLeft M X).OplaxRightLinear B :=
  letI := actionLeftLeftLinear M X
  (actionLeft M X).braidedOplaxRightLinear B

private theorem δᵣ_actionLeft_eq_braidedMiddleIso_hom (X : B) (m : M) (Y : B) :
    δᵣ (actionLeft M X) m Y = (braidedMiddleIso X m Y).hom := by
  unfold actionLeftOplaxRightLinear
  rw [Functor.braidedOplaxRightLinear_δᵣ, braidedMiddleIso_hom]
  exact actionLeftLeftLinear_δₗ X Y m

/-- Naturality of the middle constraint in the right actor. -/
@[reassoc] theorem braidedMiddleIso_hom_naturality_right (X : B) (m : M) {Y Y' : B}
    (f : Y ⟶ Y') :
    X ⊴ₗ (m ⊴ᵣ f) ≫ (braidedMiddleIso X m Y').hom =
      (braidedMiddleIso X m Y).hom ≫ (X ⊙ₗ m) ⊴ᵣ f := by
  simpa only [δᵣ_actionLeft_eq_braidedMiddleIso_hom] using!
    δᵣ_naturality_right (actionLeft M X) m f

/-- The mixed pentagon for a tensor product of right actors. -/
@[reassoc] theorem braidedMiddleIso_tensor_right (X : B) (m : M) (Y Y' : B) :
    (braidedMiddleIso X m (Y ⊗ Y')).hom ≫ (αᵣ (X ⊙ₗ m) Y Y').hom =
      X ⊴ₗ (αᵣ m Y Y').hom ≫ (braidedMiddleIso X (m ⊙ᵣ Y) Y').hom ≫
        (braidedMiddleIso X m Y).hom ⊵ᵣ Y' := by
  simpa only [δᵣ_actionLeft_eq_braidedMiddleIso_hom] using!
    δᵣ_associativity (actionLeft M X) m Y Y'

/-- The mixed triangle for the right unit. -/
@[reassoc] theorem braidedMiddleIso_tensorUnit_right (X : B) (m : M) :
    (braidedMiddleIso X m (𝟙_ B)).hom ≫ (ρᵣ[B] (X ⊙ₗ m)).hom =
      X ⊴ₗ (ρᵣ[B] m).hom := by
  simpa only [δᵣ_actionLeft_eq_braidedMiddleIso_hom] using!
    δᵣ_unitality_hom (actionLeft M X) (C := B) m

end MonoidalCategory.MonoidalLeftAction

open Functor.LaxLeftLinear Functor.LaxRightLinear

variable {N : Type*} [Category* N] [MonoidalLeftAction B N]

/-- A lax left module functor with the induced right lineator respects the middle constraint.
This is the mixed compatibility required of a lax bimodule functor. -/
@[reassoc] theorem Functor.braidedLaxRightLinear_map_braidedMiddleIso_hom
    (F : M ⥤ N) [F.LaxLeftLinear B] (X : B) (m : M) (Y : B) :
    letI := F.braidedLaxRightLinear B
    X ⊴ₗ μᵣ F m Y ≫ μₗ F X (m ⊙ᵣ Y) ≫ F.map (braidedMiddleIso X m Y).hom =
      (braidedMiddleIso X (F.obj m) Y).hom ≫ μₗ F X m ⊵ᵣ Y ≫ μᵣ F (X ⊙ₗ m) Y := by
  simp only [braidedMiddleIso_hom, Functor.braidedLaxRightLinear_μᵣ,
    MonoidalRightAction.braidedRightAction_actionObj,
    MonoidalRightAction.braidedRightAction_actionHomLeft, map_comp, Category.assoc]
  rw [μₗ_associativity_inv_assoc, ← μₗ_naturality_left_assoc, μₗ_associativity]

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

/-- An oplax left module functor with the induced right lineator respects the middle
constraint. This is the mixed compatibility required of an oplax bimodule functor. -/
@[reassoc] theorem Functor.braidedOplaxRightLinear_map_braidedMiddleIso_hom
    (F : M ⥤ N) [F.OplaxLeftLinear B] (X : B) (m : M) (Y : B) :
    letI := F.braidedOplaxRightLinear B
    F.map (braidedMiddleIso X m Y).hom ≫ δᵣ F (X ⊙ₗ m) Y ≫ δₗ F X m ⊵ᵣ Y =
      δₗ F X (m ⊙ᵣ Y) ≫ X ⊴ₗ δᵣ F m Y ≫ (braidedMiddleIso X (F.obj m) Y).hom := by
  simp only [braidedMiddleIso_hom, Functor.braidedOplaxRightLinear_δᵣ,
    MonoidalRightAction.braidedRightAction_actionObj,
    MonoidalRightAction.braidedRightAction_actionHomLeft, map_comp, Category.assoc]
  rw [← δₗ_associativity, δₗ_naturality_left_assoc, δₗ_associativity_inv_assoc]

end CategoryTheory

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction BraidedCategory
open Functor.LaxMonoidal
open scoped MonoidalRightAction

variable (R : Type*) [Semiring R] {B : Type*} [Category* B] [MonoidalCategory B]
  [BraidedCategory B]

section Action

variable {M : Type*} [Category* M] [Preadditive M] [Linear R M]
  [MonoidalLeftAction B M] [∀ X : B, (actionLeft M X).Additive]
  [∀ X : B, (actionLeft M X).Linear R]

attribute [local instance] MonoidalRightAction.braidedRightAction

/-- Acting on the right by `Y` and then `X` amounts to acting by `Y ⊗ X`. The tensorator
of alpha-induction from the monoidal opposite is precisely this comparison. -/
theorem unmopFunctor_comp_alphaInductionMinus_μ_val_app (X Y : Bᴹᵒᵖ) (m : M) :
    (μ (unmopFunctor B ⋙ alphaInductionMinus R B M) X Y).val.app m =
      (αᵣ m Y.unmop X.unmop).inv := by
  -- Evaluate the composite before reducing the tensorator inside the dependent map.
  simp only [Functor.LaxMonoidal.comp_μ, ModuleFunctor.comp_val, NatTrans.comp_app]
  simp only [alphaInductionMinus_μ_val_app, alphaInductionMinus_map_val, curriedAction_map_app]
  simp only [unmopFunctor_μ, MonoidalRightAction.braidedRightAction_actionAssocIso_inv]
  -- The remaining object projections of unmopFunctor are definitionally unmop.
  rfl

/-- The unit comparison of alpha-induction from the monoidal opposite is the inverse
right action unitor. -/
theorem unmopFunctor_comp_alphaInductionMinus_ε_val_app (m : M) :
    (ε (unmopFunctor B ⋙ alphaInductionMinus R B M)).val.app m = (ρᵣ[B] m).inv := by
  simp only [Functor.LaxMonoidal.comp_ε, ModuleFunctor.comp_val, NatTrans.comp_app]
  simp only [alphaInductionMinus_ε_val_app, alphaInductionMinus_map_val, curriedAction_map_app]
  simp only [unmopFunctor_ε, MonoidalRightAction.braidedRightAction_actionUnitIso]
  -- Expose the action objects hidden by the bundled functors so id_actionHomLeft matches.
  change (λₗ[B] m).inv ≫ 𝟙 (𝟙_ B) ⊵ₗ m = (λₗ[B] m).inv
  simp

end Action

section Regular

variable (B) [Preadditive B] [∀ X : B, (actionLeft B X).Additive]

/-- The braiding transports additivity of left tensoring to right tensoring. -/
local instance actionRightAdditiveOfBraided (X : B) : (actionRight B X).Additive :=
  Functor.additive_of_iso (F := actionLeft B X) (tensorLeftIsoTensorRight X)

variable [Linear R B] [∀ X : B, (actionLeft B X).Linear R]

/-- The braiding transports linearity of left tensoring to right tensoring. -/
local instance actionRightLinearOfBraided (X : B) : (actionRight B X).Linear R :=
  Functor.linear_of_iso R (F := actionLeft B X) (tensorLeftIsoTensorRight X)

/-- On the regular module, the right action induced by the braiding is isomorphic to
ordinary right tensoring. The components are morphisms of left module functors. -/
noncomputable def regularBraidedActionIso :
    unmopFunctor B ⋙ alphaInductionMinus R B B ≅
      (ModuleFunctor.regularEquivalence R B).functor :=
  NatIso.ofComponents (fun X ↦ ModuleFunctor.isoMk
    (by exact tensorLeftIsoTensorRight X.unmop) ⟨fun Y Z ↦ by
      -- The two module functor values reduce to the left and right actions of X.
      -- Write them explicitly so the lineator lemmas match both dependent instances.
      change Functor.LaxLeftLinear.μₗ
          ((alphaInductionMinus R B B).obj X.unmop).toFunctor Y Z ≫ (β_ X.unmop (Y ⊗ Z)).hom =
        Y ◁ (β_ X.unmop Z).hom ≫
          Functor.LaxLeftLinear.μₗ (actionRightModuleFunctor R B X.unmop).toFunctor Y Z
      rw [alphaInductionMinus_obj_μₗ, actionRightModuleFunctor_μₗ]
      -- Evaluate the action associators and action on morphisms in the regular module.
      change ((α_ Y X.unmop Z).inv ≫ (β_ X.unmop Y).inv ▷ Z ≫ (α_ X.unmop Y Z).hom) ≫
          (β_ X.unmop (Y ⊗ Z)).hom = Y ◁ (β_ X.unmop Z).hom ≫ (α_ Y Z X.unmop).inv
      simp [braiding_tensor_right_hom]⟩) (fun f ↦ by
    ext Z
    simp only [ModuleFunctor.comp_val, NatTrans.comp_app, Functor.comp_map,
      ModuleFunctor.regularEquivalence_functor_map_val_app]
    simp only [alphaInductionMinus_map_val, curriedAction_map_app]
    -- On the regular module the left action on morphisms is right whiskering.
    exact braiding_naturality_left f.unmop Z)

@[simp] theorem regularBraidedActionIso_hom_app_val_app (X : Bᴹᵒᵖ) (m : B) :
    ((regularBraidedActionIso R B).hom.app X).val.app m = (β_ X.unmop m).hom := (rfl)

@[simp] theorem regularBraidedActionIso_inv_app_val_app (X : Bᴹᵒᵖ) (m : B) :
    ((regularBraidedActionIso R B).inv.app X).val.app m = (β_ X.unmop m).inv := (rfl)

/-- The regular comparison respects the right action unitor and associator. -/
instance : NatTrans.IsMonoidal (regularBraidedActionIso R B).hom where
  unit := by
    ext m
    rw [ModuleFunctor.comp_val, NatTrans.comp_app,
      unmopFunctor_comp_alphaInductionMinus_ε_val_app, regularBraidedActionIso_hom_app_val_app,
      ModuleFunctor.regularEquivalence_functor_ε_val_app,
      MonoidalRightAction.braidedRightAction_actionUnitIso]
    -- The regular left action unitor is the monoidal left unitor.
    change (λ_ m).inv ≫ (β_ (𝟙_ B) m).hom = (ρ_ m).inv
    simp
  tensor X Y := by
    ext m
    simp only [ModuleFunctor.comp_val, NatTrans.comp_app, ModuleFunctor.tensorHom_val,
      NatTrans.hcomp_app, regularBraidedActionIso_hom_app_val_app,
      unmopFunctor_comp_alphaInductionMinus_μ_val_app,
      ModuleFunctor.regularEquivalence_functor_μ_val_app,
      MonoidalRightAction.braidedRightAction_actionAssocIso_inv]
    -- Evaluate horizontal composition on m. The regular module acts by tensoring.
    change ((α_ X.unmop Y.unmop m).inv ≫ (β_ X.unmop Y.unmop).hom ▷ m) ≫
        (β_ (Y.unmop ⊗ X.unmop) m).hom =
      ((β_ X.unmop (Y.unmop ⊗ m)).hom ≫ (β_ Y.unmop m).hom ▷ X.unmop) ≫
        (α_ m Y.unmop X.unmop).hom
    simp [braiding_tensor_left_hom, braiding_tensor_right_hom]

/-- Negative alpha-induction on the regular module is an equivalence. -/
instance isEquivalence_alphaInductionMinus_regular : (alphaInductionMinus R B B).IsEquivalence := by
  have : (unmopFunctor B).IsEquivalence := (mopEquiv B).isEquivalence_inverse
  have := Functor.isEquivalence_of_iso (regularBraidedActionIso R B).symm
  exact Functor.isEquivalence_of_comp_left (unmopFunctor B) _

/-- Positive alpha-induction on the regular module is an equivalence. -/
instance isEquivalence_alphaInductionPlus_regular : (alphaInductionPlus R B B).IsEquivalence := by
  let := reverseBraiding B
  exact isEquivalence_alphaInductionMinus_regular R B

end Regular

end TauCeti
