/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor
public import TauCeti.CategoryTheory.Monoidal.Mod.Colimits
public import Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# The Eilenberg–Watts theorem for modules in a monoidal category

Let `A` and `B` be monoid objects in a monoidal category `C` with coequalizers, such that tensoring
on either side preserves (universe-`0` small) colimits, the standing hypotheses of the relative
tensor product `TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor`. Right `A`-modules are
encoded, as in `TauCeti.CategoryTheory.Monoidal.Mod.OneSided`, as objects of `Mod Cᴹᵒᵖ (mop A)`,
and `C` acts on them on the left by `X ⊙ₗ M = X ⊗ M` (`Mod.rightModLeftAction`). An
`A`-`B`-bimodule `V` defines the left-linear relative tensor product functor `- ⊗_A V` from right
`A`-modules to right `B`-modules (`Bimod.rightModTensor`). This file shows that `V ↦ - ⊗_A V` is
fully faithful on left-linear natural transformations, and that every left-linear functor
preserving coequalizers is of this form: it is `- ⊗_A F A`, for the bimodule `F A` obtained by
evaluating `F` on the regular right module.

* The multiplication `A ⊗ A ⟶ A` is a morphism of right modules from `A ⊙ₗ A` to the regular right
  module `A` (`Mod.rightRegularMulHom`). A lax left-linear functor `F` carries it, through its
  lineator `A ⊗ F A ⟶ F (A ⊗ A)`, to a left action of `A` on `F A` commuting with the right action
  of `B`: this is the `A`-`B`-bimodule `Bimod.ofLeftLinear F`. Left-linear natural transformations
  induce morphisms of these bimodules (`Bimod.ofLeftLinearMap`).
* The lineator `M ⊗ F A ⟶ F (M ⊗ A)` followed by the image of the action `M ⊗ A ⟶ M`
  (`Mod.rightSmulHom`) is balanced over `A`, and induces a left-linear natural transformation
  `Bimod.rightModTensorOfLeftLinear F : - ⊗_A F A ⟶ F`, natural in `F`.
* For `F = - ⊗_A V`, the left action of `A` on `V` induces `A ⊗_A V ≅ V`
  (`Bimod.ofLeftLinearRightModTensorIso`), and `- ⊗_A (A ⊗_A V) ⟶ - ⊗_A V` is induced by it. Hence
  left-linear natural transformations `- ⊗_A V ⟶ - ⊗_A W` are the transformations induced by
  morphisms of bimodules `V ⟶ W` (`Bimod.rightModTensorHomEquiv`).
* A right module `M` is the coequalizer of its canonical presentation by free right modules
  `M ⊗ A ⊗ A ⇉ M ⊗ A ⟶ M` (`Mod.isColimitRightPresentationCofork`), which is split in `C`. It is
  the Beck coequalizer (`Monad.beckCoequalizer`) of the free right module monad `- ⊗ A`, written
  with the action of `C` on right modules so that lineators apply to it. Hence if `F` is
  left-linear and preserves coequalizers, `- ⊗_A F A ⟶ F` is an isomorphism
  (`Bimod.rightModTensorOfLeftLinearIso`).

In an abelian setting an additive functor between categories of modules is right exact exactly
when it preserves coequalizers, so this identifies right exact additive module functors with
bimodules.

## Main definitions

* `Mod.rightRegular A`: the regular right `A`-module, `Mod.regular (mop A)` up to reducible
  unfolding; `Mod.rightRegularMulHom A : A ⊗ A ⟶ A` and `Mod.rightSmulHom M : M ⊗ A ⟶ M`, the
  multiplication and the action as morphisms of right modules.
* `Mod.rightPresentationCofork M`: the presentation `M ⊗ A ⊗ A ⇉ M ⊗ A ⟶ M`.
* `Bimod.ofLeftLinear F`: the `A`-`B`-bimodule `F A` of a lax left-linear functor `F`, and
  `Bimod.ofLeftLinearMap τ : F A ⟶ G A` for a left-linear natural transformation `τ`.
* `Bimod.rightModTensorOfLeftLinear F : - ⊗_A F A ⟶ F`, and the isomorphism
  `Bimod.rightModTensorOfLeftLinearIso F` when `F` is left-linear and preserves coequalizers.
* `Bimod.ofLeftLinearRightModTensorIso V : A ⊗_A V ≅ V`.
* `Bimod.rightModTensorHomEquiv`: morphisms of bimodules `V ⟶ W` are equivalent to left-linear
  natural transformations `- ⊗_A V ⟶ - ⊗_A W`.

## Main statements

* `Mod.isColimitRightPresentationCofork`: a right module is the coequalizer of its canonical
  presentation, split by `Mod.isSplitCoequalizerRightPresentation`.
* `Bimod.isLeftLinear_rightModTensorOfLeftLinear` and
  `Bimod.rightModTensorMap_rightModTensorOfLeftLinear`: the comparison is left-linear and natural.
* `Bimod.rightModTensorOfLeftLinear_rightModTensor`: for `F = - ⊗_A V`, the comparison is induced
  by `A ⊗_A V ≅ V`, and so is invertible.
* `Bimod.isIso_rightModTensorOfLeftLinear`: the comparison is invertible when `F` is left-linear
  and preserves coequalizers.
* `Bimod.exists_rightModTensorMap_eq` and `Bimod.rightModTensorMap_injective`: `V ↦ - ⊗_A V` is
  full and faithful on left-linear natural transformations.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 7.11, Proposition 7.11.1.
* S. Eilenberg, *Abstract description of some basic functors*, J. Indian Math. Soc. 24 (1960).
* C. E. Watts, *Intrinsic characterizations of some additive functors*, Proc. Amer. Math. Soc. 11
  (1960).
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite Limits MonObj
open scoped MonoidalLeftAction

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] rightModLeftAction

section RightRegular

variable (A : C) [MonObj A]

/-- The regular right `A`-module: `A` acting on itself by multiplication. It is the free right
`A`-module on the unit object, the generator at which a functor out of right `A`-modules is
evaluated. -/
abbrev rightRegular : Mod Cᴹᵒᵖ (mop A) where
  X := mop A
  mod :=
    { smul := μ[A].mop
      one_smul := Quiver.Hom.unmop_inj (MonObj.mul_one A)
      mul_smul := Quiver.Hom.unmop_inj (MonObj.mul_assoc_flip A) }

/-- The right regular module is Mathlib's regular module `Mod.regular (mop A)` over the monoid
object `mop A` of `Cᴹᵒᵖ`. -/
theorem rightRegular_eq : rightRegular A = regular (mop A) := (rfl)

/-- The multiplication of `A` is a morphism of right `A`-modules `A ⊗ A ⟶ A`, the left action
of `A` on the regular right module. -/
def rightRegularMulHom : A ⊙ₗ rightRegular A ⟶ rightRegular A :=
  Mod.Hom.mk' μ[A].mop (Quiver.Hom.unmop_inj (by
    rw [unmop_comp, Mod.rightModLeftAction_actionObj_smul, Category.assoc]
    exact (MonObj.mul_assoc A).symm))

/-- The underlying morphism of `Mod.rightRegularMulHom` is the multiplication of `A`. -/
@[simp]
theorem rightRegularMulHom_hom : (rightRegularMulHom A).hom.unmop = μ[A] := (rfl)

/-- The unit of `A` acts on the regular right module as the unitor. -/
@[reassoc (attr := simp)]
theorem actionHomLeft_rightRegularMulHom :
    η[A] ⊵ₗ rightRegular A ≫ rightRegularMulHom A = (λₗ (rightRegular A)).hom :=
  Mod.hom_ext _ _ (Quiver.Hom.unmop_inj (by simp))

/-- The multiplication of `A` acts on the regular right module as two successive actions. -/
@[reassoc (attr := simp)]
theorem mul_actionHomLeft_rightRegularMulHom :
    μ[A] ⊵ₗ rightRegular A ≫ rightRegularMulHom A =
      (αₗ A A (rightRegular A)).hom ≫ A ⊴ₗ rightRegularMulHom A ≫ rightRegularMulHom A :=
  Mod.hom_ext _ _ (Quiver.Hom.unmop_inj (by simp))

variable {A} (M : Mod Cᴹᵒᵖ (mop A))

/-- The action of `A` on a right `A`-module `M` is a morphism of right `A`-modules
`M ⊗ A ⟶ M`. -/
def rightSmulHom : unmop M.X ⊙ₗ rightRegular A ⟶ M :=
  Mod.Hom.mk' γ[mop A, M.X] (Quiver.Hom.unmop_inj (by
    have h := Mod.rightModLeftAction_actionObj_smul (unmop M.X) (rightRegular A)
    -- The action of `A` on `M ⊗ A` is `α ≫ M ◁ μ`, so this is the associativity of the action.
    have h' : (unmop M.X ⊙ₗ rightRegular A).mod.smul.unmop ≫ γ[mop A, M.X].unmop =
        γ[mop A, M.X].unmop ▷ A ≫ γ[mop A, M.X].unmop := by
      rw [h]
      exact (Category.assoc _ _ _).trans
        ((Iso.eq_inv_comp _).1 ((Bimod.ofRightMod (Mon.mk A)).obj M).right_assoc)
    exact h'))

/-- The underlying morphism of `Mod.rightSmulHom` is the action of `A` on `M`. -/
@[simp]
theorem rightSmulHom_hom : (rightSmulHom M).hom.unmop = γ[mop A, M.X].unmop := (rfl)

/-- The action of `A` on `M` is balanced: acting on `M ⊗ A` through either factor of the
action of `A` on `M ⊗ A ⊗ A` gives the same result. -/
@[reassoc]
theorem actionHomLeft_rightSmulHom :
    γ[mop A, M.X].unmop ⊵ₗ rightRegular A ≫ rightSmulHom M =
      (αₗ (unmop M.X) A (rightRegular A)).hom ≫
        unmop M.X ⊴ₗ rightRegularMulHom A ≫ rightSmulHom M :=
  Mod.hom_ext _ _ (Quiver.Hom.unmop_inj (by
    simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
      Mod.rightModLeftAction_actionHomRight_hom, Mod.rightModLeftAction_actionAssocIso_hom_hom,
      rightSmulHom_hom, rightRegularMulHom_hom]
    exact (Iso.eq_inv_comp _).1 ((Bimod.ofRightMod (Mon.mk A)).obj M).right_assoc |>.symm))

/-- The morphisms `Mod.rightSmulHom` are natural in the module. -/
@[reassoc]
theorem actionHomLeft_rightSmulHom_naturality {N : Mod Cᴹᵒᵖ (mop A)} (f : M ⟶ N) :
    f.hom.unmop ⊵ₗ rightRegular A ≫ rightSmulHom N = rightSmulHom M ≫ f :=
  Mod.hom_ext _ _ (Quiver.Hom.unmop_inj (by
    simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
      rightSmulHom_hom]
    exact (congrArg Quiver.Hom.unmop f.isModHom.smul_hom).symm))

/-- The action of `A` on `X ⊗ M` is the action on `M` after the associator. -/
theorem rightSmulHom_actionObj (X : C) :
    rightSmulHom (X ⊙ₗ M) = (αₗ X (unmop M.X) (rightRegular A)).hom ≫ X ⊴ₗ rightSmulHom M :=
  Mod.hom_ext _ _ (Quiver.Hom.unmop_inj (by
    simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomRight_hom,
      Mod.rightModLeftAction_actionAssocIso_hom_hom, rightSmulHom_hom]
    exact Mod.rightModLeftAction_actionObj_smul X M))

/-- The canonical presentation `M ⊗ A ⊗ A ⇉ M ⊗ A ⟶ M` of a right `A`-module `M` by free right
`A`-modules, as a cofork: the two parallel morphisms act on `M` and multiply in `A`, and the
projection is the action of `A` on `M`. It is a coequalizer
(`CategoryTheory.Mod.isColimitRightPresentationCofork`). -/
@[expose] noncomputable def rightPresentationCofork :
    Cofork (γ[mop A, M.X].unmop ⊵ₗ rightRegular A)
      ((αₗ (unmop M.X) A (rightRegular A)).hom ≫ unmop M.X ⊴ₗ rightRegularMulHom A) :=
  Cofork.ofπ (rightSmulHom M) (by rw [Category.assoc]; exact actionHomLeft_rightSmulHom M)

/-- The projection of the canonical presentation of `M` is the action of `A` on `M`. -/
@[simp]
theorem rightPresentationCofork_π : (rightPresentationCofork M).π = rightSmulHom M := (rfl)

/-- The canonical presentation of a right module is split in the underlying category, by the
units of `A`. -/
noncomputable def isSplitCoequalizerRightPresentation :
    IsSplitCoequalizer (γ[mop A, M.X].unmop ⊵ₗ rightRegular A).hom
      ((αₗ (unmop M.X) A (rightRegular A)).hom ≫ unmop M.X ⊴ₗ rightRegularMulHom A).hom
      (rightSmulHom M).hom where
  rightSection := ((ρ_ (unmop M.X)).inv ≫ unmop M.X ◁ η[A]).mop
  leftSection := ((ρ_ (unmop M.X ⊗ A)).inv ≫ (unmop M.X ⊗ A) ◁ η[A]).mop
  condition := by
    have := congrArg Mod.Hom.hom (actionHomLeft_rightSmulHom M)
    simp only [Mod.comp_hom'] at this
    exact this.trans (Category.assoc _ _ _).symm
  rightSection_π := Quiver.Hom.unmop_inj (by
    simp only [unmop_comp, Quiver.Hom.unmop_mop, rightSmulHom_hom, unmop_id, Category.assoc]
    exact (congrArg ((ρ_ _).inv ≫ ·) ((Bimod.ofRightMod (Mon.mk A)).obj M).actRight_one).trans
      (Iso.inv_hom_id _))
  leftSection_bottom := Quiver.Hom.unmop_inj (by
    simp only [Mod.comp_hom', unmop_comp, Quiver.Hom.unmop_mop, unmop_id,
      Mod.rightModLeftAction_actionHomRight_hom, Mod.rightModLeftAction_actionAssocIso_hom_hom,
      rightRegularMulHom_hom, Category.assoc]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_one]
    monoidal)
  leftSection_top := Quiver.Hom.unmop_inj (by
    simp only [unmop_comp, Quiver.Hom.unmop_mop, Mod.rightModLeftAction_actionHomLeft_hom,
      rightSmulHom_hom, Category.assoc]
    have key {X Y : C} (f : X ⟶ Y) :
        (ρ_ X).inv ≫ X ◁ η[A] ≫ f ▷ A = f ≫ (ρ_ Y).inv ≫ Y ◁ η[A] := by
      rw [whisker_exchange, ← rightUnitor_inv_naturality_assoc]
    exact key _)

/-- The canonical presentation `M ⊗ A ⊗ A ⇉ M ⊗ A ⟶ M` of a right `A`-module is a coequalizer of
right `A`-modules. -/
noncomputable def isColimitRightPresentationCofork : IsColimit (rightPresentationCofork M) :=
  Mod.isColimitOfForget _ (rightPresentationCofork M)
    ((isColimitMapCoconeCoforkEquiv (Mod.forget (mop A)) _).symm
      -- The same split coequalizer, with `Mod.forget` applied to its morphisms.
      (IsSplitCoequalizer.isCoequalizer
        { rightSection := (isSplitCoequalizerRightPresentation M).rightSection
          leftSection := (isSplitCoequalizerRightPresentation M).leftSection
          condition := by
            simpa only [Mod.forget_map] using (isSplitCoequalizerRightPresentation M).condition
          rightSection_π := by
            simpa only [Mod.forget_map] using (isSplitCoequalizerRightPresentation M).rightSection_π
          leftSection_bottom := by
            simpa only [Mod.forget_map] using
              (isSplitCoequalizerRightPresentation M).leftSection_bottom
          leftSection_top := by
            simpa only [Mod.forget_map] using
              (isSplitCoequalizerRightPresentation M).leftSection_top }))
    (fun hfg ↦ by
      have : IsSplitEpi (mop A ⊴ₗ (rightSmulHom M).hom) := IsSplitEpi.mk'
        ⟨mop A ⊴ₗ (isSplitCoequalizerRightPresentation M).rightSection, by
          rw [← MonoidalLeftAction.actionHomRight_comp,
            (isSplitCoequalizerRightPresentation M).rightSection_π,
            MonoidalLeftAction.actionHomRight_id]⟩
      exact (cancel_epi (mop A ⊴ₗ (rightSmulHom M).hom)).1 (hfg WalkingParallelPair.one))

end RightRegular

end CategoryTheory.Mod

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] Mod.rightModLeftAction

open Functor.LaxLeftLinear
open CategoryTheory.Mod (rightRegular rightRegularMulHom rightSmulHom)

section OfLeftLinear

variable {A B : Mon C} (F : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)) [F.LaxLeftLinear C]

/-- The left action of `A` on `F A`, for a lax left-linear functor `F` from right `A`-modules
to right `B`-modules: the lineator `A ⊗ F A ⟶ F (A ⊗ A)` followed by the image of the
multiplication of `A`. -/
noncomputable def mapActLeft : A.X ⊙ₗ F.obj (rightRegular A.X) ⟶ F.obj (rightRegular A.X) :=
  μₗ F A.X (rightRegular A.X) ≫ F.map (rightRegularMulHom A.X)

/-- The unit of `A` acts trivially on `F A`. -/
@[reassoc (attr := simp)]
theorem actionHomLeft_mapActLeft :
    η[A.X] ⊵ₗ F.obj (rightRegular A.X) ≫ mapActLeft F = (λₗ (F.obj (rightRegular A.X))).hom := by
  rw [mapActLeft, μₗ_naturality_left_assoc F, ← F.map_comp, Mod.actionHomLeft_rightRegularMulHom]
  exact (μₗ_unitality F _).symm

/-- The action of `A` on `F A` is associative. -/
@[reassoc (attr := simp)]
theorem mul_actionHomLeft_mapActLeft :
    μ[A.X] ⊵ₗ F.obj (rightRegular A.X) ≫ mapActLeft F =
      (αₗ A.X A.X (F.obj (rightRegular A.X))).hom ≫ A.X ⊴ₗ mapActLeft F ≫ mapActLeft F := by
  rw [mapActLeft, μₗ_naturality_left_assoc F, ← F.map_comp,
    Mod.mul_actionHomLeft_rightRegularMulHom, F.map_comp, F.map_comp, μₗ_associativity_assoc F,
    MonoidalLeftAction.actionHomRight_comp,
    Category.assoc, μₗ_naturality_right_assoc F]

/-- The `A`-`B`-bimodule `F A` of a lax left-linear functor `F` from right `A`-modules to right
`B`-modules: its value on the regular right module. The right action of `B` is that of the right
module `F A`, and `A` acts on the left through the lineator of `F` and the image under `F` of the
multiplication of `A`. -/
-- A reducible definition, so that the carrier of `F A` is that of the module `F A` up to
-- reducible unfolding, and morphisms into and out of the two compose without casts.
noncomputable abbrev ofLeftLinear : Bimod A B where
  X := unmop (F.obj (rightRegular A.X)).X
  actLeft := (mapActLeft F).hom.unmop
  one_actLeft := by
    have := congrArg (fun f ↦ f.hom.unmop) (actionHomLeft_mapActLeft F)
    simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
      Mod.rightModLeftAction_actionUnitIso_hom_hom] at this
    exact this
  left_assoc := by
    have := congrArg (fun f ↦ f.hom.unmop) (mul_actionHomLeft_mapActLeft F)
    simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
      Mod.rightModLeftAction_actionHomRight_hom,
      Mod.rightModLeftAction_actionAssocIso_hom_hom] at this
    exact this
  actRight := ((ofRightMod B).obj (F.obj (rightRegular A.X))).actRight
  actRight_one := ((ofRightMod B).obj (F.obj (rightRegular A.X))).actRight_one
  right_assoc := ((ofRightMod B).obj (F.obj (rightRegular A.X))).right_assoc
  middle_assoc := by
    have := congrArg Quiver.Hom.unmop (IsModHom.smul_hom (A := mop B.X) (f := (mapActLeft F).hom))
    rw [unmop_comp, Mod.rightModLeftAction_actionObj_smul, Category.assoc] at this
    exact this.symm

variable {F} {G : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)} [G.LaxLeftLinear C]

/-- The component at `A` of a left-linear natural transformation commutes with the actions of
`A` on `F A` and `G A`. -/
@[reassoc (attr := simp)]
theorem mapActLeft_app (τ : F ⟶ G) [NatTrans.IsLeftLinear τ C] :
    mapActLeft F ≫ τ.app (rightRegular A.X) =
      A.X ⊴ₗ τ.app (rightRegular A.X) ≫ mapActLeft G := by
  rw [mapActLeft, mapActLeft, Category.assoc, τ.naturality,
    NatTrans.IsLeftLinear.μₗ_comp_app_assoc]

/-- The morphism of bimodules `F A ⟶ G A` induced by a left-linear natural transformation
`τ : F ⟶ G`: its component at the regular right module. -/
@[expose] noncomputable def ofLeftLinearMap (τ : F ⟶ G) [NatTrans.IsLeftLinear τ C] :
    ofLeftLinear F ⟶ ofLeftLinear G where
  hom := (τ.app (rightRegular A.X)).hom.unmop
  left_act_hom := by
    have := congrArg (fun f ↦ f.hom.unmop) (mapActLeft_app τ)
    simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomRight_hom] at this
    exact this
  right_act_hom := ((ofRightMod B).map (τ.app (rightRegular A.X))).right_act_hom

/-- The underlying morphism of `Bimod.ofLeftLinearMap τ` is the component of `τ` at `A`. -/
@[simp]
theorem ofLeftLinearMap_hom (τ : F ⟶ G) [NatTrans.IsLeftLinear τ C] :
    (ofLeftLinearMap τ).hom = (τ.app (rightRegular A.X)).hom.unmop := (rfl)

/-- `Bimod.ofLeftLinearMap` preserves identities. -/
@[simp]
theorem ofLeftLinearMap_id : ofLeftLinearMap (𝟙 F) = 𝟙 (ofLeftLinear F) :=
  Bimod.hom_ext _ _ (rfl)

/-- `Bimod.ofLeftLinearMap` preserves composition. -/
theorem ofLeftLinearMap_comp {H : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)} [H.LaxLeftLinear C]
    (τ : F ⟶ G) (τ' : G ⟶ H) [NatTrans.IsLeftLinear τ C] [NatTrans.IsLeftLinear τ' C] :
    ofLeftLinearMap (τ ≫ τ') = ofLeftLinearMap τ ≫ ofLeftLinearMap τ' :=
  Bimod.hom_ext _ _ (rfl)

end OfLeftLinear

section Counit

variable {A B : Mon C} (F : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)) [F.LaxLeftLinear C]

/-- The comparison `M ⊗ F A ⟶ F M` for a lax left-linear functor `F` and a right `A`-module `M`:
the lineator `M ⊗ F A ⟶ F (M ⊗ A)` followed by the image of the action of `A` on `M`. -/
noncomputable def evalSmul (M : Mod Cᴹᵒᵖ (mop A.X)) :
    unmop M.X ⊙ₗ F.obj (rightRegular A.X) ⟶ F.obj M :=
  μₗ F (unmop M.X) (rightRegular A.X) ≫ F.map (rightSmulHom M)

/-- The comparison `M ⊗ F A ⟶ F M` is balanced over `A`. -/
@[reassoc]
theorem actionHomLeft_evalSmul (M : Mod Cᴹᵒᵖ (mop A.X)) :
    γ[mop A.X, M.X].unmop ⊵ₗ F.obj (rightRegular A.X) ≫ evalSmul F M =
      (αₗ (unmop M.X) A.X (F.obj (rightRegular A.X))).hom ≫
        unmop M.X ⊴ₗ mapActLeft F ≫ evalSmul F M := by
  rw [evalSmul, mapActLeft, μₗ_naturality_left_assoc F, ← F.map_comp,
    Mod.actionHomLeft_rightSmulHom,
    MonoidalLeftAction.actionHomRight_comp_assoc, μₗ_naturality_right_assoc F,
    ← μₗ_associativity_assoc F, F.map_comp, F.map_comp]
  -- The source `M ⊗ A` of the action of `A` on `M` is written in two ways.
  rfl

/-- The comparison `M ⊗ F A ⟶ F M` is natural in `M`. -/
@[reassoc]
theorem evalSmul_naturality {M N : Mod Cᴹᵒᵖ (mop A.X)} (f : M ⟶ N) :
    f.hom.unmop ⊵ₗ F.obj (rightRegular A.X) ≫ evalSmul F N = evalSmul F M ≫ F.map f := by
  rw [evalSmul, evalSmul, μₗ_naturality_left_assoc F, ← F.map_comp,
    Mod.actionHomLeft_rightSmulHom_naturality, F.map_comp, Category.assoc]

/-- The comparison `M ⊗ F A ⟶ F M` is compatible with the action of `C`. -/
theorem evalSmul_actionObj (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    evalSmul F (X ⊙ₗ M) = (αₗ X (unmop M.X) (F.obj (rightRegular A.X))).hom ≫
      X ⊴ₗ evalSmul F M ≫ μₗ F X M := by
  rw [evalSmul, evalSmul, Mod.rightSmulHom_actionObj, F.map_comp,
    MonoidalLeftAction.actionHomRight_comp_assoc, μₗ_naturality_right F,
    ← μₗ_associativity_assoc F]
  -- The underlying object of `X ⊙ₗ M` is `X ⊗ M` by definition.
  rfl

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The underlying morphism `M ⊗_A F A ⟶ F M` of the comparison, induced by the balanced morphism
`Bimod.evalSmul`. -/
private noncomputable def counitHom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    unmop ((rightModTensor (ofLeftLinear F)).obj M).X ⟶ unmop (F.obj M).X :=
  rightModTensorDesc (ofLeftLinear F) (evalSmul F M).hom.unmop (by
    have := congrArg (fun f ↦ f.hom.unmop) (actionHomLeft_evalSmul F M)
    simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
      Mod.rightModLeftAction_actionHomRight_hom, Mod.rightModLeftAction_actionAssocIso_hom_hom]
      at this
    exact this)

@[reassoc]
private theorem rightModTensorπ_counitHom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ (ofLeftLinear F) M ≫ counitHom F M = (evalSmul F M).hom.unmop :=
  rightModTensorπ_rightModTensorDesc _ _ _

private theorem counitHom_smul (M : Mod Cᴹᵒᵖ (mop A.X)) :
    γ[mop B.X, ((rightModTensor (ofLeftLinear F)).obj M).X].unmop ≫ counitHom F M =
      counitHom F M ▷ B.X ≫ γ[mop B.X, (F.obj M).X].unmop := by
  rw [← cancel_epi (rightModTensorπ (ofLeftLinear F) M ▷ B.X),
    rightModTensorπ_whiskerRight_smul_assoc, rightModTensorπ_counitHom, ← comp_whiskerRight_assoc,
    rightModTensorπ_counitHom]
  have := congrArg Quiver.Hom.unmop (IsModHom.smul_hom (A := mop B.X) (f := (evalSmul F M).hom))
  rw [unmop_comp, Mod.rightModLeftAction_actionObj_smul, Category.assoc] at this
  exact this

/-- The comparison `M ⊗_A F A ⟶ F M` between the relative tensor product with the bimodule
`F A` and a lax left-linear functor `F`, induced by the lineators of `F` and the actions of `A`
on right modules. It is natural in `M` and left-linear
(`Bimod.isLeftLinear_rightModTensorOfLeftLinear`). -/
noncomputable def rightModTensorOfLeftLinear : rightModTensor (ofLeftLinear F) ⟶ F where
  app M := Mod.Hom.mk' (counitHom F M).mop (Quiver.Hom.unmop_inj (counitHom_smul F M))
  naturality M N f := by
    apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    apply rightModTensor_hom_ext
    simp only [Mod.comp_hom', unmop_comp, Mod.Hom.mk'_hom, Quiver.Hom.unmop_mop]
    rw [rightModTensorπ_map_hom_assoc, rightModTensorπ_counitHom, rightModTensorπ_counitHom_assoc]
    have := congrArg (fun f ↦ f.hom.unmop) (evalSmul_naturality F f)
    simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom] at this
    exact this

/-- On representatives, the comparison `M ⊗_A F A ⟶ F M` is `Bimod.evalSmul`. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_rightModTensorOfLeftLinear_app_hom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ (ofLeftLinear F) M ≫ ((rightModTensorOfLeftLinear F).app M).hom.unmop =
      (evalSmul F M).hom.unmop :=
  rightModTensorπ_counitHom F M

attribute [local instance] rightModTensorLaxLeftLinear

/-- The comparison `M ⊗_A F A ⟶ F M` is left-linear. -/
theorem isLeftLinear_rightModTensorOfLeftLinear :
    NatTrans.IsLeftLinear (rightModTensorOfLeftLinear F) C := by
  refine ⟨fun X M ↦ ?_⟩
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_whiskerLeft_hom_ext
  have := congrArg (fun f ↦ f.hom.unmop) (evalSmul_actionObj F X M)
  simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomRight_hom,
    Mod.rightModLeftAction_actionAssocIso_hom_hom] at this
  simp only [rightModTensorLaxLeftLinear_μₗ, Mod.comp_hom', unmop_comp,
    Mod.rightModLeftAction_actionHomRight_hom]
  rw [whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom_assoc,
    rightModTensorπ_rightModTensorOfLeftLinear_app_hom, ← whiskerLeft_comp_assoc,
    rightModTensorπ_rightModTensorOfLeftLinear_app_hom, this]
  exact Iso.inv_hom_id_assoc _ _

variable {F} {G : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)} [G.LaxLeftLinear C]

/-- The comparison `M ⊗_A F A ⟶ F M` is natural in the lax left-linear functor `F`. -/
@[reassoc]
theorem rightModTensorMap_rightModTensorOfLeftLinear (τ : F ⟶ G) [NatTrans.IsLeftLinear τ C] :
    rightModTensorMap (ofLeftLinearMap τ) ≫ rightModTensorOfLeftLinear G =
      rightModTensorOfLeftLinear F ≫ τ := by
  ext M : 2
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_hom_ext
  simp only [NatTrans.comp_app, Mod.comp_hom', unmop_comp]
  rw [rightModTensorπ_rightModTensorMap_app_hom_assoc,
    rightModTensorπ_rightModTensorOfLeftLinear_app_hom,
    rightModTensorπ_rightModTensorOfLeftLinear_app_hom_assoc]
  have : unmop M.X ⊴ₗ τ.app (rightRegular A.X) ≫ evalSmul G M = evalSmul F M ≫ τ.app M := by
    rw [evalSmul, evalSmul, Category.assoc, τ.naturality,
      NatTrans.IsLeftLinear.μₗ_comp_app_assoc]
  have := congrArg (fun f ↦ f.hom.unmop) this
  simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomRight_hom] at this
  exact this

end Counit

section Reconstruction

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A B : Mon C}
  (F : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)) [F.LeftLinear C]

open Functor.OplaxLeftLinear Functor.LeftLinear

/-- The quotient map `M ⊗ F A ⟶ M ⊗_A F A`, a morphism of right `B`-modules. -/
private noncomputable def quotientHom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    unmop M.X ⊙ₗ F.obj (rightRegular A.X) ⟶ (rightModTensor (ofLeftLinear F)).obj M :=
  Mod.Hom.mk' (rightModTensorπ (ofLeftLinear F) M).mop (Quiver.Hom.unmop_inj (by
    rw [unmop_comp, Mod.rightModLeftAction_actionObj_smul, Category.assoc]
    exact (rightModTensorπ_whiskerRight_smul (ofLeftLinear F) M).symm))

private theorem quotientHom_hom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    (quotientHom F M).hom.unmop = rightModTensorπ (ofLeftLinear F) M :=
  (rfl)

/-- The quotient map `M ⊗ F A ⟶ M ⊗_A F A` is balanced over `A`. -/
private theorem actionHomLeft_quotientHom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    γ[mop A.X, M.X].unmop ⊵ₗ F.obj (rightRegular A.X) ≫ quotientHom F M =
      (αₗ (unmop M.X) A.X (F.obj (rightRegular A.X))).hom ≫
        unmop M.X ⊴ₗ mapActLeft F ≫ quotientHom F M := by
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
    Mod.rightModLeftAction_actionHomRight_hom, Mod.rightModLeftAction_actionAssocIso_hom_hom,
    quotientHom_hom]
  exact rightModTensorπ_condition (ofLeftLinear F) M

/-- The quotient map `M ⊗ F A ⟶ M ⊗_A F A` followed by the comparison is `Bimod.evalSmul`. -/
private theorem quotientHom_rightModTensorOfLeftLinear_app (M : Mod Cᴹᵒᵖ (mop A.X)) :
    quotientHom F M ≫ (rightModTensorOfLeftLinear F).app M = evalSmul F M := by
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  rw [Mod.comp_hom', unmop_comp, quotientHom_hom,
    rightModTensorπ_rightModTensorOfLeftLinear_app_hom]

/-- The image under `F` of the presentation of `M`, read through the lineators of `F`, is the pair
of morphisms `M ⊗ A ⊗ F A ⇉ M ⊗ F A` that the quotient map onto `M ⊗_A F A` identifies. -/
private theorem map_presentation_δₗ_quotientHom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    F.map (γ[mop A.X, M.X].unmop ⊵ₗ rightRegular A.X) ≫
        δₗ F (unmop M.X) (rightRegular A.X) ≫ quotientHom F M =
      F.map ((αₗ (unmop M.X) A.X (rightRegular A.X)).hom ≫ unmop M.X ⊴ₗ rightRegularMulHom A.X) ≫
        δₗ F (unmop M.X) (rightRegular A.X) ≫ quotientHom F M := by
  rw [← cancel_epi (μₗ F (unmop M.X ⊗ A.X) (rightRegular A.X)),
    ← Functor.LaxLeftLinear.μₗ_naturality_left_assoc F, μₗ_comp_δₗ_assoc,
    actionHomLeft_quotientHom, F.map_comp, Category.assoc,
    Functor.LaxLeftLinear.μₗ_associativity_assoc F,
    ← Functor.LaxLeftLinear.μₗ_naturality_right_assoc F, μₗ_comp_δₗ_assoc, mapActLeft,
    MonoidalLeftAction.actionHomRight_comp_assoc]

/-- A left-linear functor preserving coequalizers carries the canonical presentation of `M` to a
coequalizer. -/
private noncomputable def isColimitMapPresentationCofork
    [PreservesColimitsOfShape WalkingParallelPair F] (M : Mod Cᴹᵒᵖ (mop A.X)) :
    IsColimit (Cofork.ofπ (F.map (rightSmulHom M)) (by
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map ((Mod.actionHomLeft_rightSmulHom M).trans (Category.assoc _ _ _).symm)) :
      Cofork (F.map (γ[mop A.X, M.X].unmop ⊵ₗ rightRegular A.X))
        (F.map ((αₗ (unmop M.X) A.X (rightRegular A.X)).hom ≫
          unmop M.X ⊴ₗ rightRegularMulHom A.X))) :=
  isColimitMapCoconeCoforkEquiv F _
    (isColimitOfPreserves F (Mod.isColimitRightPresentationCofork M))

/-- For a left-linear functor `F` preserving coequalizers, the comparison
`M ⊗_A F A ⟶ F M` is an isomorphism. -/
instance isIso_rightModTensorOfLeftLinear_app [PreservesColimitsOfShape WalkingParallelPair F]
    (M : Mod Cᴹᵒᵖ (mop A.X)) : IsIso ((rightModTensorOfLeftLinear F).app M) := by
  let hc := isColimitMapPresentationCofork F M
  let inv := Cofork.IsColimit.desc hc _ (map_presentation_δₗ_quotientHom F M)
  have hinv : F.map (rightSmulHom M) ≫ inv =
      δₗ F (unmop M.X) (rightRegular A.X) ≫ quotientHom F M :=
    Cofork.IsColimit.π_desc hc
  refine ⟨inv, ?_, Cofork.IsColimit.hom_ext hc ?_⟩
  · apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    apply rightModTensor_hom_ext
    have : evalSmul F M ≫ inv = quotientHom F M := by
      rw [evalSmul, Category.assoc, hinv, μₗ_comp_δₗ_assoc]
    have := congrArg (fun f ↦ f.hom.unmop) this
    simp only [Mod.comp_hom', unmop_comp, quotientHom_hom] at this
    simp only [Mod.comp_hom', unmop_comp, Mod.id_hom', unmop_id, Category.comp_id]
    rw [rightModTensorπ_rightModTensorOfLeftLinear_app_hom_assoc, this]
  · rw [Cofork.π_ofπ, reassoc_of% hinv, quotientHom_rightModTensorOfLeftLinear_app, evalSmul,
      δₗ_comp_μₗ_assoc]
    exact (Category.comp_id _).symm

/-- For a left-linear functor `F` preserving coequalizers, the comparison
`- ⊗_A F A ⟶ F` is an isomorphism. -/
instance isIso_rightModTensorOfLeftLinear [PreservesColimitsOfShape WalkingParallelPair F] :
    IsIso (rightModTensorOfLeftLinear F) :=
  NatIso.isIso_of_isIso_app _

/-- The Eilenberg–Watts isomorphism: a left-linear functor `F` from right `A`-modules to right
`B`-modules which preserves coequalizers is the relative tensor product `- ⊗_A F A` with the
`A`-`B`-bimodule `F A`. -/
noncomputable def rightModTensorOfLeftLinearIso [PreservesColimitsOfShape WalkingParallelPair F] :
    rightModTensor (ofLeftLinear F) ≅ F :=
  asIso (rightModTensorOfLeftLinear F)

/-- The Eilenberg-Watts isomorphism is the comparison `M ⊗_A F A ⟶ F M`. -/
@[simp]
theorem rightModTensorOfLeftLinearIso_hom [PreservesColimitsOfShape WalkingParallelPair F] :
    (rightModTensorOfLeftLinearIso F).hom = rightModTensorOfLeftLinear F :=
  (rfl)

end Reconstruction

section Unit

section

variable {A B : Mon C} (V : Bimod A B)

/-- If `p : A ⊗ V ⟶ Z` is balanced, then `p` is recovered from the action of `A` on `V`
through the unit of `A`. -/
private theorem actLeft_unit_balanced {Z : C} (p : A.X ⊗ V.X ⟶ Z)
    (hp : μ[A.X] ▷ V.X ≫ p = (α_ A.X A.X V.X).hom ≫ A.X ◁ V.actLeft ≫ p) :
    V.actLeft ≫ (λ_ V.X).inv ≫ η[A.X] ▷ V.X ≫ p = p := by
  have hp' : A.X ◁ V.actLeft ≫ p = (α_ A.X A.X V.X).inv ≫ μ[A.X] ▷ V.X ≫ p := by
    rw [hp, Iso.inv_hom_id_assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, hp',
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, MonObj.one_mul]
  simp

end

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A B : Mon C} (V : Bimod A B)

attribute [local instance] rightModTensorLaxLeftLinear

/-- The morphism `A ⊗_A V ⟶ V` induced by the left action of `A` on `V`. -/
private noncomputable def unitHom : unmop ((rightModTensor V).obj (rightRegular A.X)).X ⟶ V.X :=
  rightModTensorDesc V V.actLeft V.left_assoc

@[reassoc]
private theorem rightModTensorπ_unitHom :
    rightModTensorπ V (rightRegular A.X) ≫ unitHom V = V.actLeft :=
  rightModTensorπ_rightModTensorDesc _ _ _

/-- The morphism `V ⟶ A ⊗_A V` induced by the unit of `A`. -/
private noncomputable def unitInv : V.X ⟶ unmop ((rightModTensor V).obj (rightRegular A.X)).X :=
  (λ_ V.X).inv ≫ η[A.X] ▷ V.X ≫ rightModTensorπ V (rightRegular A.X)

private theorem unitHom_unitInv : unitHom V ≫ unitInv V = 𝟙 _ := by
  apply rightModTensor_hom_ext
  rw [rightModTensorπ_unitHom_assoc, Category.comp_id]
  exact actLeft_unit_balanced V _ (rightModTensorπ_condition V (rightRegular A.X))

private theorem unitInv_unitHom : unitInv V ≫ unitHom V = 𝟙 _ := by
  simp only [unitInv, Category.assoc]
  rw [rightModTensorπ_unitHom, one_actLeft, Iso.inv_hom_id]

private theorem unitHom_actLeft :
    (ofLeftLinear (rightModTensor V)).actLeft ≫ unitHom V = A.X ◁ unitHom V ≫ V.actLeft := by
  apply rightModTensor_whiskerLeft_hom_ext
  simp only [mapActLeft, Mod.comp_hom', unmop_comp,
    rightModTensorLaxLeftLinear_μₗ, Category.assoc]
  rw [whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom_assoc,
    rightModTensorπ_map_hom_assoc, Mod.rightRegularMulHom_hom, rightModTensorπ_unitHom,
    ← whiskerLeft_comp_assoc,
    rightModTensorπ_unitHom, V.left_assoc, Iso.inv_hom_id_assoc]

private theorem unitHom_actRight :
    (ofLeftLinear (rightModTensor V)).actRight ≫ unitHom V = unitHom V ▷ B.X ≫ V.actRight := by
  rw [← cancel_epi (rightModTensorπ V (rightRegular A.X) ▷ B.X),
    rightModTensorπ_whiskerRight_smul_assoc, rightModTensorπ_unitHom, ← comp_whiskerRight_assoc,
    rightModTensorπ_unitHom, V.middle_assoc]

/-- The bimodule `A ⊗_A V` of the functor `- ⊗_A V` is `V`, by the isomorphism induced by the left
action of `A` on `V`. -/
noncomputable def ofLeftLinearRightModTensorIso : ofLeftLinear (rightModTensor V) ≅ V :=
  isoOfIso ⟨unitHom V, unitInv V, unitHom_unitInv V, unitInv_unitHom V⟩ (unitHom_actLeft V)
    (unitHom_actRight V)

/-- On representatives, `A ⊗_A V ≅ V` is the left action of `A` on `V`. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_ofLeftLinearRightModTensorIso_hom_hom :
    rightModTensorπ V (rightRegular A.X) ≫ (ofLeftLinearRightModTensorIso V).hom.hom =
      V.actLeft :=
  rightModTensorπ_unitHom V

/-- The inverse of `A ⊗_A V ≅ V` is induced by the unit of `A`. -/
@[simp]
theorem ofLeftLinearRightModTensorIso_inv_hom :
    (ofLeftLinearRightModTensorIso V).inv.hom =
      (λ_ V.X).inv ≫ η[A.X] ▷ V.X ≫ rightModTensorπ V (rightRegular A.X) :=
  (rfl)

attribute [local instance] isLeftLinear_rightModTensorMap

/-- The isomorphism `A ⊗_A V ≅ V` is natural in `V`. -/
@[reassoc]
theorem ofLeftLinearMap_rightModTensorMap_ofLeftLinearRightModTensorIso_hom {W : Bimod A B}
    (g : V ⟶ W) :
    ofLeftLinearMap (rightModTensorMap g) ≫ (ofLeftLinearRightModTensorIso W).hom =
      (ofLeftLinearRightModTensorIso V).hom ≫ g := by
  apply Bimod.hom_ext
  apply rightModTensor_hom_ext
  simp only [comp_hom', ofLeftLinearMap_hom]
  rw [rightModTensorπ_rightModTensorMap_app_hom_assoc,
    rightModTensorπ_ofLeftLinearRightModTensorIso_hom_hom,
    rightModTensorπ_ofLeftLinearRightModTensorIso_hom_hom_assoc, g.left_act_hom]

/-- For the functor `- ⊗_A V`, the comparison `M ⊗_A (A ⊗_A V) ⟶ M ⊗_A V` is induced by the
isomorphism `A ⊗_A V ≅ V`. -/
theorem rightModTensorOfLeftLinear_rightModTensor :
    rightModTensorOfLeftLinear (rightModTensor V) =
      rightModTensorMap (ofLeftLinearRightModTensorIso V).hom := by
  ext M : 2
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_hom_ext
  rw [← cancel_epi (unmop M.X ◁ rightModTensorπ V (rightRegular A.X))]
  rw [rightModTensorπ_rightModTensorOfLeftLinear_app_hom,
    rightModTensorπ_rightModTensorMap_app_hom, ← whiskerLeft_comp_assoc,
    rightModTensorπ_ofLeftLinearRightModTensorIso_hom_hom]
  simp only [evalSmul, Mod.comp_hom', unmop_comp, rightModTensorLaxLeftLinear_μₗ]
  rw [whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom_assoc,
    rightModTensorπ_map_hom, Mod.rightSmulHom_hom, rightModTensorπ_condition, Iso.inv_hom_id_assoc]

/-- For the functor `- ⊗_A V`, the comparison `M ⊗_A (A ⊗_A V) ⟶ M ⊗_A V` is an isomorphism. -/
instance isIso_rightModTensorOfLeftLinear_rightModTensor :
    IsIso (rightModTensorOfLeftLinear (rightModTensor V)) := by
  rw [rightModTensorOfLeftLinear_rightModTensor]
  infer_instance

end Unit

section FullyFaithful

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A B : Mon C} {V W : Bimod A B}

attribute [local instance] rightModTensorLaxLeftLinear isLeftLinear_rightModTensorMap

/-- The functor `V ↦ - ⊗_A V` from `A`-`B`-bimodules to left-linear functors from right
`A`-modules to right `B`-modules is fully faithful: the left-linear natural transformations
`- ⊗_A V ⟶ - ⊗_A W` are exactly the transformations `- ⊗_A g` induced by the morphisms of bimodules
`g : V ⟶ W`. The inverse evaluates a transformation at the regular right module `A`, using
`A ⊗_A V ≅ V`. -/
noncomputable def rightModTensorHomEquiv :
    (V ⟶ W) ≃ {τ : rightModTensor V ⟶ rightModTensor W // NatTrans.IsLeftLinear τ C} where
  toFun g := ⟨rightModTensorMap g, inferInstance⟩
  invFun τ :=
    haveI := τ.property
    (ofLeftLinearRightModTensorIso V).inv ≫ ofLeftLinearMap τ.val ≫
      (ofLeftLinearRightModTensorIso W).hom
  left_inv g := by
    dsimp only
    rw [ofLeftLinearMap_rightModTensorMap_ofLeftLinearRightModTensorIso_hom, Iso.inv_hom_id_assoc]
  right_inv τ := by
    obtain ⟨τ, hτ⟩ := τ
    apply Subtype.ext
    -- Compose with `A ⊗_A V ≅ V` on both sides and use the naturality of the comparison
    -- `M ⊗_A F A ⟶ F M` in `F`, which for `F = - ⊗_A V` is induced by `A ⊗_A V ≅ V`.
    calc rightModTensorMap ((ofLeftLinearRightModTensorIso V).inv ≫ ofLeftLinearMap τ ≫
          (ofLeftLinearRightModTensorIso W).hom)
        _ = rightModTensorMap (ofLeftLinearRightModTensorIso V).inv ≫
            rightModTensorMap (ofLeftLinearMap τ) ≫
              rightModTensorMap (ofLeftLinearRightModTensorIso W).hom := by
          simp only [rightModTensorMap, Functor.map_comp]
        _ = rightModTensorMap (ofLeftLinearRightModTensorIso V).inv ≫
            rightModTensorMap (ofLeftLinearRightModTensorIso V).hom ≫ τ := by
          rw [← rightModTensorOfLeftLinear_rightModTensor,
            rightModTensorMap_rightModTensorOfLeftLinear τ,
            rightModTensorOfLeftLinear_rightModTensor]
        _ = τ := by
          simp only [rightModTensorMap, ← Functor.map_comp_assoc, Iso.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.id_comp]

/-- `Bimod.rightModTensorHomEquiv` sends `g` to `- ⊗_A g`. -/
@[simp]
theorem rightModTensorHomEquiv_apply_coe (g : V ⟶ W) :
    (rightModTensorHomEquiv g : rightModTensor V ⟶ rightModTensor W) = rightModTensorMap g :=
  (rfl)

/-- The inverse of `Bimod.rightModTensorHomEquiv` evaluates at the regular right module `A`. -/
theorem rightModTensorHomEquiv_symm_apply
    (τ : {τ : rightModTensor V ⟶ rightModTensor W // NatTrans.IsLeftLinear τ C}) :
    haveI := τ.property
    rightModTensorHomEquiv.symm τ = (ofLeftLinearRightModTensorIso V).inv ≫ ofLeftLinearMap τ.val ≫
      (ofLeftLinearRightModTensorIso W).hom :=
  (rfl)

/-- Every left-linear natural transformation `- ⊗_A V ⟶ - ⊗_A W` is induced by a morphism of
bimodules. -/
theorem exists_rightModTensorMap_eq (τ : rightModTensor V ⟶ rightModTensor W)
    [NatTrans.IsLeftLinear τ C] : ∃ g : V ⟶ W, rightModTensorMap g = τ :=
  ⟨rightModTensorHomEquiv.symm ⟨τ, inferInstance⟩,
    congrArg Subtype.val (rightModTensorHomEquiv.apply_symm_apply ⟨τ, inferInstance⟩)⟩

/-- Morphisms of bimodules inducing the same transformation `- ⊗_A V ⟶ - ⊗_A W` are equal. -/
theorem rightModTensorMap_injective :
    Function.Injective (rightModTensorMap : (V ⟶ W) → (rightModTensor V ⟶ rightModTensor W)) :=
  fun _ _ h ↦ rightModTensorHomEquiv.injective (Subtype.ext h)

end FullyFaithful

end Bimod
