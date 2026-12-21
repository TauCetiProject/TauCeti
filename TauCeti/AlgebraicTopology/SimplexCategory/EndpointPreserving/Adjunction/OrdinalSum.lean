/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.OrdinalSum

/-!
# Adjoining a bottom vertex as ordinal sum

The monad of the bottom-vertex adjunction is ordinal sum with a singleton on
its left. This identifies its action on all monotone maps, including maps from
the empty ordinal, with Mathlib's ordinal-sum tensor product.

Adjoining a bottom vertex also intertwines left ordinal sum with right ordinal
sum on bottom-preserving ordinals. These are equalities of functors, so they
control the action on arbitrary maps as well as the cardinalities of objects.

The tensor product used here is Robin Carlier's monoidal structure on the
augmented simplex category.
-/

public section

open CategoryTheory MonoidalCategory Simplicial

namespace AugmentedSimplexCategory

open TauCeti.AugmentedSimplexCategory TauCeti.SimplexCategory

private theorem adjoinBot_forgetBot_obj_eq_tensor (X : AugmentedSimplexCategory) :
    (adjoinBot ⋙ forgetBot).obj X = ofCard 1 ⊗ X := by
  cases X with
  | star => rfl
  | of X =>
    exact congrArg WithInitial.of
      (congrArg SimplexCategory.mk (by omega : X.len + 1 = 0 + X.len + 1))

private theorem adjoinBot_forgetBot_naturality_of (X Y : SimplexCategory)
    (f : WithInitial.of X ⟶ WithInitial.of Y) :
    (adjoinBot ⋙ forgetBot).map f ≫ eqToHom (adjoinBot_forgetBot_obj_eq_tensor _) =
      eqToHom (adjoinBot_forgetBot_obj_eq_tensor _) ≫ (tensorLeft (ofCard 1)).map f := by
  apply _root_.AugmentedSimplexCategory.hom_ext
  apply OrderHom.ext
  funext i
  simp only [toOrderHom_comp, OrderHom.comp_coe, Function.comp_apply, toOrderHom_eqToHom]
  rw [Functor.comp_map, forgetBot_map_toOrderHom]
  let idx := Fin.cast (congrArg card (adjoinBot_forgetBot_obj_eq_tensor (.of X))) i
  have htensor : toOrderHom ((tensorLeft (ofCard 1)).map f) idx =
      (tensorHomOf (𝟙 ⦋0⦌) (WithInitial.down f)).toOrderHom idx :=
    congrArg (fun g ↦ g idx) (toOrderHom_of (x := tensorObjOf ⦋0⦌ X) (y := tensorObjOf ⦋0⦌ Y)
      ((tensorLeft (ofCard 1)).map f))
  refine (htensor.trans ?_).symm
  apply Fin.ext
  have hlen : ⦋0⦌.len + 1 + (X.len + 1) = (ofCard 1 ⊗ .of X).card := by
    rw [← adjoinBot_forgetBot_obj_eq_tensor (.of X)]
    simp only [Functor.comp_obj, adjoinBot_obj, forgetBot_obj, card_of]; omega
  let evalVal := fun k ↦ ((tensorHomOf (𝟙 ⦋0⦌) (WithInitial.down f)).toOrderHom k).val
  induction i using Fin.cases with
  | zero =>
    have h0 := congrArg Fin.val (tensorHomOf_apply_castAdd (𝟙 ⦋0⦌) (WithInitial.down f) (0 : Fin 1))
    have hc : idx = (Fin.castAdd (X.len + 1) (0 : Fin 1)).cast hlen := Fin.ext rfl
    have hz : ((adjoinBot.map f).hom.toOrderHom 0).val = 0 :=
      congrArg Fin.val (BotPreserving.hom_toOrderHom_zero (adjoinBot.map f))
    exact (congrArg evalVal hc).trans (h0.trans (by
      simp only [Fin.val_cast, Fin.val_castAdd, SimplexCategory.id_toOrderHom, OrderHom.id_coe,
        id_eq, Fin.val_zero]; exact hz.symm))
  | succ i =>
    have h1 := congrArg Fin.val (tensorHomOf_apply_natAdd (𝟙 ⦋0⦌) (WithInitial.down f) i)
    have hc : idx = (Fin.natAdd (⦋0⦌.len + 1) i).cast hlen := Fin.ext (Nat.add_comm i.val 1)
    have hs := congrArg Fin.val (adjoinBot_map_succ f i)
    have hf : ((WithInitial.down f).toOrderHom i).val = (toOrderHom f i).val :=
      congrArg (fun g ↦ (g i).val) (toOrderHom_of f).symm
    exact (congrArg evalVal hc).trans (h1.trans (by
      simp only [Fin.val_cast, Fin.val_natAdd, SimplexCategory.len_mk, hf]
      exact (Nat.add_comm 1 _).trans hs.symm))

end AugmentedSimplexCategory

namespace TauCeti.AugmentedSimplexCategory

open _root_.AugmentedSimplexCategory TauCeti.SimplexCategory

/-- Freely adjoining a bottom vertex, then forgetting bottom preservation, is
ordinal sum with a singleton on the left, as an equality of functors. -/
theorem adjoinBot_forgetBot_eq_tensorLeft :
    adjoinBot ⋙ forgetBot = tensorLeft (ofCard 1) := by
  let e : adjoinBot ⋙ forgetBot ≅ tensorLeft (ofCard 1) :=
    NatIso.ofComponents (fun X ↦ eqToIso (adjoinBot_forgetBot_obj_eq_tensor X)) (by
      intro X Y f
      dsimp only [eqToIso]
      cases X with
      | star =>
        apply _root_.AugmentedSimplexCategory.hom_ext
        apply OrderHom.ext
        funext i
        simp only [toOrderHom_comp, OrderHom.comp_coe, Function.comp_apply, toOrderHom_eqToHom]
        cases Y with
        | star =>
          exact Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans
            (Nat.lt_one_iff.mp (Fin.isLt _)).symm)
        | of Y =>
          rw [Functor.comp_map, forgetBot_map_toOrderHom]
          have htensor : toOrderHom ((tensorLeft (ofCard 1)).map f)
              (Fin.cast (congrArg card (adjoinBot_forgetBot_obj_eq_tensor .star)) i) =
              ((𝟙 ⦋0⦌) ≫ inl' ⦋0⦌ Y).toOrderHom
                (Fin.cast (congrArg card (adjoinBot_forgetBot_obj_eq_tensor .star)) i) :=
            congrArg
              (fun g ↦ g (Fin.cast (congrArg card (adjoinBot_forgetBot_obj_eq_tensor .star)) i))
              (toOrderHom_of (x := ⦋0⦌) (y := tensorObjOf ⦋0⦌ Y)
                ((tensorLeft (ofCard 1)).map f))
          rw [htensor]
          fin_cases i
          apply Fin.ext
          have hz : ((adjoinBot.map f).hom.toOrderHom 0).val = 0 :=
            congrArg Fin.val (BotPreserving.hom_toOrderHom_zero (adjoinBot.map f))
          simp only [Fin.val_cast, Category.id_comp, inl'_eval, Fin.val_castAdd]
          exact hz
      | of X =>
        cases Y with
        | star => exact PEmpty.elim f
        | of Y => exact adjoinBot_forgetBot_naturality_of X Y f)
  -- Each component was chosen to be the equality isomorphism itself.
  exact Functor.ext_of_iso e adjoinBot_forgetBot_obj_eq_tensor (fun _ ↦ rfl)

end TauCeti.AugmentedSimplexCategory

namespace TauCeti.SimplexCategory.BotPreserving

open _root_.AugmentedSimplexCategory TauCeti.AugmentedSimplexCategory
open _root_.SimplexCategory

/-- Forgetting bottom preservation identifies right ordinal sum with left
tensoring by the underlying nonempty ordinal. -/
theorem ordinalSum_comp_forgetBot (X : BotPreserving) :
    ((Functor.const AugmentedSimplexCategory).obj X).prod' (𝟭 _) ⋙
      ordinalSum ⋙ forgetBot = tensorLeft (forgetBot.obj X) := by
  refine CategoryTheory.Functor.ext (fun A ↦ inclusion_obj_ordinalSumRightObj X.obj A) ?_
  intro A B f
  exact inclusion_map_ordinalSumRight (𝟙 X.obj) f

end TauCeti.SimplexCategory.BotPreserving

namespace AugmentedSimplexCategory

open TauCeti.AugmentedSimplexCategory TauCeti.SimplexCategory

/-- Adjoining a bottom vertex to a left ordinal sum is right ordinal sum with
the bottom-extended first factor. The equality includes all maps from the empty ordinal. -/
theorem tensorLeft_comp_adjoinBot (A : AugmentedSimplexCategory) :
    tensorLeft A ⋙ adjoinBot =
      ((Functor.const AugmentedSimplexCategory).obj (adjoinBot.obj A)).prod' (𝟭 _) ⋙
        BotPreserving.ordinalSum := by
  have h : (tensorLeft A ⋙ adjoinBot) ⋙ forgetBot =
      (((Functor.const AugmentedSimplexCategory).obj (adjoinBot.obj A)).prod' (𝟭 _) ⋙
        BotPreserving.ordinalSum) ⋙ forgetBot := by
    rw [Functor.assoc, Functor.assoc, BotPreserving.ordinalSum_comp_forgetBot,
      adjoinBot_forgetBot_eq_tensorLeft, ← tensorLeft_tensor]
    exact congrArg tensorLeft (Functor.congr_obj adjoinBot_forgetBot_eq_tensorLeft A).symm
  refine CategoryTheory.Functor.ext (fun X ↦ ?_) ?_
  · apply WideSubcategory.ext
    exact WithInitial.of.inj (Functor.congr_obj h X)
  · intro X Y f
    apply forgetBot.map_injective
    simp only [Functor.map_comp, eqToHom_map]
    exact Functor.congr_hom h f

end AugmentedSimplexCategory
