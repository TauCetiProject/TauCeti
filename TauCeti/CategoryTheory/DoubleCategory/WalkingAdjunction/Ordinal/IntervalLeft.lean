/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.BotLeft
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Negative
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing
public import TauCeti.AlgebraicTopology.SimplexCategory.CutDuality
import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.BotAction
import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation
import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing.OrdinalSum
import TauCeti.CategoryTheory.EqToHom
import TauCeti.CategoryTheory.Functor.Const

/-!
# Interval gluing and negative left whiskering

Left whiskering `hom(+,-) × hom(-,-) → hom(+,-)` in the walking adjunction corresponds
to gluing an interval-preserving cut map on the left of a bottom-preserving ordinal.
When the mixed boundary is the single left adjoint `f`, whiskering reduces on generators
to cut duality of faces and degeneracies via the Gabriel–Zisman functor. An arbitrary
mixed path splits as an alternating endopath followed by `f`, so mixed left whiskering
reduces to positive left whiskering, right ordinal sum with the endopath ordinal, and
endpoint gluing.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

The proofs build on `BotPreserving.ordinalSum`, `EndpointGluing.intervalBot`, the cut duality
`cut` and `II.toEndpointPreserving`, and `MorphismProperty.eq_top_of_walkingAdjunction_generators`.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Opposite Simplicial
open TauCeti.AugmentedSimplexCategory TauCeti.SimplexCategory
open _root_.AugmentedSimplexCategory _root_.SimplexCategory
open scoped CategoryTheory.Prod

/-- Concatenating a mixed path with a negative endopath gives the endpoint gluing of
the negative cut ordinal on the left and the mixed ordinal on the right. -/
theorem botOrdinal_obj_comp_minus (r : plus ⟶ minus) (p : minus ⟶ minus) :
    botOrdinal.obj (r ≫ p) =
      EndpointGluing.intervalBot.obj (cut.obj (minusOrdinal.obj p), botOrdinal.obj r) := by
  apply WideSubcategory.ext
  ext
  rw [botOrdinal_obj_eq, botOrdinal_obj_eq]
  simp only [EndpointGluing.intervalBot_obj, BotPreserving.mk, cut_obj, SimplexCategory.len_mk,
    card_minusOrdinal_obj]
  have hr := length_mod_two_of_ne (by rintro ⟨⟩) r
  have hp := length_mod_two_self p
  erw [length_comp]
  omega

private lemma hobj_f (p : minus ⟶ minus) :
    (botOrdinal.obj (f ≫ p)).obj = (cut.obj (minusOrdinal.obj p)).obj := by
  have h := congrArg WideSubcategory.obj (botOrdinal_obj_comp_minus f p)
  simpa [botOrdinal_obj_f] using h

private lemma whisker_assoc_heq {a b c d : WalkingAdjunction}
    (p : a ⟶ b) {q₁ q₂ : b ⟶ c} (α : q₁ ⟶ q₂) (r : c ⟶ d) :
    HEq ((p ◁ α) ▷ r) (p ◁ (α ▷ r)) := by
  rw [Bicategory.whisker_assoc]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rfl

private lemma whiskerRight_comp_heq {a b c d : WalkingAdjunction}
    {p₁ p₂ : a ⟶ b} (α : p₁ ⟶ p₂) (q : b ⟶ c) (r : c ⟶ d) :
    HEq ((α ▷ q) ▷ r) (α ▷ (q ≫ r)) := by
  rw [Bicategory.whiskerRight_comp]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rfl

private lemma comp_whiskerLeft_heq {a b c d : WalkingAdjunction}
    (p : a ⟶ b) (q : b ⟶ c) {r₁ r₂ : c ⟶ d} (α : r₁ ⟶ r₂) :
    HEq (p ◁ (q ◁ α)) ((p ≫ q) ◁ α) := by
  rw [Bicategory.comp_whiskerLeft]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rfl

private lemma dualCell_whisker_heq {a b c d : WalkingAdjunction}
    (l : a ⟶ b) {p q : b ⟶ c} (α : p ⟶ q) (r : c ⟶ d) :
    HEq (dualCell ((l ◁ α) ▷ r)) ((swapPath l ◁ dualCell α) ▷ swapPath r) := by
  rw [dualCell_whiskerRight, dualCell_whiskerLeft, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact (Bicategory.postcomp _ (swapPath r)).map_heq (swapPath_comp l q) (swapPath_comp l p)
    (by simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]; rfl)

private lemma unit_whiskerRight_of_heq (a : ℕ) :
    HEq (plusOrdinal.map unit ▷ (.of ⦋a⦌))
      (inclusion.map (SimplexCategory.δ (0 : Fin (a + 2)))) := by
  rw [plusOrdinal_map_unit]
  have hmap : inclusion.map (ordinalSumLeft.map (WithInitial.starInitial.to (.of ⦋0⦌) ×ₘ 𝟙 ⦋a⦌)) =
      eqToHom (inclusion_obj_ordinalSumLeftObj _ _) ≫
        (WithInitial.starInitial.to (.of ⦋0⦌) ⊗ₘ inclusion.map (𝟙 ⦋a⦌)) ≫
          eqToHom (inclusion_obj_ordinalSumLeftObj _ _).symm :=
    inclusion_map_ordinalSumLeft (𝟙 ⦋a⦌) (WithInitial.starInitial.to (.of ⦋0⦌))
  rw [ordinalSumLeft_map_fromStar, Category.id_comp] at hmap
  have hδ : HEq (inr' ⦋0⦌ ⦋a⦌) (SimplexCategory.δ (0 : Fin (a + 2))) := by
    refine hom_heq_of_toOrderHom_val rfl (by ext; simp) fun k ↦ ?_
    rw [inr'_eval, toOrderHom_δ_apply, Fin.succAbove_zero]
    simp only [Fin.val_cast, Fin.val_natAdd, SimplexCategory.len_mk, Fin.val_succ]
    omega
  have hin : HEq (inclusion.map (inr' ⦋0⦌ ⦋a⦌))
      (inclusion.map (SimplexCategory.δ (0 : Fin (a + 2)))) :=
    inclusion.map_heq rfl (by ext; simp) hδ
  have h1 := heq_of_eq hmap
  rw [inclusion.map_id] at h1
  -- Strip boundary `eqToHom` transports on the tensor side to match right whiskering.
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at h1
  exact h1.symm.trans hin

private lemma of_whiskerLeft_unit_heq (b : ℕ) :
    HEq ((.of ⦋b⦌) ◁ plusOrdinal.map unit)
      (inclusion.map (SimplexCategory.δ (Fin.last (b + 1)))) := by
  rw [plusOrdinal_map_unit]
  have hmap : inclusion.map (ordinalSumRight.map (𝟙 ⦋b⦌ ×ₘ WithInitial.starInitial.to (.of ⦋0⦌))) =
      eqToHom (inclusion_obj_ordinalSumRightObj _ _) ≫
        (inclusion.map (𝟙 ⦋b⦌) ⊗ₘ WithInitial.starInitial.to (.of ⦋0⦌)) ≫
          eqToHom (inclusion_obj_ordinalSumRightObj _ _).symm :=
    inclusion_map_ordinalSumRight (𝟙 ⦋b⦌) (WithInitial.starInitial.to (.of ⦋0⦌))
  rw [ordinalSumRight_map_fromStar, Category.id_comp] at hmap
  have hδ : HEq (inl' ⦋b⦌ ⦋0⦌) (SimplexCategory.δ (Fin.last (b + 1))) := by
    refine hom_heq_of_toOrderHom_val rfl (by ext; simp) fun k ↦ ?_
    rw [inl'_eval, toOrderHom_δ_apply, Fin.succAbove_last]
    rfl
  have hin : HEq (inclusion.map (inl' ⦋b⦌ ⦋0⦌))
      (inclusion.map (SimplexCategory.δ (Fin.last (b + 1)))) :=
    inclusion.map_heq rfl (by ext; simp) hδ
  have h1 := heq_of_eq hmap
  rw [inclusion.map_id] at h1
  -- Strip boundary `eqToHom` transports on the tensor side to match left whiskering.
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at h1
  exact h1.symm.trans hin

private lemma plusOrdinal_map_whisker_counit_heq (a b : ℕ) :
    HEq (plusOrdinal.map (((f ≫ g).loopPow a ◁ ((f ◁ counit) ▷ g)) ▷ (f ≫ g).loopPow b))
      (inclusion.map (SimplexCategory.σ (n := b + a) ⟨b, by omega⟩)) := by
  rw [plusOrdinal_map_whiskerRight, plusOrdinal_map_whiskerLeft, plusOrdinal_map_counit]
  rw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rw [plusOrdinal_obj_loopPow, plusOrdinal_obj_loopPow]
  have hR : HEq (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ ofCard a)
      (inclusion.map (SimplexCategory.σ (n := a) ⟨0, by omega⟩)) := by
    have hr := inclusion_map_ordinalSumRight (SimplexCategory.σ (0 : Fin 1)) (𝟙 (ofCard a))
    rw [ordinalSumRight_map_σ_id, Functor.map_comp, Functor.map_comp,
      eqToHom_map, eqToHom_map] at hr
    have hr' := heq_of_eq hr
    -- Strip `eqToHom` transports on both sides to isolate right tensoring with `𝟙 (ofCard a)`.
    erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
      heq_eqToHom_comp_iff, heq_comp_eqToHom_iff, MonoidalCategory.tensorHom_id] at hr'
    exact hr'.symm.trans (inclusion.map_heq
      (by ext; simp [card_ofCard]) (by ext; simp [card_ofCard])
      (σ_heq_of_eq (by simp [card_ofCard]) (by simp)))
  have hL : HEq (ofCard b ◁ inclusion.map (SimplexCategory.σ (n := a) ⟨0, by omega⟩))
      (inclusion.map (SimplexCategory.σ (n := b + a) ⟨b, by omega⟩)) := by
    have hl := inclusion_map_ordinalSumLeft
      (SimplexCategory.σ (n := a) ⟨0, by omega⟩) (𝟙 (ofCard b))
    rw [ordinalSumLeft_map_id_σ, Functor.map_comp, Functor.map_comp,
      eqToHom_map, eqToHom_map] at hl
    have hl' := heq_of_eq hl
    -- Strip `eqToHom` transports on both sides to isolate left tensoring with `𝟙 (ofCard b)`.
    erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
      heq_eqToHom_comp_iff, heq_comp_eqToHom_iff, MonoidalCategory.id_tensorHom] at hl'
    exact hl'.symm.trans (inclusion.map_heq
      (by ext; simp [card_ofCard]) (by ext; simp [card_ofCard])
      (σ_heq_of_eq (by simp [card_ofCard]) (by simp [card_ofCard])))
  have hlift := (MonoidalCategory.tensorLeft (ofCard b)).map_heq
    (card_injective (by simp [card_tensorObj, card_ofCard]; omega))
    (card_injective (by simp [card_tensorObj, card_ofCard]; omega)) hR
  exact hlift.trans hL

private lemma plusOrdinal_map_whisker_unit_heq (a b : ℕ) (h : 0 < a + b) :
    HEq (plusOrdinal.map (((f ≫ g).loopPow a ◁ unit) ▷ (f ≫ g).loopPow b))
      (inclusion.map (SimplexCategory.δ (n := b + a - 1) ⟨b, by omega⟩)) := by
  cases a with
  | zero =>
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hzero : (f ≫ g).loopPow 0 = 𝟙 plus := Quiver.Path.loopPow_zero (f ≫ g)
    rw [hzero, Bicategory.id_whiskerLeft, Bicategory.comp_whiskerRight,
      Bicategory.comp_whiskerRight, Functor.map_comp, Functor.map_comp]
    simp only [Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.eqToHom_whiskerRight, eqToHom_map,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    rw [plusOrdinal_map_whiskerRight, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
      plusOrdinal_obj_loopPow]
    refine (of_whiskerLeft_unit_heq b').trans ?_
    exact inclusion.map_heq (by ext; simp) (by ext; simp)
      (δ_heq_of_eq (by omega) (by simp))
  | succ a' =>
    rw [plusOrdinal_map_whiskerRight, plusOrdinal_map_whiskerLeft]
    rw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    rw [plusOrdinal_obj_loopPow, plusOrdinal_obj_loopPow]
    have hL : HEq (ofCard b ◁ inclusion.map (SimplexCategory.δ (0 : Fin (a' + 2))))
        (inclusion.map (SimplexCategory.δ (n := b + (a' + 1) - 1) ⟨b, by omega⟩)) := by
      have hl := inclusion_map_ordinalSumLeft
        (SimplexCategory.δ (0 : Fin (a' + 2))) (𝟙 (ofCard b))
      rw [ordinalSumLeft_map_id_δ, Functor.map_comp, Functor.map_comp,
        eqToHom_map, eqToHom_map] at hl
      have hl' := heq_of_eq hl
      -- Strip `eqToHom` transports on both sides to isolate left tensoring with `𝟙 (ofCard b)`.
      erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
        heq_eqToHom_comp_iff, heq_comp_eqToHom_iff, MonoidalCategory.id_tensorHom] at hl'
      exact hl'.symm.trans (inclusion.map_heq (by ext; simp [card_ofCard])
        (by ext; simp [card_ofCard]) (δ_heq_of_eq (by simp [card_ofCard])
          (by simp [card_ofCard])))
    have hlift := (MonoidalCategory.tensorLeft (ofCard b)).map_heq
      (card_injective (by simp [card_tensorObj]))
      (card_injective (by
        have hfg : plusOrdinal.obj (f ≫ g) = .of ⦋0⦌ := by
          simpa using plusOrdinal_obj_loopPow 1
        rw [hfg]
        simp [card_tensorObj, Nat.add_comm]))
      (unit_whiskerRight_of_heq a')
    exact hlift.trans hL

private lemma whiskerLeft_f_unit_LHS_heq (l : minus ⟶ plus) (r : plus ⟶ minus) :
    HEq (forgetBot.map (botOrdinal.map (f ◁ ((l ◁ unit) ▷ r))))
      (inclusion.map (SimplexCategory.δ (n := r.length / 2 + l.length / 2 + 1)
        ⟨r.length / 2 + 1, by omega⟩)) := by
  have hl_mod := length_mod_two_of_ne (by rintro ⟨⟩) l
  have hr_mod := length_mod_two_of_ne (by rintro ⟨⟩) r
  have hfl : f ≫ l = (f ≫ g).loopPow (l.length / 2 + 1) :=
    WalkingAdjunctionQuiver.length_injective _ _ (by
      dsimp only [CategoryStruct.comp]
      simp [Quiver.Path.length_comp]
      omega)
  have hrg : r ≫ g = (f ≫ g).loopPow (r.length / 2 + 1) :=
    WalkingAdjunctionQuiver.length_injective _ _ (by
      dsimp only [CategoryStruct.comp]
      simp [Quiver.Path.length_comp]
      omega)
  have h1 := heq_of_eq (plusOrdinal_map_whiskerRight_g (f ◁ ((l ◁ unit) ▷ r)))
  rw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at h1
  have hreassoc : HEq ((f ◁ ((l ◁ unit) ▷ r)) ▷ g)
      (((f ≫ g).loopPow (l.length / 2 + 1) ◁ unit) ▷ (f ≫ g).loopPow (r.length / 2 + 1)) := by
    refine (whisker_assoc_heq f ((l ◁ unit) ▷ r) g).trans ?_
    refine ((Bicategory.precomp _ f).map_heq (Strict.assoc _ _ _) (Strict.assoc _ _ _)
      (whiskerRight_comp_heq (l ◁ unit) r g)).trans ?_
    have hrg_sub : HEq (f ◁ ((l ◁ unit) ▷ (r ≫ g)))
        (f ◁ ((l ◁ unit) ▷ (f ≫ g).loopPow (r.length / 2 + 1))) := by rw [hrg]
    refine hrg_sub.trans ((whisker_assoc_heq f (l ◁ unit) _).symm.trans ?_)
    refine ((Bicategory.postcomp _ _).map_heq (Strict.assoc _ _ _).symm (Strict.assoc _ _ _).symm
      (comp_whiskerLeft_heq f l unit)).trans ?_
    rw [hfl]
    rfl
  have hs : (f ≫ (l ≫ 𝟙 plus) ≫ r) ≫ g =
      ((f ≫ g).loopPow (l.length / 2 + 1) ≫ 𝟙 plus) ≫ (f ≫ g).loopPow (r.length / 2 + 1) :=
    WalkingAdjunctionQuiver.length_injective _ _ (by
      dsimp only [CategoryStruct.comp, CategoryStruct.id]
      simp [Quiver.Path.length_comp]
      omega)
  have ht : (f ≫ (l ≫ (f ≫ g)) ≫ r) ≫ g =
      ((f ≫ g).loopPow (l.length / 2 + 1) ≫ (f ≫ g)) ≫ (f ≫ g).loopPow (r.length / 2 + 1) :=
    WalkingAdjunctionQuiver.length_injective _ _ (by
      dsimp only [CategoryStruct.comp]
      simp [Quiver.Path.length_comp]
      omega)
  have h2 := plusOrdinal.map_heq hs ht hreassoc
  have hδ : HEq
      (inclusion.map (SimplexCategory.δ (n := (r.length / 2 + 1) + (l.length / 2 + 1) - 1)
        ⟨r.length / 2 + 1, by omega⟩))
      (inclusion.map (SimplexCategory.δ (n := r.length / 2 + l.length / 2 + 1)
        ⟨r.length / 2 + 1, by omega⟩)) :=
    inclusion.map_heq (by ext; dsimp; omega) (by ext; dsimp; omega)
      (δ_heq_of_eq (by omega) rfl)
  exact h1.symm.trans (h2.trans
    ((plusOrdinal_map_whisker_unit_heq (l.length / 2 + 1) (r.length / 2 + 1) (by omega)).trans hδ))

private lemma whiskerLeft_f_unit_dual_heq (l : minus ⟶ plus) (r : plus ⟶ minus) :
    HEq (plusOrdinal.map (dualCell ((l ◁ unit) ▷ r)))
      (inclusion.map (SimplexCategory.σ (n := r.length / 2 + l.length / 2)
        ⟨r.length / 2, by omega⟩)) := by
  have hl_mod := length_mod_two_of_ne (by rintro ⟨⟩) l
  have hr_mod := length_mod_two_of_ne (by rintro ⟨⟩) r
  have hswl : swapPath l = (f ≫ g).loopPow (l.length / 2) ≫ f := by
    have hlen : (swapPath l).length = ((f ≫ g).loopPow (l.length / 2) ≫ f).length := by
      simp only [length_swapPath, length_comp, length_fg_loopPow, length_f]
      omega
    exact WalkingAdjunctionQuiver.length_injective _ _ hlen
  have hswr : swapPath r = g ≫ (f ≫ g).loopPow (r.length / 2) := by
    have hlen : (swapPath r).length = (g ≫ (f ≫ g).loopPow (r.length / 2)).length := by
      simp only [length_swapPath, length_comp, length_fg_loopPow, length_g]
      omega
    exact WalkingAdjunctionQuiver.length_injective _ _ hlen
  have hreassoc : HEq ((swapPath l ◁ counit) ▷ swapPath r)
      (((f ≫ g).loopPow (l.length / 2) ◁ ((f ◁ counit) ▷ g)) ▷
        (f ≫ g).loopPow (r.length / 2)) := by
    have hsub : HEq ((swapPath l ◁ counit) ▷ swapPath r)
        ((((f ≫ g).loopPow (l.length / 2) ≫ f) ◁ counit) ▷
          (g ≫ (f ≫ g).loopPow (r.length / 2))) := by
      rw [hswl, hswr]
      rfl
    refine hsub.trans ((whiskerRight_comp_heq _ g _).symm.trans ?_)
    have hleft := (Bicategory.postcomp _ g).map_heq (Strict.assoc _ _ _) (Strict.assoc _ _ _)
      (comp_whiskerLeft_heq ((f ≫ g).loopPow (l.length / 2)) f counit).symm
    refine ((Bicategory.postcomp _ _).map_heq rfl rfl hleft).trans ?_
    exact (Bicategory.postcomp _ _).map_heq (Strict.assoc _ _ _) (Strict.assoc _ _ _)
      (whisker_assoc_heq ((f ≫ g).loopPow (l.length / 2)) (f ◁ counit) g)
  have hs : swapPath ((l ≫ (f ≫ g)) ≫ r) =
      ((f ≫ g).loopPow (l.length / 2) ≫ (f ≫ g ≫ f) ≫ g) ≫ (f ≫ g).loopPow (r.length / 2) := by
    have hlen : (swapPath ((l ≫ (f ≫ g)) ≫ r)).length =
        (((f ≫ g).loopPow (l.length / 2) ≫ (f ≫ g ≫ f) ≫ g) ≫
          (f ≫ g).loopPow (r.length / 2)).length := by
      simp only [length_swapPath, length_comp, length_fg_loopPow, length_f, length_g]
      omega
    exact WalkingAdjunctionQuiver.length_injective _ _ hlen
  have ht : swapPath ((l ≫ 𝟙 plus) ≫ r) =
      ((f ≫ g).loopPow (l.length / 2) ≫ (f ≫ 𝟙 minus) ≫ g) ≫ (f ≫ g).loopPow (r.length / 2) := by
    have hlen : (swapPath ((l ≫ 𝟙 plus) ≫ r)).length =
        (((f ≫ g).loopPow (l.length / 2) ≫ (f ≫ 𝟙 minus) ≫ g) ≫
          (f ≫ g).loopPow (r.length / 2)).length := by
      simp only [length_swapPath, length_comp, length_id, length_fg_loopPow, length_f, length_g]
      omega
    exact WalkingAdjunctionQuiver.length_injective _ _ hlen
  have hd := plusOrdinal.map_heq hs ht
    ((dualCell_whisker_heq l unit r).trans (by rw [dualCell_unit]; exact hreassoc))
  exact hd.trans (plusOrdinal_map_whisker_counit_heq (l.length / 2) (r.length / 2))

private lemma whiskerLeft_f_unit_RHS_heq (l : minus ⟶ plus) (r : plus ⟶ minus) :
    HEq (cut.map (minusOrdinal.map ((l ◁ unit) ▷ r))).hom
      (SimplexCategory.δ (n := r.length / 2 + l.length / 2 + 1)
        ⟨r.length / 2 + 1, by omega⟩) := by
  have hl_mod := length_mod_two_of_ne (by rintro ⟨⟩) l
  have hr_mod := length_mod_two_of_ne (by rintro ⟨⟩) r
  have hp1 : swapPath ((l ≫ (f ≫ g)) ≫ r) = (f ≫ g).loopPow (r.length / 2 + l.length / 2 + 2) := by
    have hlen : (swapPath ((l ≫ (f ≫ g)) ≫ r)).length =
        ((f ≫ g).loopPow (r.length / 2 + l.length / 2 + 2)).length := by
      simp only [length_swapPath, length_comp, length_fg_loopPow, length_f, length_g]
      omega
    exact WalkingAdjunctionQuiver.length_injective _ _ hlen
  have hsrc : plusOrdinal.obj (swapPath ((l ≫ (f ≫ g)) ≫ r)) =
      inclusion.obj ⦋r.length / 2 + l.length / 2 + 1⦌ := by
    rw [hp1, plusOrdinal_obj_loopPow]
    exact card_injective (by simp)
  have hp2 : swapPath ((l ≫ 𝟙 plus) ≫ r) = (f ≫ g).loopPow (r.length / 2 + l.length / 2 + 1) := by
    have hlen : (swapPath ((l ≫ 𝟙 plus) ≫ r)).length =
        ((f ≫ g).loopPow (r.length / 2 + l.length / 2 + 1)).length := by
      simp only [length_swapPath, length_comp, length_id, length_fg_loopPow]
      omega
    exact WalkingAdjunctionQuiver.length_injective _ _ hlen
  have htgt : plusOrdinal.obj (swapPath ((l ≫ 𝟙 plus) ≫ r)) =
      inclusion.obj ⦋r.length / 2 + l.length / 2⦌ := by
    rw [hp2, plusOrdinal_obj_loopPow]
    exact card_injective (by simp)
  have hc := cut.map_heq (congrArg op htgt) (congrArg op hsrc)
    (Quiver.Hom.op_heq hsrc htgt (whiskerLeft_f_unit_dual_heq l r))
  have hcut : cut.map (inclusion.map
      (SimplexCategory.σ (n := r.length / 2 + l.length / 2) ⟨r.length / 2, by omega⟩)).op =
      EndpointPreserving.δ (n := r.length / 2 + l.length / 2) ⟨r.length / 2, by omega⟩ := by
    simpa [Functor.comp_map, Functor.op_map] using
      (Functor.congr_hom inclusion_op_comp_cut (SimplexCategory.σ _).op).trans
        (II.toEndpointPreserving_map_σ_op (n := r.length / 2 + l.length / 2)
          ⟨r.length / 2, by omega⟩)
  have hbot := (wideSubcategoryInclusion preservesEndpoints).map_heq
    (congrArg cut.obj (congrArg op htgt)) (congrArg cut.obj (congrArg op hsrc))
    (hc.trans (heq_of_eq hcut))
  exact hbot.trans (heq_of_eq (EndpointPreserving.δ_hom ⟨r.length / 2, by omega⟩))

private lemma botOrdinal_map_whiskerLeft_f_unit (l : minus ⟶ plus) (r : plus ⟶ minus) :
    (botOrdinal.map (f ◁ ((l ◁ unit) ▷ r))).hom =
      eqToHom (hobj_f ((l ≫ 𝟙 plus) ≫ r)) ≫
        (cut.map (minusOrdinal.map ((l ◁ unit) ▷ r))).hom ≫
          eqToHom (hobj_f ((l ≫ (f ≫ g)) ≫ r)).symm := by
  have hl_mod := length_mod_two_of_ne (by rintro ⟨⟩) l
  have hr_mod := length_mod_two_of_ne (by rintro ⟨⟩) r
  apply inclusion.map_injective
  apply eq_of_heq
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine (whiskerLeft_f_unit_LHS_heq l r).trans ?_
  refine (inclusion.map_heq ?_ ?_ (whiskerLeft_f_unit_RHS_heq l r)).symm <;>
    · ext; simp [length_comp, length_f, length_g]; omega

private lemma whiskerLeft_f_counit_reassoc_heq (l r : minus ⟶ minus) :
    HEq ((f ◁ ((l ◁ counit) ▷ r)) ▷ g)
      (((f ≫ g).loopPow (l.length / 2) ◁ ((f ◁ counit) ▷ g)) ▷ (f ≫ g).loopPow (r.length / 2)) := by
  have hl_mod := length_mod_two_self l
  have hr_mod := length_mod_two_self r
  have hfl : f ≫ l = (f ≫ g).loopPow (l.length / 2) ≫ f :=
    WalkingAdjunctionQuiver.length_injective _ _ (by
      dsimp only [CategoryStruct.comp]
      simp [Quiver.Path.length_comp]
      omega)
  have hrg : r ≫ g = g ≫ (f ≫ g).loopPow (r.length / 2) :=
    WalkingAdjunctionQuiver.length_injective _ _ (by
      dsimp only [CategoryStruct.comp]
      simp [Quiver.Path.length_comp]
      omega)
  refine (whisker_assoc_heq f ((l ◁ counit) ▷ r) g).trans ?_
  refine ((Bicategory.precomp _ f).map_heq (Strict.assoc _ _ _) (Strict.assoc _ _ _)
    (whiskerRight_comp_heq (l ◁ counit) r g)).trans ?_
  have hrg_sub : HEq (f ◁ ((l ◁ counit) ▷ (r ≫ g)))
      (f ◁ ((l ◁ counit) ▷ (g ≫ (f ≫ g).loopPow (r.length / 2)))) := by rw [hrg]
  refine hrg_sub.trans ?_
  refine ((Bicategory.precomp _ f).map_heq (Strict.assoc _ _ _).symm (Strict.assoc _ _ _).symm
    (whiskerRight_comp_heq (l ◁ counit) g _).symm).trans ?_
  refine (whisker_assoc_heq f ((l ◁ counit) ▷ g) _).symm.trans ?_
  have hinner : HEq (f ◁ ((l ◁ counit) ▷ g))
      ((f ≫ g).loopPow (l.length / 2) ◁ ((f ◁ counit) ▷ g)) := by
    refine (whisker_assoc_heq f (l ◁ counit) g).symm.trans ?_
    refine ((Bicategory.postcomp _ g).map_heq (Strict.assoc _ _ _).symm (Strict.assoc _ _ _).symm
      (comp_whiskerLeft_heq f l counit)).trans ?_
    have hfl_sub : HEq (((f ≫ l) ◁ counit) ▷ g)
        ((((f ≫ g).loopPow (l.length / 2) ≫ f) ◁ counit) ▷ g) := by rw [hfl]
    refine hfl_sub.trans ?_
    refine ((Bicategory.postcomp _ g).map_heq (Strict.assoc _ _ _) (Strict.assoc _ _ _)
      (comp_whiskerLeft_heq _ f counit).symm).trans ?_
    exact whisker_assoc_heq _ (f ◁ counit) g
  have hs : (f ≫ (l ≫ (g ≫ f)) ≫ g) =
      ((f ≫ g).loopPow (l.length / 2) ≫ (f ≫ g ≫ f) ≫ g) :=
    WalkingAdjunctionQuiver.length_injective _ _ (by
      dsimp only [CategoryStruct.comp]
      simp [Quiver.Path.length_comp]
      omega)
  have ht : (f ≫ (l ≫ 𝟙 minus) ≫ g) =
      ((f ≫ g).loopPow (l.length / 2) ≫ (f ≫ 𝟙 minus) ≫ g) :=
    WalkingAdjunctionQuiver.length_injective _ _ (by
      dsimp only [CategoryStruct.comp, CategoryStruct.id]
      simp [Quiver.Path.length_comp]
      omega)
  exact (Bicategory.postcomp _ _).map_heq hs ht hinner

private lemma whiskerLeft_f_counit_LHS_heq (l r : minus ⟶ minus) :
    HEq (forgetBot.map (botOrdinal.map (f ◁ ((l ◁ counit) ▷ r))))
      (inclusion.map (SimplexCategory.σ (n := r.length / 2 + l.length / 2)
        ⟨r.length / 2, by omega⟩)) := by
  have h1 := heq_of_eq (plusOrdinal_map_whiskerRight_g (f ◁ ((l ◁ counit) ▷ r)))
  rw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at h1
  have hl_mod := length_mod_two_self l
  have hr_mod := length_mod_two_self r
  have hs : (f ≫ (l ≫ (g ≫ f)) ≫ r) ≫ g =
      ((f ≫ g).loopPow (l.length / 2) ≫ (f ≫ g ≫ f) ≫ g) ≫ (f ≫ g).loopPow (r.length / 2) :=
    WalkingAdjunctionQuiver.length_injective _ _ (by
      dsimp only [CategoryStruct.comp]
      simp [Quiver.Path.length_comp]
      omega)
  have ht : (f ≫ (l ≫ 𝟙 minus) ≫ r) ≫ g =
      ((f ≫ g).loopPow (l.length / 2) ≫ (f ≫ 𝟙 minus) ≫ g) ≫ (f ≫ g).loopPow (r.length / 2) :=
    WalkingAdjunctionQuiver.length_injective _ _ (by
      dsimp only [CategoryStruct.comp, CategoryStruct.id]
      simp [Quiver.Path.length_comp]
      omega)
  have h2 := plusOrdinal.map_heq hs ht (whiskerLeft_f_counit_reassoc_heq l r)
  exact h1.symm.trans (h2.trans (plusOrdinal_map_whisker_counit_heq (l.length / 2) (r.length / 2)))

private lemma whiskerLeft_f_counit_dual_heq (l r : minus ⟶ minus)
    (hpos : 0 < l.length / 2 + r.length / 2) :
    HEq (plusOrdinal.map (dualCell ((l ◁ counit) ▷ r)))
      (inclusion.map (SimplexCategory.δ (n := r.length / 2 + l.length / 2 - 1)
        ⟨r.length / 2, by omega⟩)) := by
  have hl_mod := length_mod_two_self l
  have hr_mod := length_mod_two_self r
  have hswl : swapPath l = (f ≫ g).loopPow (l.length / 2) := by
    have hlen : (swapPath l).length = ((f ≫ g).loopPow (l.length / 2)).length := by
      simp only [length_swapPath, length_fg_loopPow]
      omega
    exact WalkingAdjunctionQuiver.length_injective _ _ hlen
  have hswr : swapPath r = (f ≫ g).loopPow (r.length / 2) := by
    have hlen : (swapPath r).length = ((f ≫ g).loopPow (r.length / 2)).length := by
      simp only [length_swapPath, length_fg_loopPow]
      omega
    exact WalkingAdjunctionQuiver.length_injective _ _ hlen
  have hs : swapPath ((l ≫ 𝟙 minus) ≫ r) =
      ((f ≫ g).loopPow (l.length / 2) ≫ 𝟙 plus) ≫ (f ≫ g).loopPow (r.length / 2) := by
    have hlen : (swapPath ((l ≫ 𝟙 minus) ≫ r)).length =
        (((f ≫ g).loopPow (l.length / 2) ≫ 𝟙 plus) ≫ (f ≫ g).loopPow (r.length / 2)).length := by
      simp only [length_swapPath, length_comp, length_id, length_fg_loopPow]
      omega
    exact WalkingAdjunctionQuiver.length_injective _ _ hlen
  have ht : swapPath ((l ≫ (g ≫ f)) ≫ r) =
      ((f ≫ g).loopPow (l.length / 2) ≫ (f ≫ g)) ≫ (f ≫ g).loopPow (r.length / 2) := by
    have hlen : (swapPath ((l ≫ (g ≫ f)) ≫ r)).length =
        (((f ≫ g).loopPow (l.length / 2) ≫ (f ≫ g)) ≫
          (f ≫ g).loopPow (r.length / 2)).length := by
      simp only [length_swapPath, length_comp, length_fg_loopPow, length_f, length_g]
      omega
    exact WalkingAdjunctionQuiver.length_injective _ _ hlen
  have hd := plusOrdinal.map_heq hs ht
    ((dualCell_whisker_heq l counit r).trans (by rw [dualCell_counit, hswl, hswr]; rfl))
  exact hd.trans (plusOrdinal_map_whisker_unit_heq (l.length / 2) (r.length / 2) hpos)

private lemma whiskerLeft_f_counit_RHS_heq (l r : minus ⟶ minus)
    (hpos : 0 < l.length / 2 + r.length / 2) :
    HEq (cut.map (minusOrdinal.map ((l ◁ counit) ▷ r))).hom
      (SimplexCategory.σ (n := r.length / 2 + l.length / 2) ⟨r.length / 2, by omega⟩) := by
  have hl_mod := length_mod_two_self l
  have hr_mod := length_mod_two_self r
  have hp1 : swapPath ((l ≫ 𝟙 minus) ≫ r) = (f ≫ g).loopPow (r.length / 2 + l.length / 2) := by
    have hlen : (swapPath ((l ≫ 𝟙 minus) ≫ r)).length =
        ((f ≫ g).loopPow (r.length / 2 + l.length / 2)).length := by
      simp only [length_swapPath, length_comp, length_id, length_fg_loopPow]
      omega
    exact WalkingAdjunctionQuiver.length_injective _ _ hlen
  have hsrc : plusOrdinal.obj (swapPath ((l ≫ 𝟙 minus) ≫ r)) =
      inclusion.obj ⦋r.length / 2 + l.length / 2 - 1⦌ := by
    rw [hp1, plusOrdinal_obj_loopPow]
    exact card_injective (by simp [card_ofCard]; omega)
  have hp2 : swapPath ((l ≫ (g ≫ f)) ≫ r) =
      (f ≫ g).loopPow ((r.length / 2 + l.length / 2 - 1) + 2) := by
    have hlen : (swapPath ((l ≫ (g ≫ f)) ≫ r)).length =
        ((f ≫ g).loopPow ((r.length / 2 + l.length / 2 - 1) + 2)).length := by
      simp only [length_swapPath, length_comp, length_fg_loopPow, length_f, length_g]
      omega
    exact WalkingAdjunctionQuiver.length_injective _ _ hlen
  have htgt : plusOrdinal.obj (swapPath ((l ≫ (g ≫ f)) ≫ r)) =
      inclusion.obj ⦋(r.length / 2 + l.length / 2 - 1) + 1⦌ := by
    rw [hp2, plusOrdinal_obj_loopPow]
    exact card_injective (by simp)
  have hc := cut.map_heq (congrArg op htgt) (congrArg op hsrc)
    (Quiver.Hom.op_heq hsrc htgt (whiskerLeft_f_counit_dual_heq l r hpos))
  have hcut : cut.map (inclusion.map
      (SimplexCategory.δ (n := r.length / 2 + l.length / 2 - 1) ⟨r.length / 2, by omega⟩)).op =
      EndpointPreserving.σ (n := (r.length / 2 + l.length / 2 - 1) + 1)
        ⟨r.length / 2, by omega⟩ := by
    simpa [Functor.comp_map, Functor.op_map] using
      (Functor.congr_hom inclusion_op_comp_cut (SimplexCategory.δ _).op).trans
        (II.toEndpointPreserving_map_δ_op (n := r.length / 2 + l.length / 2 - 1)
          ⟨r.length / 2, by omega⟩)
  have hbot := (wideSubcategoryInclusion preservesEndpoints).map_heq
    (congrArg cut.obj (congrArg op htgt)) (congrArg cut.obj (congrArg op hsrc))
    (hc.trans (heq_of_eq hcut))
  refine hbot.trans ((heq_of_eq (EndpointPreserving.σ_hom ⟨r.length / 2, by omega⟩)).trans ?_)
  exact σ_heq_of_eq (by omega) rfl

private lemma botOrdinal_map_whiskerLeft_f_counit (l : minus ⟶ minus) (r : minus ⟶ minus) :
    (botOrdinal.map (f ◁ ((l ◁ counit) ▷ r))).hom =
      eqToHom (hobj_f ((l ≫ (g ≫ f)) ≫ r)) ≫
        (cut.map (minusOrdinal.map ((l ◁ counit) ▷ r))).hom ≫
          eqToHom (hobj_f ((l ≫ 𝟙 minus) ≫ r)).symm := by
  have hl_mod := length_mod_two_self l
  have hr_mod := length_mod_two_self r
  by_cases h0 : l.length / 2 + r.length / 2 = 0
  · have hl0 : l = 𝟙 minus := WalkingAdjunctionQuiver.length_injective _ _ (by
      erw [length_id]
      omega)
    have hr0 : r = 𝟙 minus := WalkingAdjunctionQuiver.length_injective _ _ (by
      erw [length_id]
      omega)
    have hcod : (botOrdinal.obj (f ≫ ((l ≫ 𝟙 minus) ≫ r))).obj = ⦋0⦌ := by
      rw [hl0, hr0]
      simp only [Category.comp_id, botOrdinal_obj_f]
    apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro k; apply Fin.ext
    have hc : ∀ (x : SimplexCategory), x = ⦋0⦌ → ∀ (φ ψ : _ ⟶ x),
        (φ.toOrderHom k).val = (ψ.toOrderHom k).val := by
      rintro _ rfl φ ψ
      exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    exact hc _ hcod _ _
  · have hpos : 0 < l.length / 2 + r.length / 2 := Nat.pos_of_ne_zero h0
    apply inclusion.map_injective
    apply eq_of_heq
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
      heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    refine (whiskerLeft_f_counit_LHS_heq l r).trans ?_
    refine (inclusion.map_heq ?_ ?_ (whiskerLeft_f_counit_RHS_heq l r hpos)).symm
    · ext; simp [length_comp, length_f, length_g]; omega
    · ext; simp

private theorem precomp_f_comp_botOrdinal :
    precomp minus f ⋙ botOrdinal =
      (minusOrdinal ⋙ cut).prod' ((Functor.const (minus ⟶ minus)).obj (BotPreserving.mk 0)) ⋙
        EndpointGluing.intervalBot := by
  let W : MorphismProperty (minus ⟶ minus) := fun p q α ↦
    (botOrdinal.map (f ◁ α)).hom =
      eqToHom (hobj_f p) ≫ (cut.map (minusOrdinal.map α)).hom ≫ eqToHom (hobj_f q).symm
  have : W.IsMultiplicative :=
    { id_mem := fun p ↦ by simp [W]
      comp_mem := fun {p q r} α β hα hβ ↦ by
        simp only [W, Bicategory.whiskerLeft_comp, Functor.map_comp,
          WideSubcategory.comp_def] at hα hβ ⊢
        rw [hα, hβ]
        simp [Category.assoc] }
  have hW : W = ⊤ :=
    MorphismProperty.eq_top_of_walkingAdjunction_generators W
      botOrdinal_map_whiskerLeft_f_unit botOrdinal_map_whiskerLeft_f_counit
  refine CategoryTheory.Functor.ext
    (fun p ↦ (botOrdinal_obj_comp_minus f p).trans (by rw [botOrdinal_obj_f]; rfl))
    fun p q α ↦ ?_
  have hα : W α := hW.symm ▸ trivial
  dsimp only [W] at hα
  apply WideSubcategory.hom_ext
  simp only [Functor.comp_obj, Functor.comp_map, Functor.prod'_map, Functor.const_obj_map,
    Bicategory.precomp_map, WideSubcategory.comp_def]
  erw [WideSubcategory.eqToHom_hom, WideSubcategory.eqToHom_hom,
    EndpointGluing.intervalBot_map_mk_zero_hom, hα]
  apply eq_of_heq
  repeat erw [Category.assoc]
  refine (eqToHom_comp_heq_iff (C := SimplexCategory) _ _ _).mpr ?_
  refine (comp_eqToHom_heq_iff (C := SimplexCategory) _ _ _).mpr ?_
  refine (heq_eqToHom_comp_iff (C := SimplexCategory) _ _ _).mpr ?_
  refine (heq_eqToHom_comp_iff (C := SimplexCategory) _ _ _).mpr ?_
  erw [← Category.assoc]
  refine (heq_comp_eqToHom_iff (C := SimplexCategory) _ _ _).mpr ?_
  exact (heq_comp_eqToHom_iff (C := SimplexCategory) _ _ _).mpr HEq.rfl

private lemma precomp_comp_eq {a b c : WalkingAdjunction} (r' : a ⟶ b) (s : b ⟶ c) :
    precomp c (r' ≫ s) = precomp c s ⋙ precomp c r' := by
  refine CategoryTheory.Functor.ext (fun p ↦ Strict.assoc r' s p) fun p q α ↦ ?_
  apply eq_of_heq
  dsimp only [Functor.comp_map, Bicategory.precomp_map]
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact (comp_whiskerLeft_heq r' s α).symm

/-- Precomposition by a mixed path intertwines `botOrdinal` with left endpoint gluing
of the negative cut functor against `botOrdinal.obj r`. -/
theorem precomp_comp_botOrdinal_minus (r : plus ⟶ minus) :
    precomp minus r ⋙ botOrdinal =
      (minusOrdinal ⋙ cut).prod' ((Functor.const (minus ⟶ minus)).obj (botOrdinal.obj r)) ⋙
        EndpointGluing.intervalBot := by
  have hr : (f ≫ g).loopPow (botOrdinal.obj r).obj.len ≫ f = r :=
    loopPow_comp_f_botOrdinal_obj r
  have hobj : adjoinBot.obj (plusOrdinal.obj ((f ≫ g).loopPow (botOrdinal.obj r).obj.len)) =
      botOrdinal.obj r := by
    rw [← botOrdinal_obj_comp_f, hr]
  let A := plusOrdinal.obj ((f ≫ g).loopPow (botOrdinal.obj r).obj.len)
  calc
    precomp minus r ⋙ botOrdinal
      = precomp minus ((f ≫ g).loopPow (botOrdinal.obj r).obj.len ≫ f) ⋙ botOrdinal := by rw [hr]
    _ = precomp minus f ⋙ precomp minus ((f ≫ g).loopPow (botOrdinal.obj r).obj.len) ⋙
          botOrdinal := by rw [precomp_comp_eq, Functor.assoc]
    _ = (precomp minus f ⋙ botOrdinal).prod' ((Functor.const (minus ⟶ minus)).obj A) ⋙
          BotPreserving.ordinalSum := by
        rw [precomp_comp_botOrdinal]
        rfl
    _ = ((minusOrdinal ⋙ cut).prod' ((Functor.const _).obj (BotPreserving.mk 0)) ⋙
          EndpointGluing.intervalBot).prod' ((Functor.const _).obj A) ⋙
          BotPreserving.ordinalSum := by rw [precomp_f_comp_botOrdinal]
    _ = (minusOrdinal ⋙ cut) ⋙
          (((𝟭 EndpointPreserving).prod' ((Functor.const _).obj (BotPreserving.mk 0)) ⋙
            EndpointGluing.intervalBot).prod' ((Functor.const _).obj A) ⋙
            BotPreserving.ordinalSum) := by
        rw [Functor.prod'_const _ A, Functor.assoc, Functor.prod'_const _ (BotPreserving.mk 0)]
        rfl
    _ = (minusOrdinal ⋙ cut) ⋙
          ((𝟭 EndpointPreserving).prod' ((Functor.const _).obj (adjoinBot.obj A)) ⋙
            EndpointGluing.intervalBot) := by
        rw [← EndpointGluing.intervalBot_adjoinBot_eq_ordinalSum A]
    _ = (minusOrdinal ⋙ cut).prod' ((Functor.const (minus ⟶ minus)).obj (botOrdinal.obj r)) ⋙
          EndpointGluing.intervalBot := by
        rw [← Functor.assoc, ← Functor.prod'_const, hobj]

/-- Left whiskering a negative cell by any mixed path agrees with left endpoint gluing
of the negative cut map and the identity of the mixed ordinal. -/
theorem botOrdinal_map_whiskerLeft_minus (r : plus ⟶ minus) {p q : minus ⟶ minus} (α : p ⟶ q) :
    botOrdinal.map (r ◁ α) =
      eqToHom (botOrdinal_obj_comp_minus r p) ≫
        EndpointGluing.intervalBot.map (cut.map (minusOrdinal.map α), 𝟙 (botOrdinal.obj r)) ≫
          eqToHom (botOrdinal_obj_comp_minus r q).symm :=
  Functor.congr_hom (precomp_comp_botOrdinal_minus r) α

end TauCeti.WalkingAdjunction
