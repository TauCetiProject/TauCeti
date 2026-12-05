/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Monoidal
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction
public import TauCeti.AlgebraicTopology.SimplexCategory.TopBotDuality
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Disjoint ordinal sum with both endpoints preserved

The ordinal sum of a bottom-preserving map and a top-preserving map preserves
both endpoints. The resulting functor `botTopOrdinalSum` takes `⦋n⦌, ⦋m⦌` to
`⦋n + m + 1⦌`. Its two blocks remain disjoint, including when either factor is
`⦋0⦌`. Restriction to the two blocks characterizes the resulting map.

This is the finite-ordinal operation for composing a top-preserving and a
bottom-preserving hom in the walking adjunction, with output in the interval
model of its negative endomorphisms. Diagrammatic composition reverses the
order of the factors: the bottom-preserving factor forms the first block.
The identification with walking-adjunction cells is separate from this
construction. The file also identifies the cut image of left whiskering a
`forgetBot` morphism (`inclusion_cut_obj_forgetBot`, `cut_obj_tensorObj_forgetBot`,
`inclusion_map_cut_map_forgetBot`, `cut_map_whiskerLeft_forgetBot`) with a disjoint
ordinal sum against the top-preserving adjoint `botPreservingToTopPreservingOp`.

The underlying ordinal sum is Robin Carlier's monoidal structure on
`AugmentedSimplexCategory` in Mathlib; no new monotone-map construction is needed.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory of
  monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

open CategoryTheory MonoidalCategory Simplicial

namespace TauCeti.SimplexCategory

open _root_.SimplexCategory _root_.AugmentedSimplexCategory

/-- The ordinal sum of a bottom-preserving map and a top-preserving map preserves
both endpoints. -/
lemma preservesEndpoints_tensorHomOf
    {X Y : BotPreserving} {Z W : TopPreserving} (f : X ⟶ Y) (g : Z ⟶ W) :
    preservesEndpoints (tensorHomOf f.hom g.hom) := by
  rw [preservesEndpoints_iff, preservesBot_iff, preservesTop_iff]
  constructor
  · have h : inl' X.obj Z.obj ≫ tensorHomOf f.hom g.hom =
        f.hom ≫ inl' Y.obj W.obj :=
      inl_comp_tensorHom (x₁ := WithInitial.of X.obj) (y₁ := WithInitial.of Y.obj)
        (x₂ := WithInitial.of Z.obj) (y₂ := WithInitial.of W.obj) f.hom g.hom
    have h₀ := congrArg (fun k ↦ k.toOrderHom 0) h
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      BotPreserving.hom_toOrderHom_zero] at h₀
    convert h₀ using 2 <;>
      simp [inl'_eval, Fin.ext_iff]
  · have h : inr' X.obj Z.obj ≫ tensorHomOf f.hom g.hom =
        g.hom ≫ inr' Y.obj W.obj :=
      inr_comp_tensorHom (x₁ := WithInitial.of X.obj) (y₁ := WithInitial.of Y.obj)
        (x₂ := WithInitial.of Z.obj) (y₂ := WithInitial.of W.obj) f.hom g.hom
    have h₁ := congrArg (fun k ↦ k.toOrderHom (Fin.last Z.obj.len)) h
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      TopPreserving.hom_toOrderHom_last] at h₁
    convert h₁ using 2 <;>
      simp [inr'_eval, Fin.ext_iff, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Disjoint ordinal sum, with the bottom-preserving factor first and the
top-preserving factor second, as a functor to endpoint-preserving ordinals. -/
-- The body is exposed because vertex types in the computation formulas depend
-- on the dimension of the output ordinal.
@[expose]
def botTopOrdinalSum : BotPreserving × TopPreserving ⥤ EndpointPreserving where
  obj X := ⟨tensorObjOf X.1.obj X.2.obj⟩
  map f := ⟨tensorHomOf f.1.hom f.2.hom, preservesEndpoints_tensorHomOf f.1 f.2⟩
  map_id X := by
    apply WideSubcategory.hom_ext
    exact tensor_id (WithInitial.of X.1.obj) (WithInitial.of X.2.obj)
  map_comp {X Y Z} f g := by
    apply WideSubcategory.hom_ext
    exact (tensorHom_comp_tensorHom
      (x₁ := WithInitial.of X.1.obj) (y₁ := WithInitial.of Y.1.obj)
      (z₁ := WithInitial.of Z.1.obj) (x₂ := WithInitial.of X.2.obj)
      (y₂ := WithInitial.of Y.2.obj) (z₂ := WithInitial.of Z.2.obj)
      f.1.hom f.2.hom g.1.hom g.2.hom).symm

@[simp]
lemma botTopOrdinalSum_obj (X : BotPreserving × TopPreserving) :
    botTopOrdinalSum.obj X = EndpointPreserving.mk (X.1.obj.len + X.2.obj.len + 1) :=
  (rfl)

-- Keep sums folded during simplification so the block-restriction rules apply.
lemma botTopOrdinalSum_map_hom {X Y : BotPreserving × TopPreserving} (f : X ⟶ Y) :
    (botTopOrdinalSum.map f).hom = tensorHomOf f.1.hom f.2.hom :=
  (rfl)

/-- Under the inclusion into `AugmentedSimplexCategory`, `botTopOrdinalSum` acts on
morphisms as the monoidal tensor product of their included underlying morphisms. -/
lemma inclusion_map_botTopOrdinalSum_map {X Y : BotPreserving × TopPreserving} (f : X ⟶ Y) :
    inclusion.map (botTopOrdinalSum.map f).hom =
      inclusion.map f.1.hom ⊗ₘ inclusion.map f.2.hom :=
  inclusion_map_tensorHomOf f.1.hom f.2.hom

/-- Restricting the disjoint sum to its first block recovers the bottom-preserving map. -/
@[reassoc, simp]
lemma inl_comp_botTopOrdinalSum_map {X Y : BotPreserving × TopPreserving} (f : X ⟶ Y) :
    inl' X.1.obj X.2.obj ≫ (botTopOrdinalSum.map f).hom =
      f.1.hom ≫ inl' Y.1.obj Y.2.obj :=
  inl_comp_tensorHom (x₁ := WithInitial.of X.1.obj) (y₁ := WithInitial.of Y.1.obj)
    (x₂ := WithInitial.of X.2.obj) (y₂ := WithInitial.of Y.2.obj) f.1.hom f.2.hom

/-- Restricting the disjoint sum to its second block recovers the top-preserving map. -/
@[reassoc, simp]
lemma inr_comp_botTopOrdinalSum_map {X Y : BotPreserving × TopPreserving} (f : X ⟶ Y) :
    inr' X.1.obj X.2.obj ≫ (botTopOrdinalSum.map f).hom =
      f.2.hom ≫ inr' Y.1.obj Y.2.obj :=
  inr_comp_tensorHom (x₁ := WithInitial.of X.1.obj) (y₁ := WithInitial.of Y.1.obj)
    (x₂ := WithInitial.of X.2.obj) (y₂ := WithInitial.of Y.2.obj) f.1.hom f.2.hom

/-- A map between the output ordinals is the disjoint sum of two given maps
exactly when its restrictions to both blocks are those maps followed by the
respective inclusions. -/
lemma eq_botTopOrdinalSum_map_iff {X Y : BotPreserving × TopPreserving}
    (h : botTopOrdinalSum.obj X ⟶ botTopOrdinalSum.obj Y) (f : X ⟶ Y) :
    h = botTopOrdinalSum.map f ↔
      inl' X.1.obj X.2.obj ≫ h.hom = f.1.hom ≫ inl' Y.1.obj Y.2.obj ∧
      inr' X.1.obj X.2.obj ≫ h.hom = f.2.hom ≫ inr' Y.1.obj Y.2.obj := by
  constructor
  · rintro rfl
    exact ⟨inl_comp_botTopOrdinalSum_map f, inr_comp_botTopOrdinalSum_map f⟩
  · rintro ⟨hl, hr⟩
    apply WideSubcategory.hom_ext
    exact tensorObj_hom_ext
      (x := WithInitial.of X.1.obj) (y := WithInitial.of X.2.obj)
      (z := WithInitial.of (tensorObjOf Y.1.obj Y.2.obj)) h.hom
      (botTopOrdinalSum.map f).hom
      (hl.trans (inl_comp_botTopOrdinalSum_map f).symm)
      (hr.trans (inr_comp_botTopOrdinalSum_map f).symm)

section CutForgetBot

open Opposite TauCeti.AugmentedSimplexCategory
open scoped CategoryTheory.Prod

private lemma cutOrderHom_forgetBot {X Y : BotPreserving} (f : X ⟶ Y) :
    _root_.SimplexCategory.mkHom (cutOrderHom f.hom.toOrderHom) =
      eqToHom (by
        ext
        simp only [botPreservingToTopPreservingOp_obj, unop_op]
        omega) ≫
        tensorHomOf (𝟙 ⦋0⦌) (botPreservingToTopPreservingOp.map f).unop.hom ≫
        eqToHom (by
          ext
          simp only [botPreservingToTopPreservingOp_obj, unop_op]
          omega) := by
  refine mkHom_cutOrderHom_eq_tensorHomOf f.hom.toOrderHom _ _ _ _ (fun a k ↦ ?_)
    (fun b k ↦ ?_)
  · have ha : (a : ℕ) = 0 := by have := a.isLt; simp only [len_mk] at this; omega
    simp only [id_toOrderHom, OrderHom.id_coe, id_eq, ha]
    omega
  · simp only [botPreservingToTopPreservingOp_map_toOrderHom]
    have hadj : (k : ℕ) ≤ ((f.hom.toOrderHom.rightAdjoint _) b).val ↔
        (f.hom.toOrderHom k).val ≤ b.val :=
      Fin.le_def.symm.trans <|
        (OrderHom.le_rightAdjoint_iff f.hom.toOrderHom
          (BotPreserving.hom_toOrderHom_zero f) (x := b) (y := k)).trans Fin.le_def
    omega

/-- The cut interval of `forgetBot.obj X`, viewed in `AugmentedSimplexCategory`, equals
`ofCard 1 ⊗ inclusion.obj (botPreservingToTopPreservingOp.obj X).unop.obj`. -/
lemma inclusion_cut_obj_forgetBot (X : BotPreserving) :
    inclusion.obj (cut.obj (op (forgetBot.obj X))).obj =
      ofCard 1 ⊗ inclusion.obj (botPreservingToTopPreservingOp.obj X).unop.obj :=
  card_injective (by
    rw [card_inclusion_cut_obj]
    simp only [forgetBot_obj, card_tensorObj, card_ofCard,
      botPreservingToTopPreservingOp_obj, inclusion_obj, card_of]
    omega)

/-- The cut interval of `A ⊗ forgetBot.obj X` equals the disjoint ordinal sum of
`BotPreserving.mk A.card` and `(botPreservingToTopPreservingOp.obj X).unop`. -/
lemma cut_obj_tensorObj_forgetBot (A : AugmentedSimplexCategory) (X : BotPreserving) :
    cut.obj (op (A ⊗ forgetBot.obj X)) =
      botTopOrdinalSum.obj
        (BotPreserving.mk A.card, (botPreservingToTopPreservingOp.obj X).unop) := by
  apply WideSubcategory.ext; apply _root_.SimplexCategory.ext
  rw [cut_obj]
  dsimp only [unop_op, EndpointPreserving.mk, botTopOrdinalSum, len_mk, tensorObjOf]
  simp only [card_tensorObj, forgetBot_obj, card_of, botPreservingToTopPreservingOp_obj,
    Nat.add_assoc]

/-- Under `cut`, forgetting bottom preservation corresponds to left whiskering with the
singleton `ofCard 1` and passing to the right adjoint in `TopPreservingᵒᵖ`. -/
lemma inclusion_map_cut_map_forgetBot {X Y : BotPreserving} (f : X ⟶ Y) :
    inclusion.map (cut.map (forgetBot.map f).op).hom =
      eqToHom (inclusion_cut_obj_forgetBot Y) ≫
      (ofCard 1 ◁ inclusion.map (botPreservingToTopPreservingOp.map f).unop.hom) ≫
      eqToHom (inclusion_cut_obj_forgetBot X).symm := by
  have h := congrArg inclusion.map (cutOrderHom_forgetBot f)
  apply eq_of_heq
  refine (heq_of_eq ?_).trans ((heq_of_eq h).trans ?_)
  · rw [cut_map_hom, Quiver.Hom.unop_op]
    exact congrArg (fun k ↦ inclusion.map (_root_.SimplexCategory.mkHom (cutOrderHom k)))
      (forgetBot_map_toOrderHom f)
  · simp only [Functor.map_comp, eqToHom_map, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
      heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    rw [inclusion_map_tensorHomOf]
    exact heq_of_eq ((congrArg (· ⊗ₘ _) (inclusion.map_id ⦋0⦌)).trans
      (MonoidalCategory.id_tensorHom (ofCard 1) _))

/-- Left whiskering in `AugmentedSimplexCategory` on a `forgetBot` morphism becomes, under
`cut`, the disjoint ordinal sum with the bottom-preserving identity on `BotPreserving.mk A.card`
and the top-preserving adjoint `(botPreservingToTopPreservingOp.map f).unop`. -/
lemma cut_map_whiskerLeft_forgetBot (A : AugmentedSimplexCategory)
    {X Y : BotPreserving} (f : X ⟶ Y) :
    cut.map (A ◁ forgetBot.map f).op =
      eqToHom (cut_obj_tensorObj_forgetBot A Y) ≫
      botTopOrdinalSum.map
        (𝟙 (BotPreserving.mk A.card) ×ₘ (botPreservingToTopPreservingOp.map f).unop) ≫
      eqToHom (cut_obj_tensorObj_forgetBot A X).symm := by
  -- Reduce via the faithful embedding into `AugmentedSimplexCategory`.
  apply (wideSubcategoryInclusion preservesEndpoints ⋙ inclusion).map_injective
  -- Commute `cut` past `A ◁ _` and evaluate `cut` on `forgetBot.map f`.
  have h1 := inclusion_map_cut_map_whiskerLeft A (forgetBot.map f)
  have h2 := inclusion_map_cut_map_forgetBot f
  -- Merge the nested left whiskers `A ◁ (ofCard 1 ◁ _)` via `tensorLeft_tensor`.
  have ht' : (A ◁ (ofCard 1 ◁
      inclusion.map (botPreservingToTopPreservingOp.map f).unop.hom)) ≍
      ((A ⊗ ofCard 1) ◁ inclusion.map (botPreservingToTopPreservingOp.map f).unop.hom) :=
    (Functor.hcongr_hom (tensorLeft_tensor A (ofCard 1))
      (inclusion.map (botPreservingToTopPreservingOp.map f).unop.hom)).symm
  have hcard : A ⊗ ofCard 1 = inclusion.obj ⦋A.card⦌ :=
    card_injective (by simp only [card_tensorObj, card_ofCard, inclusion_obj, card_of])
  apply eq_of_heq
  refine (heq_of_eq h1).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (congr_arg_heq (fun k ↦ A ◁ k) h2).trans ?_
  simp only [whiskerLeft_comp, whiskerLeft_eqToHom, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine ht'.trans ?_
  refine (congr_arg_heq (fun X ↦ X ◁
    inclusion.map (botPreservingToTopPreservingOp.map f).unop.hom) hcard).trans ?_
  -- Identify the right-hand side with the image of `botTopOrdinalSum.map`.
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rw [Functor.comp_map, wideSubcategoryInclusion.map]
  exact heq_of_eq ((inclusion_map_botTopOrdinalSum_map
    (𝟙 (BotPreserving.mk A.card) ×ₘ (botPreservingToTopPreservingOp.map f).unop)).trans (by
      simp only [WideSubcategory.id_def]
      rw [inclusion.map_id, MonoidalCategory.id_tensorHom])).symm

end CutForgetBot

end TauCeti.SimplexCategory
