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
construction.

The underlying ordinal sum is Robin Carlier's monoidal structure on
`AugmentedSimplexCategory` in Mathlib; no new monotone-map construction is needed.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory of
  monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

open CategoryTheory Simplicial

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

open Opposite MonoidalCategory TauCeti.AugmentedSimplexCategory
open scoped CategoryTheory.Prod

private lemma cutOrderHom_forgetBot {X Y : BotPreserving} (f : X ⟶ Y) :
    _root_.SimplexCategory.mkHom (cutOrderHom f.hom.toOrderHom) =
      eqToHom (by ext; simp) ≫
        tensorHomOf (𝟙 ⦋0⦌) (botPreservingToTopPreservingOp.map f).unop.hom ≫
        eqToHom (by ext; simp) := by
  apply _root_.SimplexCategory.Hom.ext; ext j : 2
  -- Expose the monotone cut map underlying `SimplexCategory.mkHom`.
  erw [Hom.toOrderHom_mk]
  rw [eq_comm, eq_cutOrderHom_apply_iff]; intro k
  let j' : Fin ((⦋0⦌.len + 1) + (Y.obj.len + 1)) := j.cast (by dsimp; omega)
  have hj : j = j'.cast (by dsimp; omega) := rfl
  rw [hj, Fin.lt_def, Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc]
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    _root_.SimplexCategory.eqToHom_toOrderHom, OrderEmbedding.toOrderHom_coe,
    OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply, Fin.val_cast, Fin.cast_cast]
  cases j' using Fin.addCases with
  | left a =>
    have ha : (Fin.cast (by simp; omega) (a.castAdd (Y.obj.len + 1)) :
        Fin ((tensorObjOf ⦋0⦌ (botPreservingToTopPreservingOp.obj Y).unop.obj).len + 1)) =
        (a.castAdd (Y.obj.len + 1)).cast (Nat.succ_add ⦋0⦌.len (Y.obj.len + 1)) := Fin.ext rfl
    have hc := congrArg Fin.val (tensorHomOf_apply_castAdd (𝟙 ⦋0⦌)
      (botPreservingToTopPreservingOp.map f).unop.hom a)
    -- Reduce `botPreservingToTopPreservingOp` object wrappers inside the `Fin.cast` index.
    erw [ha, hc]
    have ha0 : (a : ℕ) = 0 := by have := a.isLt; simp only [len_mk] at this; omega
    simp only [Fin.val_cast, Fin.val_castAdd, id_toOrderHom, OrderHom.id_coe, id_eq, ha0]
    exact iff_of_false (Nat.not_lt_zero _) (Nat.not_lt_zero _)
  | right b =>
    have hb : (Fin.cast (by simp; omega) (b.natAdd (⦋0⦌.len + 1)) :
        Fin ((tensorObjOf ⦋0⦌ (botPreservingToTopPreservingOp.obj Y).unop.obj).len + 1)) =
        (b.natAdd (⦋0⦌.len + 1)).cast (Nat.succ_add ⦋0⦌.len (Y.obj.len + 1)) := Fin.ext rfl
    have hc := congrArg Fin.val (tensorHomOf_apply_natAdd (𝟙 ⦋0⦌)
      (botPreservingToTopPreservingOp.map f).unop.hom b)
    -- Reduce `botPreservingToTopPreservingOp` object wrappers inside the `Fin.cast` index.
    erw [hb, hc]
    simp only [Fin.val_cast, Fin.val_natAdd, len_mk, Nat.zero_add,
      botPreservingToTopPreservingOp_map_toOrderHom]
    have hadj := (OrderHom.le_rightAdjoint_iff f.hom.toOrderHom
      (BotPreserving.hom_toOrderHom_zero f) (x := b) (y := k))
    rw [Fin.le_def, Fin.le_def] at hadj
    exact ⟨fun hk ↦ by have := hadj.1 (by omega); omega,
      fun hk ↦ by have := hadj.2 (by omega); omega⟩

/-- Under `cut`, forgetting bottom preservation corresponds to left whiskering with the
singleton `ofCard 1` and passing to the right adjoint in `TopPreservingᵒᵖ`. -/
lemma inclusion_map_cut_map_forgetBot {X Y : BotPreserving} (f : X ⟶ Y) :
    inclusion.map (cut.map (forgetBot.map f).op).hom =
      eqToHom (by
        rw [← ofCard_card (inclusion.obj (cut.obj (op (forgetBot.obj Y))).obj),
          ← ofCard_card (ofCard 1 ⊗
            inclusion.obj (botPreservingToTopPreservingOp.obj Y).unop.obj)]
        simp [card_tensorObj, Nat.add_comm]) ≫
      (ofCard 1 ◁ inclusion.map (botPreservingToTopPreservingOp.map f).unop.hom) ≫
      eqToHom (by
        rw [← ofCard_card (ofCard 1 ⊗
            inclusion.obj (botPreservingToTopPreservingOp.obj X).unop.obj),
          ← ofCard_card (inclusion.obj (cut.obj (op (forgetBot.obj X))).obj)]
        simp [card_tensorObj, Nat.add_comm]) := by
  have h := congrArg inclusion.map (cutOrderHom_forgetBot f)
  apply eq_of_heq
  refine (heq_of_eq ?_).trans ((heq_of_eq h).trans ?_)
  · congr 1
    apply _root_.SimplexCategory.Hom.ext
    -- Unfold `cut.map`, `Hom.mk`, `forgetBot.map`, and `toOrderHom` on `WithInitial.of`.
    erw [cut_map_hom_toOrderHom, Hom.toOrderHom_mk, Quiver.Hom.unop_op, forgetBot_map_toOrderHom]
    rfl
  · simp only [Functor.map_comp, eqToHom_map, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
      heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    rfl

/-- Left whiskering in `AugmentedSimplexCategory` on a `forgetBot` morphism becomes, under
`cut`, the disjoint ordinal sum with the bottom-preserving identity on `BotPreserving.mk A.card`
and the top-preserving adjoint `(botPreservingToTopPreservingOp.map f).unop`. -/
lemma cut_map_whiskerLeft_forgetBot (A : AugmentedSimplexCategory)
    {X Y : BotPreserving} (f : X ⟶ Y) :
    cut.map (A ◁ forgetBot.map f).op =
      eqToHom (by
        apply WideSubcategory.ext; apply _root_.SimplexCategory.ext
        -- Normalize the cut cardinality of a tensor with a `forgetBot` object.
        change (A ⊗ forgetBot.obj Y).card = A.card + Y.obj.len + 1
        simp [card_tensorObj, Nat.add_assoc]) ≫
      botTopOrdinalSum.map
        (𝟙 (BotPreserving.mk A.card) ×ₘ (botPreservingToTopPreservingOp.map f).unop) ≫
      eqToHom (by
        apply WideSubcategory.ext; apply _root_.SimplexCategory.ext
        -- Normalize the cut cardinality of a tensor with a `forgetBot` object.
        change A.card + X.obj.len + 1 = (A ⊗ forgetBot.obj X).card
        simp [card_tensorObj, Nat.add_assoc]) := by
  let I : EndpointPreserving ⥤ AugmentedSimplexCategory :=
    wideSubcategoryInclusion _ ⋙ inclusion
  have : I.Faithful := inferInstanceAs (wideSubcategoryInclusion _ ⋙ inclusion).Faithful
  apply I.map_injective
  have h1 := inclusion_map_cut_map_whiskerLeft A (forgetBot.map f)
  have h2 := inclusion_map_cut_map_forgetBot f
  have ht := Functor.congr_hom (tensorLeft_tensor A (ofCard 1))
    (inclusion.map (botPreservingToTopPreservingOp.map f).unop.hom)
  -- Expose `tensorLeft`'s action as monoidal left whiskering.
  change (A ⊗ ofCard 1) ◁ inclusion.map (botPreservingToTopPreservingOp.map f).unop.hom =
    eqToHom _ ≫
      (A ◁ (ofCard 1 ◁ inclusion.map (botPreservingToTopPreservingOp.map f).unop.hom)) ≫
      eqToHom _ at ht
  have ht' : (A ◁ (ofCard 1 ◁
      inclusion.map (botPreservingToTopPreservingOp.map f).unop.hom)) ≍
      ((A ⊗ ofCard 1) ◁ inclusion.map (botPreservingToTopPreservingOp.map f).unop.hom) := by
    have hs := heq_of_eq ht.symm
    simpa only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff] using hs
  have hcard : A ⊗ ofCard 1 = inclusion.obj ⦋A.card⦌ := by
    rw [← ofCard_card (A ⊗ ofCard 1)]; simp [card_tensorObj]
  apply eq_of_heq
  refine (heq_of_eq h1).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (congr_arg_heq (fun k ↦ A ◁ k) h2).trans ?_
  simp only [whiskerLeft_comp, whiskerLeft_eqToHom, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine ht'.trans ?_
  refine (congr_arg_heq (fun X ↦ X ◁
    inclusion.map (botPreservingToTopPreservingOp.map f).unop.hom) hcard).trans ?_
  -- Expand `I.map` on the RHS composite and strip boundary `eqToHom` transports.
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rfl

end CutForgetBot

end TauCeti.SimplexCategory
