/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction.OrdinalSum
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing

/-!
# Adjoining a bottom vertex and endpoint gluing

Forgetting bottom preservation, prepending a fixed augmented ordinal, and
adjoining a new bottom vertex glues a fixed interval to the original pointed
ordinal. The interval has one more edge than the fixed ordinal has vertices.
The comparison is an equality of functors on arbitrary bottom-preserving maps.
It identifies the action of a nonempty negative path in the finite-ordinal
model of the walking adjunction with endpoint gluing.

Reuse Robin Carlier's ordinal sum in Mathlib and the bottom-vertex adjunction.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

open CategoryTheory MonoidalCategory Simplicial

namespace AugmentedSimplexCategory

open TauCeti.AugmentedSimplexCategory TauCeti.SimplexCategory
open _root_.SimplexCategory

private theorem gluing_obj (A : AugmentedSimplexCategory) (X : BotPreserving) :
    adjoinBot.obj (A ⊗ forgetBot.obj X) =
      EndpointGluing.intervalBot.obj (EndpointPreserving.mk (A.card + 1), X) := by
  rw [adjoinBot_obj, card_tensorObj, EndpointGluing.intervalBot_obj]
  apply congrArg BotPreserving.mk
  simp only [forgetBot_obj, card_of]
  omega

private theorem gluing_map_of_succ (A : SimplexCategory) {X Y : BotPreserving}
    (f : X ⟶ Y) (i : Fin (card ((.of A : AugmentedSimplexCategory) ⊗ forgetBot.obj X)))
    (h : card ((.of A : AugmentedSimplexCategory) ⊗ forgetBot.obj X) + 1 =
      A.len + 2 + X.obj.len + 1) :
    (toOrderHom (WithInitial.of A ◁ forgetBot.map f) i).val + 1 =
      ((EndpointGluing.map (𝟙 (TopPreserving.mk (A.len + 2))) f).toOrderHom
        (Fin.cast h i.succ)).val := by
  by_cases hi : i.val < A.len + 1
  · let j : Fin (A.len + 1) := ⟨i.val, hi⟩
    have ht := tensorHomOf_apply_castAdd (𝟙 A) f.hom j
    have hl := congrArg (fun k ↦ (k.toOrderHom ⟨i.val + 1, by dsimp; omega⟩).val)
      (EndpointGluing.gluingInl_map (𝟙 (TopPreserving.mk (A.len + 2))) f)
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      gluingInl_apply, Fin.val_mk] at hl
    rw [WideSubcategory.id_def, id_toOrderHom] at hl
    simp only [OrderHom.id_coe, id_eq] at hl
    convert hl.symm using 1
    · have he : i = (j.castAdd (X.obj.len + 1)).cast
          (Nat.succ_add A.len (X.obj.len + 1)) := Fin.ext rfl
      rw [he]
      -- rw cannot see the nonempty endpoints behind tensorObj and forgetBot.obj.
      erw [toOrderHom_of]
      exact congrArg (fun k ↦ k.val + 1) ht
    · congr 2
  · let j : Fin (X.obj.len + 1) := ⟨i.val - (A.len + 1), by
      have := i.isLt
      simp only [card_tensorObj, card_of, forgetBot_obj] at this
      omega⟩
    have ht := tensorHomOf_apply_natAdd (𝟙 A) f.hom j
    have hr := congrArg (fun k ↦ (k.toOrderHom j).val)
      (EndpointGluing.gluingInr_map (𝟙 (TopPreserving.mk (A.len + 2))) f)
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      gluingInr_apply, Fin.val_mk] at hr
    convert hr.symm using 1
    · have he : i = (j.natAdd (A.len + 1)).cast
          (Nat.succ_add A.len (X.obj.len + 1)) := by
        apply Fin.ext
        dsimp [j]
        omega
      rw [he]
      -- rw cannot see the nonempty endpoints behind tensorObj and forgetBot.obj.
      erw [toOrderHom_of]
      -- WithInitial.down of the whiskered map is tensorHomOf on the nonempty factors.
      calc
        _ = (((f.hom.toOrderHom j).natAdd (A.len + 1)).cast
            (Nat.succ_add A.len (Y.obj.len + 1)) |>.val) + 1 := by
          exact congrArg (fun k ↦ k.val + 1) ht
        _ = _ := by
          simp only [Fin.val_cast, Fin.val_natAdd]
          omega
    · congr 2
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_succ]
      dsimp only [j]
      omega

private theorem gluing_map_of_star {X Y : BotPreserving} (f : X ⟶ Y)
    (i : Fin (X.obj.len + 1))
    (h : X.obj.len + 1 + 1 = 1 + X.obj.len + 1) :
    (toOrderHom (WithInitial.star ◁ forgetBot.map f) i).val + 1 =
      ((EndpointGluing.map (𝟙 (TopPreserving.mk 1)) f).toOrderHom
        (Fin.cast h i.succ)).val := by
  have hr := congrArg (fun k ↦ (k.toOrderHom i).val)
    (EndpointGluing.gluingInr_map (𝟙 (TopPreserving.mk 1)) f)
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    gluingInr_apply, Fin.val_mk] at hr
  convert hr.symm using 1
  · rw [← forgetBot_map_toOrderHom f]
    -- Unfold Mathlib's empty left tensor case, which returns the second map.
    dsimp only [forgetBot, Functor.comp_obj, wideSubcategoryInclusion.obj, inclusion,
      WithInitial.incl, MonoidalCategoryStruct.whiskerLeft, tensorHom, Functor.comp_map,
      wideSubcategoryInclusion.map]
    -- rw does not identify the empty tensor endpoints with WithInitial.of.
    erw [toOrderHom_of]
    omega
  · congr 2
    apply Fin.ext
    simp [Nat.add_comm]

private theorem gluing_map (A : AugmentedSimplexCategory) {X Y : BotPreserving}
    (f : X ⟶ Y) :
    adjoinBot.map (A ◁ forgetBot.map f) =
      eqToHom (gluing_obj A X) ≫
        EndpointGluing.intervalBot.map (𝟙 (EndpointPreserving.mk (A.card + 1)), f) ≫
          eqToHom (gluing_obj A Y).symm := by
  apply (wideSubcategoryInclusion preservesBot).map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [wideSubcategoryInclusion.obj, wideSubcategoryInclusion.map]
  apply Hom.ext
  ext i : 2
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  -- Concrete simplex endpoints are hidden by the wide-category wrappers.
  erw [SimplexCategory.eqToHom_toOrderHom, SimplexCategory.eqToHom_toOrderHom]
  simp only [OrderEmbedding.toOrderHom_coe, OrderIso.coe_toOrderEmbedding,
    Fin.castOrderIso_apply]
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.cast_zero]
    rw [BotPreserving.hom_toOrderHom_zero, BotPreserving.hom_toOrderHom_zero]
    exact (Fin.cast_zero _).symm
  | succ i =>
    -- rw does not identify the included adjoinBot map with its underlying .hom.
    erw [adjoinBot_map_succ]
    apply Fin.ext
    simp only [Fin.val_succ, Fin.val_cast]
    rw [EndpointGluing.intervalBot_map_hom]
    cases A with
    | star => exact gluing_map_of_star f i _
    | of A =>
      exact gluing_map_of_succ A f i _

/-- Prepending an augmented ordinal and adjoining a bottom vertex glues a
fixed interval onto a bottom-preserving ordinal, including when the prepended
ordinal is empty. The interval's dimension is the cardinality plus one. -/
theorem forgetBot_comp_tensorLeft_comp_adjoinBot (A : AugmentedSimplexCategory) :
    forgetBot ⋙ tensorLeft A ⋙ adjoinBot =
      ((Functor.const BotPreserving).obj (EndpointPreserving.mk (A.card + 1))).prod'
        (𝟭 BotPreserving) ⋙ EndpointGluing.intervalBot := by
  refine CategoryTheory.Functor.ext (gluing_obj A) ?_
  intro X Y f
  exact gluing_map A f

end AugmentedSimplexCategory
