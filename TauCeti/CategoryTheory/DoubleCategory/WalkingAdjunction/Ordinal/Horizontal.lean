/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Whiskering
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Faithful
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Horizontal composition of positive walking-adjunction cells

The ordinal interpretation of horizontal composition is ordinal sum, with the
factor order reversed to match diagrammatic composition. Left whiskering acts
on the first ordinal block and fixes the second block. Together with right
whiskering, this determines the interpretation of arbitrary horizontal pasting.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal-sum inclusions and their joint extensionality in Mathlib.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits
open TauCeti.AugmentedSimplexCategory _root_.AugmentedSimplexCategory

private theorem unit_vertex (p : plus ⟶ plus)
    (i : Fin (plusOrdinal.obj (p ≫ 𝟙 plus)).card) :
    (toOrderHom (plusOrdinal.map (p ◁ unit)) i).val = i.val + 1 := by
  rw [plusOrdinal_map]
  simp only [Pseudofunctor.map₂_whisker_left,
    StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
  -- The Cat endpoint wrappers hide the concrete ordinal categories from ordinary rewriting.
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app,
    Cat.eqToHom_app, Cat.whiskerLeft_app, ordinalInterpretation_map₂_unit_app]
  -- Expose the concrete augmented-ordinal endpoints after Cat evaluation.
  change (toOrderHom (eqToHom _ ≫ adjoinBotAdjunction.unit.app (plusOrdinal.obj p) ≫
    eqToHom _) i).val = _
  simp only [toOrderHom_comp, OrderHom.comp_coe, Function.comp_apply]
  -- `erw` unfolds the evaluated functor endpoints to match the transport lemmas.
  erw [toOrderHom_eqToHom, toOrderHom_eqToHom, adjoinBotAdjunction_unit_app]
  -- Fin casts preserve values, and the unit inserts one new bottom vertex.
  rfl

private theorem emptyTo_vertex (n : ℕ) (p : plus ⟶ plus)
    (u : 𝟙 plus ⟶ (f ≫ g).loopPow n)
    (i : Fin (plusOrdinal.obj (p ≫ 𝟙 plus)).card) :
    (toOrderHom (plusOrdinal.map (p ◁ u)) i).val = n + i.val := by
  induction n with
  | zero =>
    have h0 : (f ≫ g).loopPow 0 = 𝟙 plus := Quiver.Path.loopPow_zero _
    have hu : u = @eqToHom (plus ⟶ plus) inferInstance _ _ h0.symm :=
      isInitialIdPlus.hom_ext _ _
    rw [hu, whiskerLeft_eqToHom p h0.symm]
    rw [eqToHom_map, toOrderHom_eqToHom]
    simp
  | succ n ih =>
    let q : plus ⟶ plus := (f ≫ g).loopPow n
    let v := isInitialIdPlus.to q
    have hs : q ≫ (f ≫ g) = (f ≫ g).loopPow (n + 1) :=
      (Quiver.Path.loopPow_succ _ _).symm
    have hu : u = v ≫ eqToHom (Strict.comp_id q).symm ≫
        (q ◁ unit) ≫ eqToHom hs :=
      isInitialIdPlus.hom_ext _ _
    rw [hu]
    simp only [whiskerLeft_comp, Functor.map_comp, whiskerLeft_eqToHom, eqToHom_map]
    rw [comp_whiskerLeft_symm]
    simp only [Functor.map_comp, Strict.associator_eqToIso, eqToIso.hom,
      eqToIso.inv, eqToHom_map, toOrderHom_comp, OrderHom.comp_coe,
      Function.comp_apply, toOrderHom_eqToHom, Fin.val_cast]
    rw [unit_vertex]
    simp only [Fin.val_cast]
    rw [ih]
    omega

/-- Left whiskering a cell from the empty path includes the right ordinal block.
The statement allows any such cell; initiality makes its choice immaterial. -/
theorem plusOrdinal_map_whiskerLeft_from_id (p q : plus ⟶ plus) (u : 𝟙 plus ⟶ q) :
    plusOrdinal.map (p ◁ u) =
      eqToHom (congrArg plusOrdinal.obj (Strict.comp_id p)) ≫
        inr (plusOrdinal.obj q) (plusOrdinal.obj p) ≫
          eqToHom (plusOrdinal_obj_comp p q).symm := by
  have hq : (f ≫ g).loopPow (plusOrdinal.obj q).card = q := by
    rw [← plusSimplex_obj_ofCard, ofCard_card, plusSimplex_obj_plusOrdinal_obj]
  apply _root_.AugmentedSimplexCategory.hom_ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  simp only [toOrderHom_comp, OrderHom.comp_coe, Function.comp_apply,
    toOrderHom_eqToHom, toOrderHom_inr_val, Fin.val_cast]
  have h := emptyTo_vertex (plusOrdinal.obj q).card p (u ≫ eqToHom hq.symm) i
  simp only [whiskerLeft_comp, Functor.map_comp, whiskerLeft_eqToHom,
    eqToHom_map, toOrderHom_comp, OrderHom.comp_coe, Function.comp_apply,
    toOrderHom_eqToHom, Fin.val_cast] at h
  exact h

/-- Right whiskering a cell from the empty path includes the left ordinal block. -/
theorem plusOrdinal_map_whiskerRight_from_id (p q : plus ⟶ plus) (u : 𝟙 plus ⟶ q) :
    plusOrdinal.map (u ▷ p) =
      eqToHom (congrArg plusOrdinal.obj (Strict.id_comp p)) ≫
        inl (plusOrdinal.obj p) (plusOrdinal.obj q) ≫
          eqToHom (plusOrdinal_obj_comp q p).symm := by
  have hu : plusOrdinal.map u = eqToHom plusOrdinal_obj_id ≫
      WithInitial.starInitial.to (plusOrdinal.obj q) := by
    rw [eq_comm, eqToHom_comp_iff]
    exact WithInitial.starInitial.hom_ext _ _
  rw [plusOrdinal_map_whiskerRight, hu]
  apply eq_of_heq
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff, inl]
  -- Mathlib defines the right unitor as Iso.refl in each ordinal constructor.
  have hr : (MonoidalCategory.rightUnitor (plusOrdinal.obj p)).inv =
      eqToHom (by cases plusOrdinal.obj p <;> rfl) := by
    cases plusOrdinal.obj p <;> rfl
  rw [hr]
  simp only [Category.assoc, heq_eqToHom_comp_iff]
  -- Removing the transports leaves the same whiskering of the unique map
  -- from the empty ordinal.
  rw [eqToHom_comp_heq_iff, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

/-- Left whiskering acts on the first ordinal block and fixes the second block,
including when any boundary is empty. -/
theorem plusOrdinal_map_whiskerLeft (r : plus ⟶ plus) {p q : plus ⟶ plus}
    (α : p ⟶ q) :
    plusOrdinal.map (r ◁ α) =
      eqToHom (plusOrdinal_obj_comp r p) ≫
        MonoidalCategory.whiskerRight (plusOrdinal.map α) (plusOrdinal.obj r) ≫
          eqToHom (plusOrdinal_obj_comp r q).symm := by
  let β := eqToHom (plusOrdinal_obj_comp r p).symm ≫
    plusOrdinal.map (r ◁ α) ≫ eqToHom (plusOrdinal_obj_comp r q)
  have hβ : β = MonoidalCategory.whiskerRight (plusOrdinal.map α) (plusOrdinal.obj r) := by
    apply tensorObj_hom_ext
    · rw [← tensorHom_id, inl_comp_tensorHom]
      have h := congrArg plusOrdinal.map (whisker_exchange (isInitialIdPlus.to r) α)
      simp only [Functor.map_comp, id_whiskerLeft, Strict.leftUnitor_eqToIso,
        eqToIso.hom, eqToIso.inv, Functor.map_comp, eqToHom_map,
        plusOrdinal_map_whiskerRight_from_id, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h
      dsimp only [β]
      rw [eqToHom_comp_iff] at h
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h
      rw [← Category.assoc, comp_eqToHom_iff] at h
      simpa only [Category.assoc] using h.symm
    · rw [← tensorHom_id, inr_comp_tensorHom, Category.id_comp]
      have h := congrArg (fun γ ↦ plusOrdinal.map (r ◁ γ))
        (isInitialIdPlus.hom_ext (isInitialIdPlus.to p ≫ α) (isInitialIdPlus.to q))
      simp only [whiskerLeft_comp, Functor.map_comp,
        plusOrdinal_map_whiskerLeft_from_id, Category.assoc] at h
      dsimp only [β]
      rw [eqToHom_comp_iff] at h
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h
      rw [← comp_eqToHom_iff] at h
      simpa only [Category.assoc] using h
  rw [eq_comm, eqToHom_comp_iff, comp_eqToHom_iff]
  simpa only [β, Category.assoc] using hβ.symm

/-- Positive horizontal pasting is ordinal sum in reversed factor order.
Both cells and all four boundary paths are arbitrary. -/
theorem plusOrdinal_map_whiskerRight_comp_whiskerLeft {p q r s : plus ⟶ plus}
    (α : p ⟶ q) (β : r ⟶ s) :
    plusOrdinal.map (α ▷ r ≫ q ◁ β) =
      eqToHom (plusOrdinal_obj_comp p r) ≫
        MonoidalCategory.tensorHom (plusOrdinal.map β) (plusOrdinal.map α) ≫
          eqToHom (plusOrdinal_obj_comp q s).symm := by
  rw [Functor.map_comp, plusOrdinal_map_whiskerRight, plusOrdinal_map_whiskerLeft,
    MonoidalCategory.tensorHom_def']
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Positive ordinal interpretation identifies the full horizontal-composition
functor with ordinal sum, with the two factors reversed. Empty paths are included. -/
theorem uncurry_precomposing_comp_plusOrdinal :
    Functor.uncurry.obj (precomposing plus plus plus) ⋙ plusOrdinal =
      (plusOrdinal.prod plusOrdinal) ⋙
        CategoryTheory.Prod.swap AugmentedSimplexCategory AugmentedSimplexCategory ⋙
          MonoidalCategory.tensor AugmentedSimplexCategory := by
  refine CategoryTheory.Functor.ext (fun p ↦ plusOrdinal_obj_comp p.1 p.2) ?_
  intro p q α
  exact plusOrdinal_map_whiskerRight_comp_whiskerLeft α.1 α.2

end TauCeti.WalkingAdjunction
