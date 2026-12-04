/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Negative
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Mixed
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.BotLeft
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.TopOrdinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.DisjointSum
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction.OrdinalSum
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Horizontal composition of mixed walking-adjunction cells to negative cells

Horizontal composition of a negative-to-positive cell and a positive-to-negative
cell lands in negative endomorphisms. Under the cut duality from opposite
augmented simplices to endpoint-preserving simplices, this composition is
identified with disjoint ordinal sum `botTopOrdinalSum`, with the two factors
swapped to match diagrammatic pasting. Composing further with `uncut` gives the
corresponding functor identification in the opposite augmented simplex category.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
* P. Gabriel and M. Zisman, *Calculus of fractions and homotopy theory*,
  chapter III, §1.1.

Reuse Robin Carlier's ordinal sum in Mathlib through its endpoint-preserving
restrictions, together with Gabriel–Zisman cut duality and cell reversal.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Opposite Simplicial Quiver
open TauCeti.AugmentedSimplexCategory TauCeti.SimplexCategory
open _root_.AugmentedSimplexCategory _root_.SimplexCategory
open scoped CategoryTheory.Prod

section Helpers

private lemma augmented_eq_of_card {A B : AugmentedSimplexCategory} (h : A.card = B.card) :
    A = B := by
  rw [← ofCard_card A, ← ofCard_card B, h]

private lemma associator_hom_eq_eqToHom (X Y Z : AugmentedSimplexCategory) :
    (α_ X Y Z).hom = eqToHom (augmented_eq_of_card (by
      simp only [card_tensorObj, Nat.add_assoc])) := by
  cases X <;> cases Y <;> cases Z <;> rfl

private lemma leftUnitor_hom_eq_eqToHom (X : AugmentedSimplexCategory) :
    (λ_ X).hom = eqToHom (augmented_eq_of_card (by
      -- Unfold `𝟙_ AugmentedSimplexCategory` to `WithInitial.star`.
      erw [card_tensorObj, card_star, Nat.zero_add])) := by
  cases X <;> rfl

private lemma star_whiskerLeft_eq {X Y : AugmentedSimplexCategory} (φ : X ⟶ Y) :
    .star ◁ φ =
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, card_star, Nat.zero_add])) ≫
        φ ≫
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, card_star, Nat.zero_add])) := by
  have hnat := heq_of_eq (leftUnitor_naturality φ)
  -- Unfold `(λ_ _).hom` before eliminating `eqToHom`s.
  erw [leftUnitor_hom_eq_eqToHom, leftUnitor_hom_eq_eqToHom] at hnat
  apply eq_of_heq
  simp only [comp_eqToHom_heq_iff, heq_eqToHom_comp_iff] at hnat
  -- Match `.star ◁ φ` with `𝟙_ AugmentedSimplexCategory ◁ φ`.
  change 𝟙_ AugmentedSimplexCategory ◁ φ ≍ _
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact hnat

private lemma whiskerLeft_whiskerRight (X : AugmentedSimplexCategory)
    {Y Z : AugmentedSimplexCategory} (h : Y ⟶ Z) (W : AugmentedSimplexCategory) :
    (X ◁ h) ▷ W =
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, Nat.add_assoc])) ≫
        (X ◁ (h ▷ W)) ≫
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, Nat.add_assoc])) := by
  have hnat := heq_of_eq (associator_naturality_middle X h W)
  rw [associator_hom_eq_eqToHom, associator_hom_eq_eqToHom] at hnat
  apply eq_of_heq
  simp only [comp_eqToHom_heq_iff, heq_eqToHom_comp_iff] at hnat
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact hnat

private lemma whiskerRight_whiskerRight {X Y : AugmentedSimplexCategory} (h : X ⟶ Y)
    (Z W : AugmentedSimplexCategory) :
    (h ▷ Z) ▷ W =
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, Nat.add_assoc])) ≫
        (h ▷ (Z ⊗ W)) ≫
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, Nat.add_assoc])) := by
  have hnat := heq_of_eq (associator_naturality_left h Z W)
  rw [associator_hom_eq_eqToHom, associator_hom_eq_eqToHom] at hnat
  apply eq_of_heq
  simp only [comp_eqToHom_heq_iff, heq_eqToHom_comp_iff] at hnat
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact hnat

private lemma cut_map_sigma_zero_eq_whisker :
    inclusion.map (cut.map (inclusion.map (SimplexCategory.σ (0 : Fin 1))).op).hom =
      ofCard 1 ◁ (WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1) := by
  have h := Functor.congr_hom
    (congrArg (· ⋙ wideSubcategoryInclusion _) inclusion_op_comp_cut)
    (SimplexCategory.σ (0 : Fin 1)).op
  dsimp only [Functor.comp_map] at h
  rw [II.toEndpointPreserving_map_σ_op] at h
  have hcut : (cut.map (inclusion.map (SimplexCategory.σ (0 : Fin 1))).op).hom =
      SimplexCategory.δ (1 : Fin 3) := by
    apply eq_of_heq
    refine (heq_of_eq h).trans ?_
    erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    exact heq_of_eq (EndpointPreserving.δ_hom 0)
  have hR : ofCard 1 ◁ (WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1) =
      inclusion.map (SimplexCategory.δ (1 : Fin 3)) := by
    have h1 : WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1 = inr (ofCard 1) (ofCard 1) := by
      rw [inr]; exact (Category.id_comp _).symm
    rw [h1]
    apply _root_.AugmentedSimplexCategory.hom_ext; ext i : 2
    -- Unfold `toOrderHom` on the tensor sum and `inclusion.map` on `SimplexCategory.δ 1`.
    erw [toOrderHom_of, toOrderHom_inclusion_map]
    cases i using Fin.cases with
    | zero => decide
    | succ j =>
      have hj : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      subst hj; decide
  exact (congrArg inclusion.map hcut).trans hR.symm

private lemma f_comp_swapPath (a : plus ⟶ plus) : f ≫ swapPath a = a ≫ f := by
  apply WalkingAdjunctionQuiver.length_injective
  -- Unfold `≫` (`Path.comp`) and `swap` endpoints to path lengths.
  erw [Path.length_comp, Path.length_comp, length_f, length_swapPath]
  omega

private lemma swapPath_comp_g (a : plus ⟶ plus) : swapPath a ≫ g = g ≫ a := by
  apply WalkingAdjunctionQuiver.length_injective
  -- Unfold `≫` (`Path.comp`) and `swap` endpoints to path lengths.
  erw [Path.length_comp, Path.length_comp, length_g, length_swapPath]
  omega

private lemma card_plusOrdinal_f_swapPath (q : plus ⟶ minus) :
    (plusOrdinal.obj (f ≫ swapPath q)).card = (botOrdinal.obj q).obj.len + 1 := by
  have hq := congrArg Path.length (loopPow_comp_f_botOrdinal_obj q)
  -- Unfold `≫` and `loopPow` lengths inside `hq`.
  erw [Path.length_comp, Path.length_loopPow, Path.length_comp] at hq
  have hlen : Path.length (f ≫ swapPath q) = 2 * ((botOrdinal.obj q).obj.len + 1) := by
    -- Unfold `≫` and `swap` endpoints to path lengths.
    erw [Path.length_comp, length_f, length_swapPath, ← hq]
    simp only [length_f, length_g]
    omega
  have hp : f ≫ swapPath q = (f ≫ g).loopPow ((botOrdinal.obj q).obj.len + 1) := by
    apply WalkingAdjunctionQuiver.length_injective
    -- Unfold `≫` and `loopPow` to compare lengths.
    erw [hlen, Path.length_loopPow, Path.length_comp]
    simp only [length_f, length_g]
    omega
  -- Reduce exchanged endpoints to apply `plusOrdinal_obj_loopPow`.
  erw [hp, plusOrdinal_obj_loopPow]
  exact card_ofCard _

private lemma cut_f_swapPath_eq (q : plus ⟶ minus) :
    inclusion.obj (cut.obj (op (plusOrdinal.obj (f ≫ swapPath q)))).obj =
      forgetBot.obj (botOrdinal.obj q) ⊗ ofCard 1 :=
  augmented_eq_of_card (by
    rw [card_tensorObj]
    exact congrArg (· + 1) (card_plusOrdinal_f_swapPath q))

private lemma tensor_ofCard_one_comm (A : AugmentedSimplexCategory) :
    A ⊗ ofCard 1 = ofCard 1 ⊗ A :=
  augmented_eq_of_card (by simp [card_tensorObj, Nat.add_comm])

private lemma reassoc_unit_diagram (A B : AugmentedSimplexCategory) :
    B ◁ ((ofCard 1 ◁ (WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1)) ▷ A) =
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, card_star]; omega)) ≫
      ((ofCard 1 ◁ (B ◁ (WithInitial.starInitial.to (ofCard 1) ▷ A))) ▷ ofCard 1) ≫
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj]; omega)) := by
  let O := ofCard 1
  let u := WithInitial.starInitial.to O
  have h1 := whiskerLeft_whiskerRight O (u ▷ O) A
  have h2 := whiskerRight_whiskerRight u O A
  have h3 : u ▷ (A ⊗ O) =
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, Nat.add_assoc])) ≫
        ((u ▷ A) ▷ O) ≫
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, Nat.add_assoc])) :=
    (conj_eqToHom_iff_heq' _ _ _ _).mpr
      ((conj_eqToHom_iff_heq' _ _ _ _).mp (whiskerRight_whiskerRight u A O)).symm
  have h4 : O ◁ (u ▷ A) ▷ O =
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, Nat.add_assoc])) ≫
        (O ◁ (u ▷ A)) ▷ O ≫
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, Nat.add_assoc])) :=
    (conj_eqToHom_iff_heq' _ _ _ _).mpr
      ((conj_eqToHom_iff_heq' _ _ _ _).mp (whiskerLeft_whiskerRight O (u ▷ A) O)).symm
  have h5 := ((conj_eqToHom_iff_heq' _ _ _ _).mp
    (whiskerLeft_whiskerRight B (O ◁ (u ▷ A)) O)).symm
  have h6 := (Functor.hcongr_hom
    (congrArg (· ⋙ tensorRight O) (tensorLeft_tensor B O)) (u ▷ A)).symm
  have h7 := Functor.hcongr_hom
    (congrArg (· ⋙ tensorRight O) (tensorLeft_tensor O B)) (u ▷ A)
  apply eq_of_heq
  refine (congr_arg_heq (fun k ↦ B ◁ k) h1).trans ?_
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (congr_arg_heq (fun k ↦ B ◁ (O ◁ k)) h2).trans ?_
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (congr_arg_heq (fun T ↦ B ◁ (O ◁ (u ▷ T))) (tensor_ofCard_one_comm A).symm).trans ?_
  refine (congr_arg_heq (fun k ↦ B ◁ (O ◁ k)) h3).trans ?_
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (congr_arg_heq (fun k ↦ B ◁ k) h4).trans ?_
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine h5.trans ?_
  refine h6.trans ?_
  refine (congr_arg_heq (fun T ↦ (T ◁ (u ▷ A)) ▷ O) (tensor_ofCard_one_comm B)).trans ?_
  refine h7.trans ?_
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact HEq.rfl

private lemma whiskerLeft_whiskerLeft_whiskerRight_heq {x y z w v : WalkingAdjunction}
    (u : x ⟶ y) (a : y ⟶ z) {η₀ η₁ : z ⟶ w} (η : η₀ ⟶ η₁) (b : w ⟶ v) :
    u ◁ ((a ◁ η) ▷ b) ≍ ((u ≫ a) ◁ η) ▷ b := by
  have hwa : u ◁ (a ◁ η) ▷ b ≍ (u ◁ (a ◁ η)) ▷ b := by
    have h := heq_of_eq (Bicategory.whisker_assoc u (a ◁ η) b).symm
    -- Strip `Bicategory.associator` inside `whisker_assoc`.
    erw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff] at h
    exact h
  have hcw : (u ◁ (a ◁ η)) ▷ b ≍ ((u ≫ a) ◁ η) ▷ b := by
    have h := heq_of_eq (congrArg (fun k ↦ k ▷ b) (Bicategory.comp_whiskerLeft u a η).symm)
    -- Strip `Bicategory.associator` inside `_ ▷ b`.
    erw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight,
      Bicategory.eqToHom_whiskerRight, Bicategory.eqToHom_whiskerRight,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff] at h
    exact h
  exact hwa.trans hcw

private lemma comp_whiskerLeft_whiskerRight_comp_heq {x y z w v : WalkingAdjunction}
    (l : x ⟶ y) (f₀ : y ⟶ z) {η₀ η₁ : z ⟶ w} (η : η₀ ⟶ η₁) (g₀ : w ⟶ v) (r' : v ⟶ v) :
    ((l ≫ f₀) ◁ η) ▷ (g₀ ≫ r') ≍ (l ◁ ((f₀ ◁ η) ▷ g₀)) ▷ r' := by
  have hcl : ((l ≫ f₀) ◁ η) ▷ (g₀ ≫ r') ≍ (l ◁ (f₀ ◁ η)) ▷ (g₀ ≫ r') := by
    have h := heq_of_eq (congrArg (fun k ↦ k ▷ (g₀ ≫ r'))
      (Bicategory.comp_whiskerLeft l f₀ η))
    -- Strip `Bicategory.associator` inside `_ ▷ (g₀ ≫ r')`.
    erw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight,
      Bicategory.eqToHom_whiskerRight, Bicategory.eqToHom_whiskerRight,
      heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at h
    exact h
  have hwr : (l ◁ (f₀ ◁ η)) ▷ (g₀ ≫ r') ≍ ((l ◁ (f₀ ◁ η)) ▷ g₀) ▷ r' := by
    have h := heq_of_eq (Bicategory.whiskerRight_comp (l ◁ (f₀ ◁ η)) g₀ r')
    -- Strip `Bicategory.associator` inside `whiskerRight_comp`.
    erw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at h
    exact h
  have hwa2 : ((l ◁ (f₀ ◁ η)) ▷ g₀) ▷ r' ≍ (l ◁ ((f₀ ◁ η) ▷ g₀)) ▷ r' := by
    have h := heq_of_eq (congrArg (fun k ↦ k ▷ r') (Bicategory.whisker_assoc l (f₀ ◁ η) g₀))
    -- Strip `Bicategory.associator` inside `_ ▷ r'`.
    erw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight,
      Bicategory.eqToHom_whiskerRight, Bicategory.eqToHom_whiskerRight,
      heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at h
    exact h
  exact (hcl.trans hwr).trans hwa2

private lemma f_whiskerLeft_dualCell_unit (l r' : plus ⟶ plus) :
    f ◁ dualCell ((l ◁ unit) ▷ (r' ≫ f)) =
      eqToHom (by
        simp only [swapPath_comp, swapPath_f, swapPath_g, Category.assoc]
        -- Unfold `swapPath` endpoints for `f_comp_swapPath` and `swapPath_comp_g`.
        erw [swapPath_comp_g, ← Category.assoc f (swapPath l), f_comp_swapPath, Category.assoc]
        rfl) ≫
        ((l ◁ ((f ◁ counit) ▷ g)) ▷ r') ≫
      eqToHom (by
        simp only [swapPath_comp, swapPath_f, Category.id_comp, Category.assoc]
        -- Unfold `swapPath` endpoints for `f_comp_swapPath` and `swapPath_comp_g`.
        erw [swapPath_comp_g, ← Category.assoc f (swapPath l), f_comp_swapPath, Category.assoc]
        rfl) := by
  rw [dualCell_whiskerRight, dualCell_whiskerLeft, dualCell_unit]
  apply eq_of_heq
  -- Push outer `f ◁`, `▷ swapPath (r' ≫ f)`, and `swapPath l ◁` through `eqToHom` transports.
  repeat (first
    | erw [Bicategory.comp_whiskerRight]
    | erw [Bicategory.eqToHom_whiskerRight]
    | erw [Bicategory.whiskerLeft_comp]
    | erw [Bicategory.whiskerLeft_eqToHom])
  -- Strip remaining `Bicategory` `eqToHom` boundary transports across `swap` endpoints.
  repeat (first
    | erw [eqToHom_comp_heq_iff]
    | erw [comp_eqToHom_heq_iff]
    | erw [heq_eqToHom_comp_iff]
    | erw [heq_comp_eqToHom_iff])
  refine (congr_arg_heq (fun x ↦ f ◁ (swapPath l ◁ counit) ▷ x)
    (by
      -- Unfold `swapPath` on `r' ≫ f` across `swap` endpoints.
      erw [swapPath_comp, swapPath_f]; rfl :
      swapPath (r' ≫ f) = swapPath r' ≫ g)).trans ?_
  refine (whiskerLeft_whiskerLeft_whiskerRight_heq
    f (swapPath l) counit (swapPath r' ≫ g)).trans ?_
  refine (congr_arg_heq (fun p ↦ (p ◁ counit) ▷ (swapPath r' ≫ g)) (f_comp_swapPath l)).trans ?_
  refine (congr_arg_heq (fun q ↦ ((l ≫ f) ◁ counit) ▷ q) (swapPath_comp_g r')).trans ?_
  exact comp_whiskerLeft_whiskerRight_comp_heq l f counit g r'

private lemma f_whiskerLeft_dualCell_counit (l' : plus ⟶ plus) (r : minus ⟶ minus) :
    f ◁ dualCell (((l' ≫ f) ◁ counit) ▷ r) =
      eqToHom (by
        simp only [swapPath_comp, swapPath_f, Category.id_comp, Category.assoc]
        -- Unfold `swapPath` endpoints and re-associate `≫` across `swap`.
        erw [← Category.assoc f (swapPath l'), f_comp_swapPath]
        repeat erw [Category.assoc]
        -- Collapse `𝟙 plus ≫ swapPath r` across `swap` endpoints.
        erw [Category.id_comp]
        rfl) ≫
        (((l' ≫ f ≫ g) ◁ unit) ▷ swapPath r) ≫
      eqToHom (by
        simp only [swapPath_comp, swapPath_f, swapPath_g, Category.assoc]
        -- Unfold `swapPath` endpoints and re-associate `≫` across `swap`.
        erw [← Category.assoc f (swapPath l'), f_comp_swapPath]
        repeat erw [Category.assoc]
        rfl) := by
  rw [dualCell_whiskerRight, dualCell_whiskerLeft, dualCell_counit]
  apply eq_of_heq
  -- Push outer `f ◁`, `▷ swapPath r`, and `swapPath (l' ≫ f) ◁` through `eqToHom` transports.
  repeat (first
    | erw [Bicategory.comp_whiskerRight]
    | erw [Bicategory.eqToHom_whiskerRight]
    | erw [Bicategory.whiskerLeft_comp]
    | erw [Bicategory.whiskerLeft_eqToHom])
  -- Strip remaining `Bicategory` `eqToHom` boundary transports across `swap` endpoints.
  repeat (first
    | erw [eqToHom_comp_heq_iff]
    | erw [comp_eqToHom_heq_iff]
    | erw [heq_eqToHom_comp_iff]
    | erw [heq_comp_eqToHom_iff])
  refine (whiskerLeft_whiskerLeft_whiskerRight_heq
    f (swapPath (l' ≫ f)) unit (swapPath r)).trans ?_
  have hf : f ≫ swapPath (l' ≫ f) = l' ≫ f ≫ g := by
    apply WalkingAdjunctionQuiver.length_injective
    -- Unfold `≫`, `swapPath`, `f`, and `g` to path lengths.
    repeat erw [Path.length_comp]
    repeat erw [length_swapPath]
    repeat erw [Path.length_comp]
    repeat erw [length_f]
    omega
  exact congr_arg_heq (fun p ↦ (p ◁ unit) ▷ swapPath r) hf

private lemma reassoc_counit_succ_diagram (A B : AugmentedSimplexCategory) :
    ((ofCard 1 ⊗ B) ◁ (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ (A ⊗ ofCard 1))) =
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, card_ofCard]; omega)) ≫
      ((ofCard 1 ◁ (B ◁ (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ A))) ▷ ofCard 1) ≫
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, card_ofCard]; omega)) := by
  let s := inclusion.map (SimplexCategory.σ (0 : Fin 1))
  have h1 := ((conj_eqToHom_iff_heq' _ _ _ _).mp
    (whiskerLeft_whiskerRight (ofCard 1) (B ◁ (s ▷ A)) (ofCard 1))).symm
  have h2 : B ◁ s ▷ A ▷ ofCard 1 =
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, card_ofCard]; omega)) ≫
        (B ◁ s ▷ A) ▷ ofCard 1 ≫
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, card_ofCard]; omega)) :=
    (conj_eqToHom_iff_heq' _ _ _ _).mpr
      ((conj_eqToHom_iff_heq' _ _ _ _).mp (whiskerLeft_whiskerRight B (s ▷ A) (ofCard 1))).symm
  have h3 : s ▷ (A ⊗ ofCard 1) =
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, card_ofCard]; omega)) ≫
        (s ▷ A) ▷ ofCard 1 ≫
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, card_ofCard]; omega)) :=
    (conj_eqToHom_iff_heq' _ _ _ _).mpr
      ((conj_eqToHom_iff_heq' _ _ _ _).mp (whiskerRight_whiskerRight s A (ofCard 1))).symm
  have h4 := Functor.hcongr_hom (tensorLeft_tensor (ofCard 1) B) (s ▷ (A ⊗ ofCard 1))
  apply eq_of_heq
  refine h4.trans ?_
  refine (congr_arg_heq (fun k ↦ ofCard 1 ◁ (B ◁ k)) h3).trans ?_
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (congr_arg_heq (fun k ↦ ofCard 1 ◁ k) h2).trans ?_
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine h1.trans ?_
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact HEq.rfl

end Helpers

/-! ### Objects and right whiskering -/

/-- Under cut duality, the negative endomorphism ordinal of a mixed composite
`p ≫ q` is the disjoint ordinal sum of `botOrdinal.obj q` and `topOrdinal.obj p`. -/
theorem cut_minusOrdinal_obj_comp (p : minus ⟶ plus) (q : plus ⟶ minus) :
    cut.obj (minusOrdinal.obj (p ≫ q)) =
      botTopOrdinalSum.obj (botOrdinal.obj q, topOrdinal.obj p) := by
  have hp := congrArg Path.length (loopPow_comp_g_topOrdinal_obj p)
  have hq := congrArg Path.length (loopPow_comp_f_botOrdinal_obj q)
  -- Unfold `≫` and `loopPow` lengths across `WalkingAdjunction`.
  erw [Path.length_comp, Path.length_loopPow, Path.length_comp] at hp
  erw [Path.length_comp, Path.length_loopPow, Path.length_comp] at hq
  simp only [length_g, length_f] at hp hq
  have hcard : (plusOrdinal.obj (swapPath (p ≫ q))).card =
      (botOrdinal.obj q).obj.len + (topOrdinal.obj p).obj.len + 1 := by
    have hl := length_plusSimplex_obj (plusOrdinal.obj (swapPath (p ≫ q)))
    -- Unfold `≫` and `swapPath` lengths across `WalkingAdjunction`.
    erw [plusSimplex_obj_plusOrdinal_obj, length_swapPath, Path.length_comp, ← hp, ← hq] at hl
    omega
  apply WideSubcategory.ext; apply _root_.SimplexCategory.ext
  -- Match the underlying simplex length of `cut` with `botTopOrdinalSum`.
  change (plusOrdinal.obj (swapPath (p ≫ q))).card =
    (botOrdinal.obj q).obj.len + (topOrdinal.obj p).obj.len + 1
  exact hcard

/-- Right whiskering a mixed-to-negative composite acts on the second (top-preserving)
factor of the disjoint ordinal sum and fixes the bottom-preserving factor. -/
theorem cut_minusOrdinal_map_whiskerRight {p q : minus ⟶ plus} (α : p ⟶ q)
    (r : plus ⟶ minus) :
    cut.map (minusOrdinal.map (α ▷ r)) =
      eqToHom (cut_minusOrdinal_obj_comp p r) ≫
        botTopOrdinalSum.map (𝟙 (botOrdinal.obj r) ×ₘ topOrdinal.map α) ≫
          eqToHom (cut_minusOrdinal_obj_comp q r).symm := by
  let r' : plus ⟶ plus := (f ≫ g).loopPow (botOrdinal.obj r).obj.len
  have hr : swapPath r = g ≫ r' := by
    apply WalkingAdjunctionQuiver.length_injective
    have hq := congrArg Path.length (loopPow_comp_f_botOrdinal_obj r)
    -- Unfold `≫`, `loopPow`, and `swapPath` lengths across `WalkingAdjunction`.
    erw [length_swapPath, Path.length_comp, Path.length_loopPow, Path.length_comp, ← hq,
      Path.length_comp, Path.length_loopPow, Path.length_comp]
    repeat erw [length_f]
    omega
  have hr' : BotPreserving.mk (plusOrdinal.obj r').card = botOrdinal.obj r := by
    apply WideSubcategory.ext; apply _root_.SimplexCategory.ext
    simp [r', plusOrdinal_obj_loopPow, card_ofCard]
  have hmap : minusOrdinal.map (α ▷ r) = (plusOrdinal.map (dualCell (α ▷ r))).op :=
    Quiver.Hom.unop_inj (minusOrdinal_map _)
  have hhr : cut.map (plusOrdinal.map (dualCell α ▷ swapPath r)).op ≍
      cut.map (plusOrdinal.map (dualCell α ▷ (g ≫ r'))).op :=
    congr_arg_heq (fun x : minus ⟶ plus ↦
      cut.map (plusOrdinal.map (dualCell α ▷ x)).op) hr
  have hrhs := cut_map_whiskerLeft_forgetBot (plusOrdinal.obj r') (botOrdinal.map (dualCell α))
  rw [hmap, dualCell_whiskerRight]
  -- Push `cut.map` and `plusOrdinal.map` through `dualCell_whiskerRight` transports.
  let G : (plus ⟶ plus)ᵒᵖ ⥤ EndpointPreserving := plusOrdinal.op ⋙ cut
  change G.map (eqToHom _ ≫ (dualCell α ▷ swapPath r) ≫ eqToHom _).op = _
  erw [op_comp, op_comp, eqToHom_op, eqToHom_op, G.map_comp, G.map_comp,
    eqToHom_map, eqToHom_map]
  apply eq_of_heq
  -- Strip `EndpointPreserving` boundary transports across `WideSubcategory`.
  erw [Category.assoc, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine hhr.trans ?_
  -- Apply `plusOrdinal_map_whiskerRight_g_comp` at `dualCell α ▷ (g ≫ r')`.
  erw [plusOrdinal_map_whiskerRight_g_comp, op_comp, op_comp, eqToHom_op, eqToHom_op,
    cut.map_comp, cut.map_comp, eqToHom_map, eqToHom_map,
    Category.assoc, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (heq_of_eq hrhs).trans ?_
  -- Strip remaining `EndpointPreserving` transports before `botTopOrdinalSum` congruence.
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact congr_arg_heq
    (fun X : BotPreserving ↦ botTopOrdinalSum.map (𝟙 X ×ₘ topOrdinal.map α)) hr'

/-! ### Left whiskering -/

private lemma cut_map_plusOrdinal_whiskerLeft_f_dualCell_unit
    (l r' : plus ⟶ plus) :
    inclusion.map (cut.map (plusOrdinal.map (f ◁ dualCell ((l ◁ unit) ▷ (r' ≫ f)))).op).hom =
      eqToHom (cut_f_swapPath_eq ((l ≫ 𝟙 plus) ≫ (r' ≫ f))) ≫
      (forgetBot.map (botOrdinal.map ((l ◁ unit) ▷ (r' ≫ f))) ▷ ofCard 1) ≫
      eqToHom (cut_f_swapPath_eq ((l ≫ (f ≫ g)) ≫ (r' ≫ f))).symm := by
  let C : AugmentedSimplexCategoryᵒᵖ ⥤ AugmentedSimplexCategory :=
    cut ⋙ wideSubcategoryInclusion _ ⋙ inclusion
  let F : (plus ⟶ plus)ᵒᵖ ⥤ AugmentedSimplexCategory := plusOrdinal.op ⋙ C
  have hL : F.map (f ◁ dualCell ((l ◁ unit) ▷ (r' ≫ f))).op ≍
      F.map ((l ◁ ((f ◁ counit) ▷ g)) ▷ r').op := by
    have h := heq_of_eq (congrArg (fun γ ↦ F.map γ.op) (f_whiskerLeft_dualCell_unit l r'))
    erw [op_comp, op_comp, eqToHom_op, eqToHom_op, F.map_comp, F.map_comp,
      eqToHom_map, eqToHom_map, heq_comp_eqToHom_iff, heq_eqToHom_comp_iff] at h
    exact h
  have hmid : F.map ((l ◁ ((f ◁ counit) ▷ g)) ▷ r').op ≍
      plusOrdinal.obj r' ◁ ((ofCard 1 ◁ (WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1)) ▷
        plusOrdinal.obj l) := by
    dsimp only [F]
    change C.map (plusOrdinal.map ((l ◁ ((f ◁ counit) ▷ g)) ▷ r')).op ≍ _
    rw [plusOrdinal_map_whiskerRight, op_comp, op_comp, eqToHom_op, eqToHom_op,
      C.map_comp, C.map_comp, eqToHom_map, eqToHom_map,
      comp_eqToHom_heq_iff, eqToHom_comp_heq_iff]
    dsimp only [C, Functor.comp_obj, Functor.comp_map]
    refine (heq_of_eq (inclusion_map_cut_map_whiskerLeft _ _)).trans ?_
    simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    rw [plusOrdinal_map_whiskerLeft, plusOrdinal_map_counit]
    change plusOrdinal.obj r' ◁ C.map _ ≍ _
    rw [op_comp, op_comp, eqToHom_op, eqToHom_op, C.map_comp, C.map_comp, eqToHom_map, eqToHom_map]
    dsimp only [C, Functor.comp_obj, Functor.comp_map]
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    refine (congr_arg_heq (fun k ↦ plusOrdinal.obj r' ◁ k)
      (inclusion_map_cut_map_whiskerRight _ _)).trans ?_
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    erw [cut_map_sigma_zero_eq_whisker]
    exact HEq.rfl
  rw [botOrdinal_map_whiskerRight_comp_f, plusOrdinal_map_whiskerLeft, plusOrdinal_map_unit]
  have hf' : (ofCard 1 ◁ (plusOrdinal.obj r' ◁
      (WithInitial.starInitial.to (ofCard 1) ▷ plusOrdinal.obj l))) ▷ ofCard 1 ≍
      forgetBot.map (adjoinBot.map (plusOrdinal.obj r' ◁
        (WithInitial.starInitial.to (.of ⦋0⦌) ▷ plusOrdinal.obj l))) ▷ ofCard 1 :=
    (Functor.hcongr_hom
      (congrArg (· ⋙ tensorRight (ofCard 1)) adjoinBot_forgetBot_eq_tensorLeft)
      (plusOrdinal.obj r' ◁ (WithInitial.starInitial.to (.of ⦋0⦌) ▷ plusOrdinal.obj l))).symm
  apply eq_of_heq
  refine (hL.trans hmid).trans ?_
  refine (heq_of_eq (reassoc_unit_diagram (plusOrdinal.obj l) (plusOrdinal.obj r'))).trans ?_
  simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, eqToHom_map, MonoidalCategory.eqToHom_whiskerRight,
    MonoidalCategory.whiskerLeft_eqToHom, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_comp_eqToHom_iff, heq_eqToHom_comp_iff]
  exact hf'

private lemma plusOrdinal_obj_comp_f_g (l' : plus ⟶ plus) :
    plusOrdinal.obj (l' ≫ f ≫ g) = plusOrdinal.obj l' ⊗ ofCard 1 := by
  have h1 : plusOrdinal.obj (f ≫ g) = ofCard 1 := by
    -- Unfold `loopPow 1` across `WalkingAdjunction` endpoints.
    erw [← Quiver.Path.loopPow_one (f ≫ g), plusOrdinal_obj_loopPow]
  rw [plusOrdinal_obj_comp, h1]
  exact augmented_eq_of_card (by simp [card_tensorObj, Nat.add_comm])

private lemma forgetBot_botOrdinal_map_whiskerLeft_counit (l' : plus ⟶ plus) :
    forgetBot.map (botOrdinal.map ((l' ≫ f) ◁ counit)) =
      eqToHom (by
        rw [botOrdinal_obj_eq, forgetBot_obj]
        exact augmented_eq_of_card (by
          have hl := length_plusSimplex_obj (plusOrdinal.obj l')
          -- Unfold `plusSimplex` on `plusOrdinal.obj l'` and `inclusion.obj ⦋1⦌` cardinality.
          erw [plusSimplex_obj_plusOrdinal_obj] at hl
          erw [card_tensorObj, card_of, card_of, Path.length_comp, Path.length_comp,
            Path.length_comp, length_g]
          dsimp only [BotPreserving.mk, len_mk]
          omega)) ≫
        (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ plusOrdinal.obj l') ≫
      eqToHom (by
        rw [Category.comp_id, ← plusOrdinal_obj_comp_g, Category.assoc, plusOrdinal_obj_comp_f_g]
        exact (tensor_ofCard_one_comm _).symm) := by
  have h1 := congrArg (fun γ ↦ forgetBot.map (botOrdinal.map γ))
    (Bicategory.comp_whiskerLeft l' f counit)
  -- Push `botOrdinal.map` and `forgetBot.map` through `comp_whiskerLeft` transports.
  erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map,
    botOrdinal_map_whiskerLeft, botOrdinal_map_whiskerLeft_counit,
    forgetBot.map_comp, forgetBot.map_comp, eqToHom_map, eqToHom_map] at h1
  have hs :=
    inclusion_map_ordinalSumRight (BotPreserving.σ (0 : Fin 1)).hom (𝟙 (plusOrdinal.obj l'))
  rw [MonoidalCategory.tensorHom_id] at hs
  have hs' : inclusion.map (ordinalSumRight.map ((BotPreserving.σ (0 : Fin 1)).hom ×ₘ
      𝟙 (plusOrdinal.obj l'))) ≍
      inclusion.map (BotPreserving.σ (0 : Fin 1)).hom ▷ plusOrdinal.obj l' := by
    have h := heq_of_eq hs
    erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at h
    exact h
  apply eq_of_heq
  refine (heq_of_eq h1).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine hs'.trans ?_
  exact congr_arg_heq (fun x ↦ inclusion.map x ▷ plusOrdinal.obj l')
    (BotPreserving.σ_hom (0 : Fin 1))

private lemma cut_map_plusOrdinal_whiskerRight_whiskerLeft_unit (A S : plus ⟶ plus) :
    inclusion.map (cut.map (plusOrdinal.map ((A ◁ unit) ▷ S)).op).hom ≍
      plusOrdinal.obj S ◁
        (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ plusOrdinal.obj A) := by
  let C : AugmentedSimplexCategoryᵒᵖ ⥤ AugmentedSimplexCategory :=
    cut ⋙ wideSubcategoryInclusion _ ⋙ inclusion
  change C.map (plusOrdinal.map ((A ◁ unit) ▷ S)).op ≍ _
  rw [plusOrdinal_map_whiskerRight, op_comp, op_comp, eqToHom_op, eqToHom_op,
    C.map_comp, C.map_comp, eqToHom_map, eqToHom_map,
    comp_eqToHom_heq_iff, eqToHom_comp_heq_iff]
  dsimp only [C, Functor.comp_obj, Functor.comp_map]
  refine (heq_of_eq (inclusion_map_cut_map_whiskerLeft _ _)).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rw [plusOrdinal_map_whiskerLeft, plusOrdinal_map_unit]
  change plusOrdinal.obj S ◁ C.map _ ≍ _
  rw [op_comp, op_comp, eqToHom_op, eqToHom_op, C.map_comp, C.map_comp, eqToHom_map, eqToHom_map]
  dsimp only [C, Functor.comp_obj, Functor.comp_map]
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (congr_arg_heq (fun k ↦ plusOrdinal.obj S ◁ k)
    (inclusion_map_cut_map_whiskerRight _ _)).trans ?_
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  have hs : (cut.map (WithInitial.starInitial.to (ofCard 1)).op).hom =
      SimplexCategory.σ (0 : Fin 1) :=
    Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _
  exact congr_arg_heq (fun x ↦ plusOrdinal.obj S ◁ (inclusion.map x ▷ plusOrdinal.obj A)) hs

private lemma cut_map_plusOrdinal_whiskerLeft_f_dualCell_counit_zero
    (l' : plus ⟶ plus) :
    inclusion.map (cut.map (plusOrdinal.map
      (f ◁ dualCell (((l' ≫ f) ◁ counit) ▷ 𝟙 minus))).op).hom =
      eqToHom (cut_f_swapPath_eq (((l' ≫ f) ≫ (g ≫ f)) ≫ 𝟙 minus)) ≫
      (forgetBot.map (botOrdinal.map (((l' ≫ f) ◁ counit) ▷ 𝟙 minus)) ▷ ofCard 1) ≫
      eqToHom (cut_f_swapPath_eq (((l' ≫ f) ≫ 𝟙 minus) ≫ 𝟙 minus)).symm := by
  let C : AugmentedSimplexCategoryᵒᵖ ⥤ AugmentedSimplexCategory :=
    cut ⋙ wideSubcategoryInclusion _ ⋙ inclusion
  let F : (plus ⟶ plus)ᵒᵖ ⥤ AugmentedSimplexCategory := plusOrdinal.op ⋙ C
  have hL : F.map (f ◁ dualCell (((l' ≫ f) ◁ counit) ▷ 𝟙 minus)).op ≍
      F.map (((l' ≫ f ≫ g) ◁ unit) ▷ swapPath (𝟙 minus)).op := by
    have h := heq_of_eq (congrArg (fun γ ↦ F.map γ.op) (f_whiskerLeft_dualCell_counit l' (𝟙 minus)))
    erw [op_comp, op_comp, eqToHom_op, eqToHom_op, F.map_comp, F.map_comp,
      eqToHom_map, eqToHom_map, heq_comp_eqToHom_iff, heq_eqToHom_comp_iff] at h
    exact h
  have hmid : F.map (((l' ≫ f ≫ g) ◁ unit) ▷ swapPath (𝟙 minus)).op ≍
      plusOrdinal.obj (swapPath (𝟙 minus)) ◁
        (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ plusOrdinal.obj (l' ≫ f ≫ g)) :=
    cut_map_plusOrdinal_whiskerRight_whiskerLeft_unit (l' ≫ f ≫ g) (swapPath (𝟙 minus))
  have hR := congrArg (fun γ ↦ forgetBot.map (botOrdinal.map γ) ▷ ofCard 1)
    (Bicategory.whiskerRight_id ((l' ≫ f) ◁ counit))
  erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.eqToHom_whiskerRight,
    forgetBot_botOrdinal_map_whiskerLeft_counit] at hR
  have hR' : (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ plusOrdinal.obj l') ▷ ofCard 1 ≍
      forgetBot.map (botOrdinal.map (((l' ≫ f) ◁ counit) ▷ 𝟙 minus)) ▷ ofCard 1 := by
    have h := heq_of_eq hR.symm
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff] at h
    exact h
  have hstar_obj : plusOrdinal.obj (swapPath (𝟙 minus)) = .star := by
    -- Unfold `swapPath (𝟙 minus)` and `plusOrdinal.obj (𝟙 plus)`.
    erw [swapPath_id, plusOrdinal_obj_id]
  have hwr := ((conj_eqToHom_iff_heq' _ _ _ _).mp
    (whiskerRight_whiskerRight (inclusion.map (SimplexCategory.σ (0 : Fin 1)))
      (plusOrdinal.obj l') (ofCard 1))).symm
  have hstar := star_whiskerLeft_eq
    (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ (plusOrdinal.obj l' ⊗ ofCard 1))
  apply eq_of_heq
  refine (hL.trans hmid).trans ?_
  refine (congr_arg_heq (fun T ↦ plusOrdinal.obj (swapPath (𝟙 minus)) ◁
    (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ T)) (plusOrdinal_obj_comp_f_g l')).trans ?_
  refine (congr_arg_heq (fun S ↦ S ◁ (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷
    (plusOrdinal.obj l' ⊗ ofCard 1))) hstar_obj).trans ?_
  refine (heq_of_eq hstar).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact hwr.trans hR'

private lemma plusOrdinal_obj_swapPath_g_loopPow (b' : ℕ) :
    plusOrdinal.obj (swapPath (g ≫ ((f ≫ g).loopPow b' ≫ f))) =
      ofCard 1 ⊗ plusOrdinal.obj ((f ≫ g).loopPow b') := by
  have hp : swapPath (g ≫ ((f ≫ g).loopPow b' ≫ f)) = (f ≫ g).loopPow (b' + 1) := by
    apply WalkingAdjunctionQuiver.length_injective
    -- Unfold `≫`, `loopPow`, and `swapPath` lengths across `WalkingAdjunction`.
    erw [length_swapPath, Path.length_comp, Path.length_comp, Path.length_loopPow,
      Path.length_comp, Path.length_loopPow, Path.length_comp, length_g]
    omega
  -- Unfold `swapPath` endpoints to apply `plusOrdinal_obj_loopPow`.
  erw [hp, plusOrdinal_obj_loopPow]
  exact augmented_eq_of_card (by
    simp only [card_tensorObj, card_ofCard, plusOrdinal_obj_loopPow]
    omega)

private lemma cut_map_plusOrdinal_whiskerLeft_f_dualCell_counit_succ
    (l' : plus ⟶ plus) (b' : ℕ) :
    inclusion.map (cut.map (plusOrdinal.map
      (f ◁ dualCell (((l' ≫ f) ◁ counit) ▷ (g ≫ ((f ≫ g).loopPow b' ≫ f))))).op).hom =
      eqToHom (cut_f_swapPath_eq (((l' ≫ f) ≫ (g ≫ f)) ≫ (g ≫ ((f ≫ g).loopPow b' ≫ f)))) ≫
      (forgetBot.map (botOrdinal.map (((l' ≫ f) ◁ counit) ▷ (g ≫ ((f ≫ g).loopPow b' ≫ f)))) ▷
        ofCard 1) ≫
      eqToHom (cut_f_swapPath_eq (((l' ≫ f) ≫ 𝟙 minus) ≫
        (g ≫ ((f ≫ g).loopPow b' ≫ f)))).symm := by
  let r₁ : plus ⟶ plus := (f ≫ g).loopPow b'
  let r : minus ⟶ minus := g ≫ (r₁ ≫ f)
  let C : AugmentedSimplexCategoryᵒᵖ ⥤ AugmentedSimplexCategory :=
    cut ⋙ wideSubcategoryInclusion _ ⋙ inclusion
  let F : (plus ⟶ plus)ᵒᵖ ⥤ AugmentedSimplexCategory := plusOrdinal.op ⋙ C
  have hL : F.map (f ◁ dualCell (((l' ≫ f) ◁ counit) ▷ r)).op ≍
      F.map (((l' ≫ f ≫ g) ◁ unit) ▷ swapPath r).op := by
    have h := heq_of_eq (congrArg (fun γ ↦ F.map γ.op) (f_whiskerLeft_dualCell_counit l' r))
    erw [op_comp, op_comp, eqToHom_op, eqToHom_op, F.map_comp, F.map_comp,
      eqToHom_map, eqToHom_map, heq_comp_eqToHom_iff, heq_eqToHom_comp_iff] at h
    exact h
  have hmid : F.map (((l' ≫ f ≫ g) ◁ unit) ▷ swapPath r).op ≍
      plusOrdinal.obj (swapPath r) ◁
        (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ plusOrdinal.obj (l' ≫ f ≫ g)) :=
    cut_map_plusOrdinal_whiskerRight_whiskerLeft_unit (l' ≫ f ≫ g) (swapPath r)
  have hR := congrArg (fun k ↦ forgetBot.map k ▷ ofCard 1)
    (botOrdinal_map_whiskerRight_g_comp_comp_f ((l' ≫ f) ◁ counit) r₁)
  simp only [Functor.map_comp, eqToHom_map, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.eqToHom_whiskerRight, forgetBot_botOrdinal_map_whiskerLeft_counit,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom] at hR
  have hR' := heq_of_eq hR.symm
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff] at hR'
  have hf' := (Functor.hcongr_hom
    (congrArg (· ⋙ tensorRight (ofCard 1)) adjoinBot_forgetBot_eq_tensorLeft)
    (plusOrdinal.obj r₁ ◁ (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷
      plusOrdinal.obj l'))).symm
  dsimp only [Functor.comp_obj, Functor.comp_map] at hf'
  apply eq_of_heq
  refine (hL.trans hmid).trans ?_
  refine (congr_arg_heq (fun T ↦ plusOrdinal.obj (swapPath r) ◁
    (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ T)) (plusOrdinal_obj_comp_f_g l')).trans ?_
  refine (congr_arg_heq (fun S ↦ S ◁ (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷
    (plusOrdinal.obj l' ⊗ ofCard 1))) (plusOrdinal_obj_swapPath_g_loopPow b')).trans ?_
  refine (heq_of_eq
    (reassoc_counit_succ_diagram (plusOrdinal.obj l') (plusOrdinal.obj r₁))).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact hf'.trans hR'

private lemma minus_endomorphism_cases (r : minus ⟶ minus) :
    r = 𝟙 minus ∨ ∃ b' : ℕ, r = g ≫ ((f ≫ g).loopPow b' ≫ f) := by
  obtain ⟨⟨X⟩, rfl⟩ := minusSimplex_obj_bijective.surjective r
  cases X with
  | star => exact Or.inl minusSimplex_obj_star
  | of X =>
    obtain ⟨b'⟩ := X
    refine Or.inr ⟨b', (minusSimplex_obj_of b').trans ?_⟩
    apply WalkingAdjunctionQuiver.length_injective
    -- Unfold `≫` and `loopPow` lengths across `WalkingAdjunction`.
    erw [Path.length_loopPow, Path.length_comp, Path.length_comp, Path.length_comp,
      Path.length_loopPow, Path.length_comp, length_g]
    omega

private lemma cut_map_plusOrdinal_whiskerLeft_f_dualCell
    {q r : plus ⟶ minus} (β : q ⟶ r) :
    inclusion.map (cut.map (plusOrdinal.map (f ◁ dualCell β)).op).hom =
      eqToHom (cut_f_swapPath_eq q) ≫
      (forgetBot.map (botOrdinal.map β) ▷ ofCard 1) ≫
      eqToHom (cut_f_swapPath_eq r).symm := by
  let W : MorphismProperty (plus ⟶ minus) := fun q r β ↦
    inclusion.map (cut.map (plusOrdinal.map (f ◁ dualCell β)).op).hom =
      eqToHom (cut_f_swapPath_eq q) ≫
      (forgetBot.map (botOrdinal.map β) ▷ ofCard 1) ≫
      eqToHom (cut_f_swapPath_eq r).symm
  have : W.IsMultiplicative := {
    id_mem := fun p ↦ by
      dsimp only [W]
      -- Collapse `id` across `dualCell`, `plusOrdinal`, `cut`, `inclusion`, and `forgetBot`.
      erw [dualCell_id, Bicategory.whiskerLeft_id, plusOrdinal.map_id, op_id, cut.map_id,
        inclusion.map_id, botOrdinal.map_id, forgetBot.map_id, MonoidalCategory.id_whiskerRight]
      exact eq_of_heq (by
        simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
        exact congr_arg_heq (fun X ↦ 𝟙 X) (cut_f_swapPath_eq p))
    comp_mem := fun α γ hα hγ ↦ by
      dsimp only [W] at hα hγ ⊢
      -- Re-order `dualCell` composition across `swap` before contravariant `cut.map_comp`.
      erw [dualCell_comp, Bicategory.whiskerLeft_comp]
      rw [Functor.map_comp, op_comp, cut.map_comp]
      -- Unfold `WideSubcategory` composition on `.hom` so `inclusion.map_comp` applies.
      erw [CategoryTheory.WideSubcategory.comp_def, inclusion.map_comp, hα, hγ]
      simp only [Functor.map_comp, MonoidalCategory.comp_whiskerRight, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
  have htop : W = ⊤ := by
    apply MorphismProperty.eq_top_of_walkingAdjunction_generators
    · intro l r
      rw [(loopPow_comp_f_botOrdinal_obj r).symm]
      exact cut_map_plusOrdinal_whiskerLeft_f_dualCell_unit l _
    · intro l r
      rw [(loopPow_comp_f_botOrdinal_obj l).symm]
      rcases minus_endomorphism_cases r with rfl | ⟨b', rfl⟩
      · exact cut_map_plusOrdinal_whiskerLeft_f_dualCell_counit_zero _
      · exact cut_map_plusOrdinal_whiskerLeft_f_dualCell_counit_succ _ b'
  have hmem : W β := by rw [htop]; trivial
  exact hmem

private lemma swapPath_whiskerLeft_eq (p : minus ⟶ plus) {q r : plus ⟶ minus} (β : q ⟶ r) :
    swapPath p ◁ dualCell β =
      eqToHom (by erw [← loopPow_comp_f_botOrdinal_obj (swapPath p), Category.assoc]; rfl) ≫
        ((f ≫ g).loopPow (topOrdinal.obj p).obj.len ◁ (f ◁ dualCell β)) ≫
      eqToHom (by erw [← loopPow_comp_f_botOrdinal_obj (swapPath p), Category.assoc]; rfl) := by
  let p' : plus ⟶ plus := (f ≫ g).loopPow (topOrdinal.obj p).obj.len
  have hp : swapPath p = p' ≫ f := (loopPow_comp_f_botOrdinal_obj (swapPath p)).symm
  apply eq_of_heq
  -- Strip `Bicategory` `eqToHom` transports across `swap` endpoints.
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine (congr_arg_heq (fun t : plus ⟶ minus ↦ t ◁ dualCell β) hp).trans ?_
  exact (heq_of_eq (Bicategory.comp_whiskerLeft p' f (dualCell β))).trans
    (by
      -- Unfold `Bicategory.associator` across `swap` endpoints before `eqToHom` elimination.
      erw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        eqToHom_comp_heq_iff, comp_eqToHom_heq_iff])

/-- Left whiskering a mixed-to-negative composite acts on the first (bottom-preserving)
factor of the disjoint ordinal sum and fixes the top-preserving factor. -/
theorem cut_minusOrdinal_map_whiskerLeft (p : minus ⟶ plus) {q r : plus ⟶ minus}
    (β : q ⟶ r) :
    cut.map (minusOrdinal.map (p ◁ β)) =
      eqToHom (cut_minusOrdinal_obj_comp p q) ≫
        botTopOrdinalSum.map (botOrdinal.map β ×ₘ 𝟙 (topOrdinal.obj p)) ≫
          eqToHom (cut_minusOrdinal_obj_comp p r).symm := by
  let I : EndpointPreserving ⥤ AugmentedSimplexCategory :=
    wideSubcategoryInclusion _ ⋙ inclusion
  have : I.Faithful := inferInstanceAs (wideSubcategoryInclusion _ ⋙ inclusion).Faithful
  apply I.map_injective
  let p' : plus ⟶ plus := (f ≫ g).loopPow (topOrdinal.obj p).obj.len
  rw [Quiver.Hom.unop_inj (minusOrdinal_map (p ◁ β)), dualCell_whiskerLeft]
  let C := cut ⋙ I
  let F : (plus ⟶ plus)ᵒᵖ ⥤ AugmentedSimplexCategory := plusOrdinal.op ⋙ C
  have hL : F.map (swapPath p ◁ dualCell β).op ≍
      (forgetBot.map (botOrdinal.map β) ▷ ofCard 1) ▷ plusOrdinal.obj p' := by
    have h := heq_of_eq (congrArg (fun γ ↦ F.map γ.op) (swapPath_whiskerLeft_eq p β))
    erw [op_comp, op_comp, eqToHom_op, eqToHom_op, F.map_comp, F.map_comp,
      eqToHom_map, eqToHom_map, heq_comp_eqToHom_iff, heq_eqToHom_comp_iff] at h
    refine h.trans ?_
    dsimp only [F]
    change C.map (plusOrdinal.map (p' ◁ (f ◁ dualCell β))).op ≍ _
    rw [plusOrdinal_map_whiskerLeft, op_comp, op_comp, eqToHom_op, eqToHom_op,
      C.map_comp, C.map_comp, eqToHom_map, eqToHom_map, comp_eqToHom_heq_iff, eqToHom_comp_heq_iff]
    dsimp only [C, I, Functor.comp_obj, Functor.comp_map]
    refine (heq_of_eq (inclusion_map_cut_map_whiskerRight _ _)).trans ?_
    simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
      cut_map_plusOrdinal_whiskerLeft_f_dualCell, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.eqToHom_whiskerRight]
    exact HEq.rfl
  have hwr := whiskerRight_whiskerRight (forgetBot.map (botOrdinal.map β)) (ofCard 1)
    (plusOrdinal.obj p')
  have hcard : ofCard 1 ⊗ plusOrdinal.obj p' = inclusion.obj (topOrdinal.obj p).obj :=
    augmented_eq_of_card (by
      simp [card_tensorObj, card_ofCard, p', plusOrdinal_obj_loopPow, Nat.add_comm])
  apply eq_of_heq
  change F.map (eqToHom _ ≫ (swapPath p ◁ dualCell β) ≫ eqToHom _).op ≍ _
  erw [op_comp, op_comp, eqToHom_op, eqToHom_op, F.map_comp, F.map_comp,
    eqToHom_map, eqToHom_map, comp_eqToHom_heq_iff, eqToHom_comp_heq_iff]
  erw [I.map_comp, I.map_comp, eqToHom_map, eqToHom_map,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine hL.trans ((heq_of_eq hwr).trans ?_)
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (congr_arg_heq (fun T ↦ forgetBot.map (botOrdinal.map β) ▷ T) hcard).trans ?_
  exact HEq.rfl

/-! ### Horizontal composition functors -/

/-- Horizontal composition from the negative-to-positive and positive-to-negative
hom-categories into negative endomorphisms is disjoint ordinal sum under `cut`, with
factors reversed to match diagrammatic pasting. -/
theorem cut_minusOrdinal_map_whiskerRight_comp_whiskerLeft
    {p₁ p₂ : minus ⟶ plus} {q₁ q₂ : plus ⟶ minus} (α : p₁ ⟶ p₂) (β : q₁ ⟶ q₂) :
    cut.map (minusOrdinal.map (α ▷ q₁ ≫ p₂ ◁ β)) =
      eqToHom (cut_minusOrdinal_obj_comp p₁ q₁) ≫
        botTopOrdinalSum.map (botOrdinal.map β ×ₘ topOrdinal.map α) ≫
          eqToHom (cut_minusOrdinal_obj_comp p₂ q₂).symm := by
  have hβ : cut.map (minusOrdinal.map (p₂ ◁ β)) =
      eqToHom (cut_minusOrdinal_obj_comp p₂ q₁) ≫
        botTopOrdinalSum.map (botOrdinal.map β ×ₘ 𝟙 (topOrdinal.obj p₂)) ≫
          eqToHom (cut_minusOrdinal_obj_comp p₂ q₂).symm :=
    cut_minusOrdinal_map_whiskerLeft p₂ β
  rw [Functor.map_comp, Functor.map_comp, cut_minusOrdinal_map_whiskerRight, hβ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc]
  simp

/-- The full two-variable mixed-to-negative horizontal composition functor followed by
`minusOrdinal ⋙ cut` equals swapped `botTopOrdinalSum` applied to `(topOrdinal, botOrdinal)`. -/
theorem uncurry_precomposing_comp_minusOrdinal_cut :
    Functor.uncurry.obj (precomposing minus plus minus) ⋙ minusOrdinal ⋙ cut =
      (topOrdinal.prod botOrdinal) ⋙ CategoryTheory.Prod.swap _ _ ⋙ botTopOrdinalSum := by
  refine CategoryTheory.Functor.ext (fun X ↦ cut_minusOrdinal_obj_comp X.1 X.2) ?_
  intro X Y α
  exact cut_minusOrdinal_map_whiskerRight_comp_whiskerLeft α.1 α.2

/-- The full two-variable mixed-to-negative horizontal composition functor followed by
`minusOrdinal` equals swapped `botTopOrdinalSum ⋙ uncut` applied to `(topOrdinal, botOrdinal)`. -/
theorem uncurry_precomposing_comp_minusOrdinal_mixed :
    Functor.uncurry.obj (precomposing minus plus minus) ⋙ minusOrdinal =
      (topOrdinal.prod botOrdinal) ⋙ CategoryTheory.Prod.swap _ _ ⋙
        botTopOrdinalSum ⋙ uncut := by
  have h := congrArg (· ⋙ uncut) uncurry_precomposing_comp_minusOrdinal_cut
  simpa only [Functor.assoc, cut_comp_uncut, Functor.comp_id] using h

/-- Object formula for the mixed-to-negative horizontal composition in `minusOrdinal`. -/
theorem minusOrdinal_obj_comp_mixed (p : minus ⟶ plus) (q : plus ⟶ minus) :
    minusOrdinal.obj (p ≫ q) =
      uncut.obj (botTopOrdinalSum.obj (botOrdinal.obj q, topOrdinal.obj p)) :=
  Functor.congr_obj uncurry_precomposing_comp_minusOrdinal_mixed (p, q)

/-- Cell formula for mixed-to-negative horizontal composition in `minusOrdinal`, with
explicit boundary transports and reversed factor order. -/
theorem minusOrdinal_map_whiskerRight_comp_whiskerLeft_mixed
    {p₁ p₂ : minus ⟶ plus} {q₁ q₂ : plus ⟶ minus} (α : p₁ ⟶ p₂) (β : q₁ ⟶ q₂) :
    minusOrdinal.map (α ▷ q₁ ≫ p₂ ◁ β) =
      eqToHom (minusOrdinal_obj_comp_mixed p₁ q₁) ≫
        uncut.map (botTopOrdinalSum.map (botOrdinal.map β ×ₘ topOrdinal.map α)) ≫
          eqToHom (minusOrdinal_obj_comp_mixed p₂ q₂).symm :=
  Functor.congr_hom uncurry_precomposing_comp_minusOrdinal_mixed (α ×ₘ β)

end TauCeti.WalkingAdjunction
