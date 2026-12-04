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

private lemma symm_eqToHom {A B C D : AugmentedSimplexCategory}
    {h₁ : A = C} {h₂ : D = B} {f : A ⟶ B} {g : C ⟶ D}
    (h : f = eqToHom h₁ ≫ g ≫ eqToHom h₂) :
    g = eqToHom h₁.symm ≫ f ≫ eqToHom h₂.symm := by
  subst h₁ h₂; simpa using h.symm

private lemma length_id_eq (a : WalkingAdjunction) :
    Path.length (𝟙 a : a ⟶ a) = 0 := rfl

private lemma length_comp_eq {a b c : WalkingAdjunction} (p : a ⟶ b) (q : b ⟶ c) :
    Path.length (p ≫ q) = p.length + q.length :=
  Path.length_comp p q

private lemma length_loopPow_eq {a : WalkingAdjunction} (p : a ⟶ a) (n : ℕ) :
    Path.length (p.loopPow n) = n * p.length :=
  Path.length_loopPow p n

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

private lemma whiskerLeft_whiskerLeft (X Y : AugmentedSimplexCategory)
    {Z W : AugmentedSimplexCategory} (h : Z ⟶ W) :
    (X ⊗ Y) ◁ h =
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, Nat.add_assoc])) ≫
        (X ◁ (Y ◁ h)) ≫
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, Nat.add_assoc])) := by
  have hnat := heq_of_eq (associator_naturality_right X Y h)
  rw [associator_hom_eq_eqToHom, associator_hom_eq_eqToHom] at hnat
  apply eq_of_heq
  simp only [comp_eqToHom_heq_iff, heq_eqToHom_comp_iff] at hnat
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

private lemma cut_eqToHom_comp {A B C D : AugmentedSimplexCategory}
    (h₁ : A = B) (φ : B ⟶ C) (h₂ : C = D) :
    cut.map (eqToHom h₁ ≫ φ ≫ eqToHom h₂).op =
      eqToHom (by subst h₂; rfl) ≫ cut.map φ.op ≫ eqToHom (by subst h₁; rfl) := by
  subst h₁ h₂; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma cut_plusOrdinal_eqToHom_comp {p q r s : plus ⟶ plus}
    (h₁ : p = q) (α : q ⟶ r) (h₂ : r = s) :
    cut.map (plusOrdinal.map (eqToHom h₁ ≫ α ≫ eqToHom h₂)).op =
      eqToHom (by subst h₂; rfl) ≫
        cut.map (plusOrdinal.map α).op ≫
        eqToHom (by subst h₁; rfl) := by
  subst h₁ h₂; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma inclusion_cut_eqToHom_comp {A B C D : AugmentedSimplexCategory}
    (h₁ : A = B) (φ : B ⟶ C) (h₂ : C = D) :
    inclusion.map (cut.map (eqToHom h₁ ≫ φ ≫ eqToHom h₂).op).hom =
      eqToHom (by subst h₂; rfl) ≫
        inclusion.map (cut.map φ.op).hom ≫
        eqToHom (by subst h₁; rfl) := by
  subst h₁ h₂; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma inclusion_cut_plusOrdinal_eqToHom_comp {p q r s : plus ⟶ plus}
    (h₁ : p = q) (α : q ⟶ r) (h₂ : r = s) :
    inclusion.map (cut.map (plusOrdinal.map (eqToHom h₁ ≫ α ≫ eqToHom h₂)).op).hom =
      eqToHom (by subst h₂; rfl) ≫
        inclusion.map (cut.map (plusOrdinal.map α).op).hom ≫
        eqToHom (by subst h₁; rfl) := by
  subst h₁ h₂; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma cut_map_sigma_zero_eq_whisker :
    inclusion.map (cut.map (inclusion.map (SimplexCategory.σ (0 : Fin 1))).op).hom =
      ofCard 1 ◁ (WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1) := by
  have hc : (cut.map (inclusion.map (SimplexCategory.σ (0 : Fin 1))).op).hom =
      _root_.SimplexCategory.mkHom
        (cutOrderHom (SimplexCategory.σ (0 : Fin 1)).toOrderHom) := by
    apply _root_.SimplexCategory.Hom.ext
    -- Unfold `cut.map`, `Hom.mk`, `inclusion.map`, and `toOrderHom` on `WithInitial.of`.
    erw [cut_map_hom_toOrderHom, Hom.toOrderHom_mk, Quiver.Hom.unop_op, toOrderHom_inclusion_map]
    rfl
  have hL : (_root_.SimplexCategory.mkHom
      (cutOrderHom (SimplexCategory.σ (0 : Fin 1)).toOrderHom) : ⦋1⦌ ⟶ ⦋2⦌) =
      SimplexCategory.δ (1 : Fin 3) := by
    apply _root_.SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    -- Expose `cutOrderHom` beneath `SimplexCategory.mkHom`.
    erw [Hom.toOrderHom_mk]
    fin_cases i
    · exact cutOrderHom_zero _
    · refine ((eq_cutOrderHom_apply_iff _ _ _).mpr fun k ↦ ?_).symm
      fin_cases k <;> decide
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
  exact (congrArg inclusion.map (hc.trans hL)).trans hR.symm

private lemma cut_map_star_to_ofCard_one :
    inclusion.map (cut.map (WithInitial.starInitial.to (ofCard 1)).op).hom =
      inclusion.map (SimplexCategory.σ (0 : Fin 1)) := by
  apply congrArg inclusion.map
  apply _root_.SimplexCategory.Hom.ext; ext i : 2
  -- The cut image of `starInitial.to (ofCard 1)` lands in the terminal simplex `⦋0⦌`.
  change (_ : Fin 1) = _
  exact Subsingleton.elim _ _

private lemma f_comp_swapPath (a : plus ⟶ plus) : f ≫ swapPath a = a ≫ f := by
  apply WalkingAdjunctionQuiver.length_injective
  -- Unfold `≫` (`Path.comp`) and `swap` endpoints to path lengths.
  erw [length_comp_eq, length_comp_eq, length_f, length_swapPath]
  omega

private lemma swapPath_comp_g (a : plus ⟶ plus) : swapPath a ≫ g = g ≫ a := by
  apply WalkingAdjunctionQuiver.length_injective
  -- Unfold `≫` (`Path.comp`) and `swap` endpoints to path lengths.
  erw [length_comp_eq, length_comp_eq, length_g, length_swapPath]
  omega

private lemma card_plusOrdinal_f_swapPath (q : plus ⟶ minus) :
    (plusOrdinal.obj (f ≫ swapPath q)).card = (botOrdinal.obj q).obj.len + 1 := by
  have hq := congrArg Path.length (loopPow_comp_f_botOrdinal_obj q)
  -- Unfold `≫` and `loopPow` lengths inside `hq`.
  erw [length_comp_eq, length_loopPow_eq, length_comp_eq] at hq
  have hlen : Path.length (f ≫ swapPath q) = 2 * ((botOrdinal.obj q).obj.len + 1) := by
    -- Unfold `≫` and `swap` endpoints to path lengths.
    erw [length_comp_eq, length_f, length_swapPath, ← hq]
    simp only [length_f, length_g]
    omega
  have hp : f ≫ swapPath q = (f ≫ g).loopPow ((botOrdinal.obj q).obj.len + 1) := by
    apply WalkingAdjunctionQuiver.length_injective
    -- Unfold `≫` and `loopPow` to compare lengths.
    erw [hlen, length_loopPow_eq, length_comp_eq]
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
  have h3 := symm_eqToHom (whiskerRight_whiskerRight u A O)
  have h4 := symm_eqToHom (whiskerLeft_whiskerRight O (u ▷ A) O)
  have h5 := symm_eqToHom (whiskerLeft_whiskerRight B (O ◁ (u ▷ A)) O)
  have h6 := symm_eqToHom (whiskerLeft_whiskerLeft B O (u ▷ A))
  have h7 := whiskerLeft_whiskerLeft O B (u ▷ A)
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
  refine (heq_of_eq h5).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (congr_arg_heq (fun k ↦ k ▷ O) h6).trans ?_
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (congr_arg_heq (fun T ↦ (T ◁ (u ▷ A)) ▷ O) (tensor_ofCard_one_comm B)).trans ?_
  refine (congr_arg_heq (fun k ↦ k ▷ O) h7).trans ?_
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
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
    repeat erw [length_comp_eq]
    repeat erw [length_swapPath]
    repeat erw [length_comp_eq]
    repeat erw [length_f]
    omega
  exact congr_arg_heq (fun p ↦ (p ◁ unit) ▷ swapPath r) hf

private lemma reassoc_counit_succ_diagram (A B : AugmentedSimplexCategory) :
    ((ofCard 1 ⊗ B) ◁ (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ (A ⊗ ofCard 1))) =
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, card_ofCard]; omega)) ≫
      ((ofCard 1 ◁ (B ◁ (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ A))) ▷ ofCard 1) ≫
      eqToHom (augmented_eq_of_card (by simp only [card_tensorObj, card_ofCard]; omega)) := by
  let s := inclusion.map (SimplexCategory.σ (0 : Fin 1))
  have h1 := symm_eqToHom (whiskerLeft_whiskerRight (ofCard 1) (B ◁ (s ▷ A)) (ofCard 1))
  have h2 := symm_eqToHom (whiskerLeft_whiskerRight B (s ▷ A) (ofCard 1))
  have h3 := symm_eqToHom (whiskerRight_whiskerRight s A (ofCard 1))
  have h4 := whiskerLeft_whiskerLeft (ofCard 1) B (s ▷ (A ⊗ ofCard 1))
  apply eq_of_heq
  refine (heq_of_eq h4).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (congr_arg_heq (fun k ↦ ofCard 1 ◁ (B ◁ k)) h3).trans ?_
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (congr_arg_heq (fun k ↦ ofCard 1 ◁ k) h2).trans ?_
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (heq_of_eq h1).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact HEq.rfl

private lemma swapPath_eq_loopPow_comp_f (p : minus ⟶ plus) :
    swapPath p = (f ≫ g).loopPow (topOrdinal.obj p).obj.len ≫ f := by
  apply WalkingAdjunctionQuiver.length_injective
  have hp0 := congrArg Path.length (loopPow_comp_g_topOrdinal_obj p)
  -- Unfold `swapPath`, `loopPow`, and `≫` lengths across `WalkingAdjunction`.
  erw [length_swapPath, ← hp0]
  repeat erw [length_comp_eq]
  repeat erw [length_loopPow_eq]
  repeat erw [length_comp_eq]
  repeat erw [length_f]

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
  erw [length_comp_eq, length_loopPow_eq, length_comp_eq] at hp
  erw [length_comp_eq, length_loopPow_eq, length_comp_eq] at hq
  simp only [length_g, length_f] at hp hq
  have hcard : (plusOrdinal.obj (swapPath (p ≫ q))).card =
      (botOrdinal.obj q).obj.len + (topOrdinal.obj p).obj.len + 1 := by
    have hl := length_plusSimplex_obj (plusOrdinal.obj (swapPath (p ≫ q)))
    -- Unfold `≫` and `swapPath` lengths across `WalkingAdjunction`.
    erw [plusSimplex_obj_plusOrdinal_obj, length_swapPath, length_comp_eq, ← hp, ← hq] at hl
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
    erw [length_swapPath, length_comp_eq, length_loopPow_eq, length_comp_eq, ← hq,
      length_comp_eq, length_loopPow_eq, length_comp_eq]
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
  erw [cut_plusOrdinal_eqToHom_comp]
  apply eq_of_heq
  -- Strip `EndpointPreserving` boundary transports across `WideSubcategory`.
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine hhr.trans ?_
  -- Apply `plusOrdinal_map_whiskerRight_g_comp` at `dualCell α ▷ (g ≫ r')`.
  erw [plusOrdinal_map_whiskerRight_g_comp, cut_eqToHom_comp,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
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
  have hL := congrArg (fun γ ↦ inclusion.map (cut.map (plusOrdinal.map γ).op).hom)
    (f_whiskerLeft_dualCell_unit l r')
  -- Evaluate LHS (`plusOrdinal` -> `cut` -> `inclusion`).
  erw [inclusion_cut_plusOrdinal_eqToHom_comp, plusOrdinal_map_whiskerRight,
    inclusion_cut_eqToHom_comp, inclusion_map_cut_map_whiskerLeft,
    plusOrdinal_map_whiskerLeft, plusOrdinal_map_counit,
    inclusion_cut_eqToHom_comp, inclusion_map_cut_map_whiskerRight,
    cut_map_sigma_zero_eq_whisker] at hL
  rw [botOrdinal_map_whiskerRight_comp_f, plusOrdinal_map_whiskerLeft, plusOrdinal_map_unit]
  have hf := Functor.congr_hom adjoinBot_forgetBot_eq_tensorLeft
    (plusOrdinal.obj r' ◁ (WithInitial.starInitial.to (.of ⦋0⦌) ▷ plusOrdinal.obj l))
  -- Expose `forgetBot.map (adjoinBot.map _)` on the LHS of `adjoinBot_forgetBot_eq_tensorLeft`.
  change forgetBot.map (adjoinBot.map _) = _ at hf
  have hf' : (ofCard 1 ◁ (plusOrdinal.obj r' ◁
      (WithInitial.starInitial.to (ofCard 1) ▷ plusOrdinal.obj l))) ▷ ofCard 1 ≍
      forgetBot.map (adjoinBot.map (plusOrdinal.obj r' ◁
        (WithInitial.starInitial.to (.of ⦋0⦌) ▷ plusOrdinal.obj l))) ▷ ofCard 1 := by
    have h := heq_of_eq (congrArg (fun k ↦ k ▷ ofCard 1) hf.symm)
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff] at h
    exact h
  apply eq_of_heq
  refine (heq_of_eq hL).trans ?_
  simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, eqToHom_map, MonoidalCategory.eqToHom_whiskerRight,
    MonoidalCategory.whiskerLeft_eqToHom, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine (heq_of_eq (reassoc_unit_diagram (plusOrdinal.obj l) (plusOrdinal.obj r'))).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact hf'

private lemma plusOrdinal_obj_comp_f_g (l' : plus ⟶ plus) :
    plusOrdinal.obj (l' ≫ f ≫ g) = plusOrdinal.obj l' ⊗ ofCard 1 := by
  have h1 : plusOrdinal.obj (f ≫ g) = ofCard 1 := by
    have hloop : f ≫ g = (f ≫ g).loopPow 1 := by
      apply WalkingAdjunctionQuiver.length_injective
      -- Compare lengths of `f ≫ g` and `(f ≫ g).loopPow 1`.
      erw [length_loopPow_eq]
      simp
    rw [hloop, plusOrdinal_obj_loopPow]
  rw [plusOrdinal_obj_comp, h1]
  exact augmented_eq_of_card (by simp [card_tensorObj, Nat.add_comm])

private lemma counit_whiskerRight_id (l' : plus ⟶ plus) :
    ((l' ≫ f) ◁ counit) ▷ 𝟙 minus =
      eqToHom (by simp) ≫ (l' ◁ (f ◁ counit)) ≫ eqToHom (by simp) := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine (heq_of_eq (Bicategory.whiskerRight_id ((l' ≫ f) ◁ counit))).trans ?_
  simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact (heq_of_eq (Bicategory.comp_whiskerLeft l' f counit)).trans
    (by simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]; exact HEq.rfl)

private lemma forgetBot_counit_id (l' : plus ⟶ plus) :
    inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ plusOrdinal.obj l' ▷ ofCard 1 ≍
      forgetBot.map (botOrdinal.map (((l' ≫ f) ◁ counit) ▷ 𝟙 minus)) ▷ ofCard 1 := by
  have hR := congrArg (fun γ ↦ forgetBot.map (botOrdinal.map γ) ▷ ofCard 1)
    (counit_whiskerRight_id l')
  -- Evaluate RHS (`botOrdinal` -> `BotPreserving.ordinalSum`) under `forgetBot`.
  erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
    eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map,
    MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.eqToHom_whiskerRight,
    botOrdinal_map_whiskerLeft, botOrdinal_map_whiskerLeft_counit] at hR
  -- Distribute `forgetBot.map` and `_ ▷ ofCard 1` across `botOrdinal_map_whiskerLeft_counit`.
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.eqToHom_whiskerRight] at hR
  have hs :=
    inclusion_map_ordinalSumRight (BotPreserving.σ (0 : Fin 1)).hom (𝟙 (plusOrdinal.obj l'))
  rw [MonoidalCategory.tensorHom_id] at hs
  have hs' : inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ plusOrdinal.obj l' ▷ ofCard 1 ≍
      inclusion.map (ordinalSumRight.map ((BotPreserving.σ (0 : Fin 1)).hom ×ₘ
        𝟙 (plusOrdinal.obj l'))) ▷ ofCard 1 := by
    have h := heq_of_eq (congrArg (fun k ↦ k ▷ ofCard 1) hs.symm)
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff] at h
    exact (congr_arg_heq (fun x ↦ inclusion.map x ▷ plusOrdinal.obj l' ▷ ofCard 1)
      (BotPreserving.σ_hom (0 : Fin 1)).symm).trans h
  have hR' : inclusion.map (ordinalSumRight.map ((BotPreserving.σ (0 : Fin 1)).hom ×ₘ
      𝟙 (plusOrdinal.obj l'))) ▷ ofCard 1 ≍
      forgetBot.map (botOrdinal.map (((l' ≫ f) ◁ counit) ▷ 𝟙 minus)) ▷ ofCard 1 := by
    have h := heq_of_eq hR.symm
    simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff] at h
    exact h
  exact hs'.trans hR'

private lemma cut_map_plusOrdinal_whiskerLeft_f_dualCell_counit_zero
    (l' : plus ⟶ plus) :
    inclusion.map (cut.map (plusOrdinal.map
      (f ◁ dualCell (((l' ≫ f) ◁ counit) ▷ 𝟙 minus))).op).hom =
      eqToHom (cut_f_swapPath_eq (((l' ≫ f) ≫ (g ≫ f)) ≫ 𝟙 minus)) ≫
      (forgetBot.map (botOrdinal.map (((l' ≫ f) ◁ counit) ▷ 𝟙 minus)) ▷ ofCard 1) ≫
      eqToHom (cut_f_swapPath_eq (((l' ≫ f) ≫ 𝟙 minus) ≫ 𝟙 minus)).symm := by
  have hL := congrArg (fun γ ↦ inclusion.map (cut.map (plusOrdinal.map γ).op).hom)
    (f_whiskerLeft_dualCell_counit l' (𝟙 minus))
  -- Evaluate LHS (`plusOrdinal` -> `cut`) and RHS (`botOrdinal` -> `ordinalSum` -> `forgetBot`).
  erw [inclusion_cut_plusOrdinal_eqToHom_comp, plusOrdinal_map_whiskerRight,
    inclusion_cut_eqToHom_comp, inclusion_map_cut_map_whiskerLeft,
    plusOrdinal_map_whiskerLeft, plusOrdinal_map_unit,
    inclusion_cut_eqToHom_comp, inclusion_map_cut_map_whiskerRight,
    cut_map_star_to_ofCard_one] at hL
  have hstar_obj : plusOrdinal.obj (swapPath (𝟙 minus)) = .star := by
    -- Unfold `swapPath (𝟙 minus)` and `plusOrdinal.obj (𝟙 plus)`.
    erw [swapPath_id, plusOrdinal_obj_id]
  have hwr := whiskerRight_whiskerRight (inclusion.map (SimplexCategory.σ (0 : Fin 1)))
    (plusOrdinal.obj l') (ofCard 1)
  have hstar := star_whiskerLeft_eq
    (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ (plusOrdinal.obj l' ⊗ ofCard 1))
  apply eq_of_heq
  refine (heq_of_eq hL).trans ?_
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine (congr_arg_heq (fun T ↦ .star ◁ (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ T))
    (plusOrdinal_obj_comp_f_g l')).trans ?_
  refine (congr_arg_heq (fun S ↦ S ◁ (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷
    (plusOrdinal.obj l' ⊗ ofCard 1))) hstar_obj).trans ?_
  refine (heq_of_eq hstar).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (heq_of_eq (symm_eqToHom hwr)).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact forgetBot_counit_id l'

private lemma counit_whiskerRight_g_comp (l' r₁ : plus ⟶ plus) :
    ((l' ≫ f) ◁ counit) ▷ (g ≫ (r₁ ≫ f)) =
      eqToHom (by simp) ≫
        ((l' ◁ ((f ◁ counit) ▷ g)) ▷ (r₁ ≫ f)) ≫
      eqToHom (by simp) := by
  have hwa : ((l' ≫ f) ◁ counit) ▷ (g ≫ r₁ ≫ f) ≍
      (((l' ≫ f) ◁ counit) ▷ g) ▷ (r₁ ≫ f) := by
    have h := heq_of_eq (Bicategory.whiskerRight_comp ((l' ≫ f) ◁ counit) g (r₁ ≫ f))
    -- Unfold `Bicategory.associator` before `eqToHom` elimination.
    erw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at h
    exact h
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine hwa.trans ?_
  refine (congr_arg_heq (fun k ↦ (k ▷ g) ▷ (r₁ ≫ f))
    (Bicategory.comp_whiskerLeft l' f counit)).trans ?_
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact (congr_arg_heq (fun k ↦ k ▷ (r₁ ≫ f)) (Bicategory.whisker_assoc l' (f ◁ counit) g)).trans
    (by simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]; rfl)

private lemma forgetBot_counit_g_comp (l' r₁ : plus ⟶ plus) :
    (ofCard 1 ◁ (plusOrdinal.obj r₁ ◁
      (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ plusOrdinal.obj l'))) ▷ ofCard 1 ≍
      forgetBot.map (botOrdinal.map (((l' ≫ f) ◁ counit) ▷ (g ≫ (r₁ ≫ f)))) ▷ ofCard 1 := by
  have hR := congrArg (fun γ ↦ forgetBot.map (botOrdinal.map γ) ▷ ofCard 1)
    (counit_whiskerRight_g_comp l' r₁)
  -- Evaluate RHS (`botOrdinal` -> `adjoinBot`) under `forgetBot` and distribute over `eqToHom`s.
  erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
    eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map,
    MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.eqToHom_whiskerRight,
    botOrdinal_map_whiskerRight_comp_f, plusOrdinal_map_whiskerLeft, plusOrdinal_map_counit] at hR
  simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, eqToHom_map,
    MonoidalCategory.whiskerLeft_eqToHom, MonoidalCategory.eqToHom_whiskerRight] at hR
  have hf := Functor.congr_hom adjoinBot_forgetBot_eq_tensorLeft
    (plusOrdinal.obj r₁ ◁ (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ plusOrdinal.obj l'))
  -- Expose `forgetBot.map (adjoinBot.map _)` on the LHS of `adjoinBot_forgetBot_eq_tensorLeft`.
  change forgetBot.map (adjoinBot.map _) = _ at hf
  have hf' : (ofCard 1 ◁ (plusOrdinal.obj r₁ ◁
      (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ plusOrdinal.obj l'))) ▷ ofCard 1 ≍
      forgetBot.map (adjoinBot.map (plusOrdinal.obj r₁ ◁
        (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ plusOrdinal.obj l'))) ▷ ofCard 1 := by
    have h := heq_of_eq (congrArg (fun k ↦ k ▷ ofCard 1) hf.symm)
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff] at h
    exact h
  have hR' : forgetBot.map (adjoinBot.map (plusOrdinal.obj r₁ ◁
      (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ plusOrdinal.obj l'))) ▷ ofCard 1 ≍
      forgetBot.map (botOrdinal.map (((l' ≫ f) ◁ counit) ▷ (g ≫ (r₁ ≫ f)))) ▷ ofCard 1 := by
    have h := heq_of_eq hR.symm
    simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff] at h
    exact h
  exact hf'.trans hR'

private lemma plusOrdinal_obj_swapPath_g_loopPow (b' : ℕ) :
    plusOrdinal.obj (swapPath (g ≫ ((f ≫ g).loopPow b' ≫ f))) =
      ofCard 1 ⊗ plusOrdinal.obj ((f ≫ g).loopPow b') := by
  have hp : swapPath (g ≫ ((f ≫ g).loopPow b' ≫ f)) = (f ≫ g).loopPow (b' + 1) := by
    apply WalkingAdjunctionQuiver.length_injective
    -- Unfold `≫`, `loopPow`, and `swapPath` lengths across `WalkingAdjunction`.
    erw [length_swapPath, length_comp_eq, length_comp_eq, length_loopPow_eq, length_comp_eq,
      length_loopPow_eq, length_comp_eq, length_g]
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
  have hL := congrArg (fun γ ↦ inclusion.map (cut.map (plusOrdinal.map γ).op).hom)
    (f_whiskerLeft_dualCell_counit l' r)
  -- Evaluate LHS (`plusOrdinal` -> `cut`) and RHS (`botOrdinal` -> `adjoinBot` -> `forgetBot`).
  erw [inclusion_cut_plusOrdinal_eqToHom_comp, plusOrdinal_map_whiskerRight,
    inclusion_cut_eqToHom_comp, inclusion_map_cut_map_whiskerLeft,
    plusOrdinal_map_whiskerLeft, plusOrdinal_map_unit,
    inclusion_cut_eqToHom_comp, inclusion_map_cut_map_whiskerRight,
    cut_map_star_to_ofCard_one] at hL
  apply eq_of_heq
  refine (heq_of_eq hL).trans ?_
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine (congr_arg_heq (fun T ↦ plusOrdinal.obj (swapPath r) ◁
    (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ T)) (plusOrdinal_obj_comp_f_g l')).trans ?_
  refine (congr_arg_heq (fun S ↦ S ◁ (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷
    (plusOrdinal.obj l' ⊗ ofCard 1))) (plusOrdinal_obj_swapPath_g_loopPow b')).trans ?_
  refine (heq_of_eq
    (reassoc_counit_succ_diagram (plusOrdinal.obj l') (plusOrdinal.obj r₁))).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact forgetBot_counit_g_comp l' r₁

private lemma minus_endomorphism_cases (r : minus ⟶ minus) :
    r = 𝟙 minus ∨ ∃ b' : ℕ, r = g ≫ ((f ≫ g).loopPow b' ≫ f) := by
  let k := (plusOrdinal.obj (swapPath r)).card
  cases hk : k with
  | zero =>
    left
    apply WalkingAdjunctionQuiver.length_injective
    have h1 := length_plusSimplex_obj (plusOrdinal.obj (swapPath r))
    -- Unfold `swap_minus` and `swapPath` lengths.
    erw [plusSimplex_obj_plusOrdinal_obj, length_swapPath] at h1
    simp only [k, hk, MulZeroClass.mul_zero] at h1
    -- Unfold `𝟙 minus` path length to match `r.length = 0`.
    erw [length_id_eq]; exact h1
  | succ b' =>
    right
    refine ⟨b', ?_⟩
    apply WalkingAdjunctionQuiver.length_injective
    have h1 := length_plusSimplex_obj (plusOrdinal.obj (swapPath r))
    -- Unfold `swap_minus` and `swapPath` lengths.
    erw [plusSimplex_obj_plusOrdinal_obj, length_swapPath] at h1
    simp only [k, hk] at h1
    -- Unfold `≫`, `loopPow`, `g`, and `f` lengths across `WalkingAdjunction`.
    repeat erw [length_comp_eq]
    repeat erw [length_loopPow_eq]
    repeat erw [length_comp_eq]
    repeat erw [length_f]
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
      eqToHom (by erw [swapPath_eq_loopPow_comp_f p, Category.assoc]; rfl) ≫
        ((f ≫ g).loopPow (topOrdinal.obj p).obj.len ◁ (f ◁ dualCell β)) ≫
      eqToHom (by erw [swapPath_eq_loopPow_comp_f p, Category.assoc]; rfl) := by
  let p' : plus ⟶ plus := (f ≫ g).loopPow (topOrdinal.obj p).obj.len
  have hp := swapPath_eq_loopPow_comp_f p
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
  let m := (topOrdinal.obj p).obj.len
  let p' : plus ⟶ plus := (f ≫ g).loopPow m
  have hmap : minusOrdinal.map (p ◁ β) = (plusOrdinal.map (dualCell (p ◁ β))).op :=
    Quiver.Hom.unop_inj (minusOrdinal_map _)
  rw [hmap, dualCell_whiskerLeft]
  have hL := congrArg (fun γ ↦ inclusion.map (cut.map (plusOrdinal.map γ).op).hom)
    (swapPath_whiskerLeft_eq p β)
  -- Evaluate LHS through `inclusion_cut_plusOrdinal_eqToHom_comp` and `inclusion_cut_eqToHom_comp`.
  erw [inclusion_cut_plusOrdinal_eqToHom_comp, plusOrdinal_map_whiskerLeft,
    inclusion_cut_eqToHom_comp, inclusion_map_cut_map_whiskerRight,
    cut_map_plusOrdinal_whiskerLeft_f_dualCell] at hL
  have hwr := whiskerRight_whiskerRight (forgetBot.map (botOrdinal.map β)) (ofCard 1)
    (plusOrdinal.obj p')
  have hcard : ofCard 1 ⊗ plusOrdinal.obj p' = inclusion.obj (topOrdinal.obj p).obj :=
    augmented_eq_of_card (by
      simp [card_tensorObj, card_ofCard, p', m, plusOrdinal_obj_loopPow, Nat.add_comm])
  -- Unfold `cut_plusOrdinal_eqToHom_comp` on LHS and distribute `I.map` over `eqToHom`s.
  erw [cut_plusOrdinal_eqToHom_comp, Functor.map_comp, Functor.map_comp]
  rw [Functor.map_comp, Functor.map_comp]
  apply eq_of_heq
  -- Eliminate `I.map (eqToHom _)` across `swap` endpoints before comparing underlying maps.
  erw [eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  -- Unfold `I.map (cut.map _)` to `inclusion.map (cut.map _).hom` before applying `hL`.
  change inclusion.map (cut.map (plusOrdinal.map (swapPath p ◁ dualCell β)).op).hom ≍
    inclusion.map (botTopOrdinalSum.map (botOrdinal.map β ×ₘ 𝟙 (topOrdinal.obj p))).hom
  refine (heq_of_eq hL).trans ?_
  -- Push `▷ plusOrdinal.obj p'` through `eqToHom` transports and strip outer transports.
  repeat (first
    | erw [MonoidalCategory.comp_whiskerRight]
    | erw [MonoidalCategory.eqToHom_whiskerRight]
    | erw [eqToHom_comp_heq_iff]
    | erw [comp_eqToHom_heq_iff])
  refine (heq_of_eq hwr).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (congr_arg_heq (fun T ↦ forgetBot.map (botOrdinal.map β) ▷ T) hcard).trans ?_
  exact heq_of_eq (by
    -- Unfold `▷` and `botTopOrdinalSum.map` on `(botOrdinal.map β, 𝟙 _)`.
    change forgetBot.map (botOrdinal.map β) ▷ inclusion.obj (topOrdinal.obj p).obj =
      inclusion.map (tensorHomOf (botOrdinal.map β).hom (𝟙 (topOrdinal.obj p).obj))
    rfl)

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
