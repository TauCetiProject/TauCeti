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

private abbrev cutInclusion : AugmentedSimplexCategoryᵒᵖ ⥤ AugmentedSimplexCategory :=
  cut ⋙ wideSubcategoryInclusion _ ⋙ inclusion

private lemma map_conj_eqToHom_heq {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {a a' b b' : C} {ha : a = a'} {hb : b' = b}
    {f : a ⟶ b} {g : a' ⟶ b'} (h : f = eqToHom ha ≫ g ≫ eqToHom hb) :
    F.map f ≍ F.map g := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]

private lemma map_op_conj_eqToHom_heq {C D : Type*} [Category C] [Category D]
    (F : Cᵒᵖ ⥤ D) {a a' b b' : C} {ha : a = a'} {hb : b' = b}
    {f : a ⟶ b} {g : a' ⟶ b'} (h : f = eqToHom ha ≫ g ≫ eqToHom hb) :
    F.map f.op ≍ F.map g.op := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]

private lemma conj_eqToHom_heq {C : Type*} [Category C] {a a' b b' : C}
    {ha : a = a'} {hb : b' = b} {f : a ⟶ b} {g : a' ⟶ b'}
    (h : f = eqToHom ha ≫ g ≫ eqToHom hb) : f ≍ g := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]

private lemma eq_conj_eqToHom_of_heq {C : Type*} [Category C] {a a' b b' : C}
    {ha : a = a'} {hb : b' = b} {f : a ⟶ b} {g : a' ⟶ b'} (h : f ≍ g) :
    f = eqToHom ha ≫ g ≫ eqToHom hb := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact eq_of_heq h

private lemma whiskerLeft_comp_heq {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h₁ h₂ : c ⟶ d} (η : h₁ ⟶ h₂) :
    (f ≫ g) ◁ η ≍ f ◁ (g ◁ η) := by
  have h := Bicategory.comp_whiskerLeft f g η
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h
  exact conj_eqToHom_heq h

private lemma cut_map_sigma_zero_eq_whisker :
    inclusion.map (cut.map (inclusion.map (SimplexCategory.σ (0 : Fin 1))).op).hom =
      ofCard 1 ◁ (WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1) := by
  have h := Functor.congr_hom inclusion_op_comp_cut (SimplexCategory.σ (0 : Fin 1)).op
  dsimp only [Functor.comp_map] at h
  rw [II.toEndpointPreserving_map_σ_op] at h
  have hcut : (cut.map (inclusion.map (SimplexCategory.σ (0 : Fin 1))).op).hom =
      SimplexCategory.δ (1 : Fin 3) :=
    eq_of_heq ((map_conj_eqToHom_heq (wideSubcategoryInclusion _) h).trans
      (heq_of_eq (EndpointPreserving.δ_hom 0)))
  have hR : ofCard 1 ◁ (WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1) =
      inclusion.map (SimplexCategory.δ (1 : Fin 3)) := by
    have h1 : ofCard 1 ◁ (WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1) =
        inclusion.map (tensorHomOf (𝟙 ⦋0⦌) (inr' ⦋0⦌ ⦋0⦌)) := by
      have hinr : WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1 =
          inr (ofCard 1) (ofCard 1) := by
        rw [inr]; exact (Category.id_comp _).symm
      apply eq_of_heq
      refine (congr_arg_heq (fun k ↦ ofCard 1 ◁ k) hinr).trans ?_
      have h2 : inr (ofCard 1) (ofCard 1) = inclusion.map (inr' ⦋0⦌ ⦋0⦌) := rfl
      have h3 : inclusion.map (tensorHomOf (𝟙 ⦋0⦌) (inr' ⦋0⦌ ⦋0⦌)) =
          ofCard 1 ◁ inr (ofCard 1) (ofCard 1) := by
        rw [inclusion_map_tensorHomOf, ← h2]
        exact (congrArg (· ⊗ₘ _) (inclusion.map_id ⦋0⦌)).trans
          (MonoidalCategory.id_tensorHom (ofCard 1) _)
      exact heq_of_eq h3.symm
    rw [h1]
    apply _root_.AugmentedSimplexCategory.hom_ext; ext i : 2
    rw [toOrderHom_inclusion_map, toOrderHom_inclusion_map]
    cases i using Fin.cases with
    | zero => decide
    | succ j =>
      have hj : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      subst hj; decide
  exact (congrArg inclusion.map hcut).trans hR.symm

private lemma card_plusOrdinal_f_swapPath (q : plus ⟶ minus) :
    (plusOrdinal.obj (f ≫ swapPath q)).card = (botOrdinal.obj q).obj.len + 1 := by
  have hq : (botOrdinal.obj q).obj.len = q.length / 2 :=
    congrArg (fun X : BotPreserving ↦ X.obj.len) (botOrdinal_obj_eq q)
  have hmod : q.length % 2 = 1 := q.walkingAdjunction_length_mod_two
  have hlen : (f ≫ swapPath q).length = 1 + q.length :=
    (Path.length_comp f (swapPath q)).trans (congrArg₂ (· + ·) length_f (length_swapPath q))
  have hp : plusSimplex.obj (plusOrdinal.obj (f ≫ swapPath q)) = f ≫ swapPath q :=
    plusSimplex_obj_plusOrdinal_obj _
  have hl : (f ≫ swapPath q).length = 2 * (plusOrdinal.obj (f ≫ swapPath q)).card :=
    (congrArg Path.length hp).symm.trans (length_plusSimplex_obj _)
  omega

private lemma cut_f_swapPath_eq (q : plus ⟶ minus) :
    inclusion.obj (cut.obj (op (plusOrdinal.obj (f ≫ swapPath q)))).obj =
      forgetBot.obj (botOrdinal.obj q) ⊗ ofCard 1 :=
  eq_of_card_eq (by
    dsimp only [inclusion, WithInitial.incl]
    rw [cut_obj]
    dsimp only [unop_op, EndpointPreserving.mk]
    simp only [card_of, card_tensorObj, forgetBot_obj, card_ofCard]
    exact congrArg (· + 1) (card_plusOrdinal_f_swapPath q))

private lemma reassoc_unit_diagram (A B : AugmentedSimplexCategory) :
    B ◁ ((ofCard 1 ◁ (WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1)) ▷ A) =
      eqToHom (eq_of_card_eq (by simp only [card_tensorObj, card_ofCard]; omega)) ≫
      ((ofCard 1 ◁ (B ◁ (WithInitial.starInitial.to (ofCard 1) ▷ A))) ▷ ofCard 1) ≫
      eqToHom (eq_of_card_eq (by simp only [card_tensorObj, card_ofCard]; omega)) := by
  let O := ofCard 1
  let u := WithInitial.starInitial.to O
  have h1 := whiskerLeft_whiskerRight O (u ▷ O) A
  have h2 := whiskerRight_whiskerRight u O A
  have h3 : u ▷ (A ⊗ O) =
      eqToHom (tensorObj_assoc .star A O).symm ≫ ((u ▷ A) ▷ O) ≫
        eqToHom (tensorObj_assoc O A O) :=
    (conj_eqToHom_iff_heq' _ _ _ _).mpr
      ((conj_eqToHom_iff_heq' _ _ _ _).mp (whiskerRight_whiskerRight u A O)).symm
  have h4 : O ◁ (u ▷ A) ▷ O =
      eqToHom (tensorObj_assoc O (WithInitial.star ⊗ A) O).symm ≫ ((O ◁ (u ▷ A)) ▷ O) ≫
        eqToHom (tensorObj_assoc O (O ⊗ A) O) :=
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
  refine (congr_arg_heq (fun T ↦ B ◁ (O ◁ (u ▷ T))) (tensorObj_comm A O).symm).trans ?_
  refine (congr_arg_heq (fun k ↦ B ◁ (O ◁ k)) h3).trans ?_
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (congr_arg_heq (fun k ↦ B ◁ k) h4).trans ?_
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine h5.trans (h6.trans ?_)
  refine (congr_arg_heq (fun T ↦ (T ◁ (u ▷ A)) ▷ O) (tensorObj_comm B O)).trans ?_
  refine h7.trans ?_
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact HEq.rfl

private lemma whiskerLeft_whiskerLeft_whiskerRight_heq {x y z w v : WalkingAdjunction}
    (u : x ⟶ y) (a : y ⟶ z) {η₀ η₁ : z ⟶ w} (η : η₀ ⟶ η₁) (b : w ⟶ v) :
    u ◁ ((a ◁ η) ▷ b) ≍ ((u ≫ a) ◁ η) ▷ b := by
  have hwa := heq_of_eq (Bicategory.whisker_assoc u (a ◁ η) b).symm
  have hcw := heq_of_eq (congrArg (· ▷ b) (Bicategory.comp_whiskerLeft u a η).symm)
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff] at hwa hcw
  exact hwa.trans hcw

private lemma comp_whiskerLeft_whiskerRight_comp_heq {x y z w v : WalkingAdjunction}
    (l : x ⟶ y) (f₀ : y ⟶ z) {η₀ η₁ : z ⟶ w} (η : η₀ ⟶ η₁) (g₀ : w ⟶ v) (r' : v ⟶ v) :
    ((l ≫ f₀) ◁ η) ▷ (g₀ ≫ r') ≍ (l ◁ ((f₀ ◁ η) ▷ g₀)) ▷ r' := by
  have hcl := heq_of_eq (congrArg (· ▷ (g₀ ≫ r')) (Bicategory.comp_whiskerLeft l f₀ η))
  have hwr := heq_of_eq (Bicategory.whiskerRight_comp (l ◁ (f₀ ◁ η)) g₀ r')
  have hwa2 := heq_of_eq (congrArg (· ▷ r') (Bicategory.whisker_assoc l (f₀ ◁ η) g₀))
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at hcl hwr hwa2
  exact (hcl.trans hwr).trans hwa2

private lemma f_whiskerLeft_dualCell_unit (l r' : plus ⟶ plus) :
    f ◁ dualCell ((l ◁ unit) ▷ (r' ≫ f)) =
      eqToHom (by
        apply WalkingAdjunctionQuiver.length_injective
        have h1 : (l ≫ (f ≫ g)).length = l.length + (f.length + g.length) :=
          (Path.length_comp l _).trans (congrArg (l.length + ·) (Path.length_comp f g))
        have h2 : (r' ≫ f).length = r'.length + f.length := Path.length_comp r' f
        have h3 : ((l ≫ (f ≫ (g ≫ f)) ≫ g) ≫ r').length =
            (l.length + ((f.length + (g.length + f.length)) + g.length)) + r'.length :=
          (Path.length_comp _ r').trans <| congrArg (· + r'.length) <|
            (Path.length_comp l _).trans <| congrArg (l.length + ·) <|
              (Path.length_comp _ g).trans <| congrArg (· + g.length) <|
                (Path.length_comp f _).trans (congrArg (f.length + ·) (Path.length_comp g f))
        have hL : (f ≫ swapPath ((l ≫ (f ≫ g)) ≫ (r' ≫ f))).length =
            f.length + ((l.length + (f.length + g.length)) + (r'.length + f.length)) :=
          (Path.length_comp f _).trans <| congrArg (f.length + ·) <|
            (length_swapPath _).trans <| (Path.length_comp _ _).trans (congrArg₂ (· + ·) h1 h2)
        exact hL.trans (Eq.trans (by rw [length_f, length_g]; omega) h3.symm)) ≫
        ((l ◁ ((f ◁ counit) ▷ g)) ▷ r') ≫
      eqToHom (by
        apply WalkingAdjunctionQuiver.length_injective
        have h1 : (l ≫ 𝟙 plus).length = l.length + 0 :=
          (Path.length_comp l (𝟙 plus)).trans (congrArg (l.length + ·) Path.length_nil)
        have h2 : (r' ≫ f).length = r'.length + f.length := Path.length_comp r' f
        have h3 : ((l ≫ ((f ≫ 𝟙 minus) ≫ g)) ≫ r').length =
            (l.length + (f.length + (0 + g.length))) + r'.length :=
          (Path.length_comp _ r').trans <| congrArg (· + r'.length) <|
            (Path.length_comp l _).trans <| congrArg (l.length + ·) <|
              (Path.length_comp _ g).trans <| congrArg (· + g.length) <|
                (Path.length_comp f (𝟙 minus)).trans (congrArg (f.length + ·) Path.length_nil)
        have hR : (f ≫ swapPath ((l ≫ 𝟙 plus) ≫ (r' ≫ f))).length =
            f.length + ((l.length + 0) + (r'.length + f.length)) :=
          (Path.length_comp f _).trans <| congrArg (f.length + ·) <|
            (length_swapPath _).trans <| (Path.length_comp _ _).trans (congrArg₂ (· + ·) h1 h2)
        exact h3.trans (Eq.trans (by rw [length_f, length_g]; omega) hR.symm)) := by
  have h1 := map_conj_eqToHom_heq (precomp plus (f : plus ⟶ swap plus))
    (dualCell_whiskerRight (l ◁ unit) (r' ≫ f))
  have h2 := map_conj_eqToHom_heq
    (postcomp (swap plus) (swapPath (r' ≫ f)) ⋙ precomp plus (f : plus ⟶ swap plus))
    (dualCell_whiskerLeft l unit)
  have h4 : swapPath (r' ≫ f) = swapPath r' ≫ g :=
    (swapPath_comp r' f).trans (congrArg (swapPath r' ≫ ·) swapPath_f)
  have hmain : f ◁ dualCell ((l ◁ unit) ▷ (r' ≫ f)) ≍ ((l ◁ ((f ◁ counit) ▷ g)) ▷ r') := by
    refine h1.trans (h2.trans ?_)
    refine (congr_arg_heq (fun x : swap plus ⟶ swap minus ↦
      (f : plus ⟶ swap plus) ◁ ((swapPath l ◁ dualCell unit) ▷ x)) h4).trans ?_
    refine (congr_arg_heq (fun γ : g ≫ f ⟶ 𝟙 minus ↦
      (f : plus ⟶ swap plus) ◁ ((swapPath l ◁ γ) ▷ (swapPath r' ≫ g))) dualCell_unit).trans ?_
    refine (whiskerLeft_whiskerLeft_whiskerRight_heq
      (f : plus ⟶ swap plus) (swapPath l) counit (swapPath r' ≫ g)).trans ?_
    refine (congr_arg_heq (fun p : plus ⟶ minus ↦ (p ◁ counit) ▷ (swapPath r' ≫ g))
      (f_comp_swapPath l)).trans ?_
    refine (congr_arg_heq (fun q : minus ⟶ plus ↦ ((l ≫ f) ◁ counit) ▷ q)
      (swapPath_comp_g r')).trans ?_
    exact comp_whiskerLeft_whiskerRight_comp_heq l f counit g r'
  exact eq_conj_eqToHom_of_heq hmain

private lemma f_whiskerLeft_dualCell_counit (l' : plus ⟶ plus) (r : minus ⟶ minus) :
    f ◁ dualCell (((l' ≫ f) ◁ counit) ▷ r) =
      eqToHom (by
        apply WalkingAdjunctionQuiver.length_injective
        have h1 : (((l' ≫ f) ≫ 𝟙 minus) ≫ r).length = ((l'.length + f.length) + 0) + r.length :=
          (Path.length_comp _ r).trans <| congrArg (· + r.length) <|
            (Path.length_comp _ (𝟙 minus)).trans <| congrArg₂ (· + ·) (Path.length_comp l' f)
              Path.length_nil
        have h2 : (((l' ≫ f ≫ g) ≫ 𝟙 plus) ≫ swapPath r).length =
            ((l'.length + (f.length + g.length)) + 0) + r.length :=
          (Path.length_comp _ (swapPath r)).trans <| congrArg₂ (· + ·)
            ((Path.length_comp _ (𝟙 plus)).trans <| congrArg₂ (· + ·)
              ((Path.length_comp l' _).trans (congrArg (l'.length + ·) (Path.length_comp f g)))
              Path.length_nil)
            (length_swapPath r)
        have hL : (f ≫ swapPath (((l' ≫ f) ≫ 𝟙 minus) ≫ r)).length =
            f.length + (((l'.length + f.length) + 0) + r.length) :=
          (Path.length_comp f _).trans <| congrArg (f.length + ·) <|
            (length_swapPath _).trans h1
        exact hL.trans (Eq.trans (by rw [length_f, length_g]; omega) h2.symm)) ≫
        (((l' ≫ f ≫ g) ◁ unit) ▷ swapPath r) ≫
      eqToHom (by
        apply WalkingAdjunctionQuiver.length_injective
        have h1 : (((l' ≫ f ≫ g) ≫ (f ≫ g)) ≫ swapPath r).length =
            ((l'.length + (f.length + g.length)) + (f.length + g.length)) + r.length :=
          (Path.length_comp _ (swapPath r)).trans <| congrArg₂ (· + ·)
            ((Path.length_comp _ (f ≫ g)).trans <| congrArg₂ (· + ·)
              ((Path.length_comp l' _).trans (congrArg (l'.length + ·) (Path.length_comp f g)))
              (Path.length_comp f g))
            (length_swapPath r)
        have h2 : (((l' ≫ f) ≫ (g ≫ f)) ≫ r).length =
            ((l'.length + f.length) + (g.length + f.length)) + r.length :=
          (Path.length_comp _ r).trans <| congrArg (· + r.length) <|
            (Path.length_comp _ (g ≫ f)).trans <|
              congrArg₂ (· + ·) (Path.length_comp l' f) (Path.length_comp g f)
        have hR : (f ≫ swapPath (((l' ≫ f) ≫ (g ≫ f)) ≫ r)).length =
            f.length + (((l'.length + f.length) + (g.length + f.length)) + r.length) :=
          (Path.length_comp f _).trans <| congrArg (f.length + ·) <|
            (length_swapPath _).trans h2
        exact h1.trans (Eq.trans (by rw [length_f, length_g]; omega) hR.symm)) := by
  have h1 := map_conj_eqToHom_heq (precomp plus (f : plus ⟶ swap plus))
    (dualCell_whiskerRight ((l' ≫ f) ◁ counit) r)
  have h2 := map_conj_eqToHom_heq
    (postcomp (swap plus) (swapPath r) ⋙ precomp plus (f : plus ⟶ swap plus))
    (dualCell_whiskerLeft (l' ≫ f) counit)
  have hf : (f : plus ⟶ swap plus) ≫ swapPath (l' ≫ f) = l' ≫ f ≫ g := by
    apply WalkingAdjunctionQuiver.length_injective
    have hl : (l' ≫ f).length = l'.length + f.length := Path.length_comp l' f
    have hr : (l' ≫ f ≫ g).length = l'.length + (f.length + g.length) :=
      (Path.length_comp l' _).trans (congrArg (l'.length + ·) (Path.length_comp f g))
    have hL : (f ≫ swapPath (l' ≫ f)).length = f.length + (l'.length + f.length) :=
      (Path.length_comp f _).trans <| congrArg (f.length + ·) <| (length_swapPath _).trans hl
    exact hL.trans (Eq.trans (by rw [length_f, length_g]; omega) hr.symm)
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine h1.trans (h2.trans ?_)
  refine (congr_arg_heq (fun γ : 𝟙 plus ⟶ swapPath (g ≫ f) ↦
    (f : plus ⟶ swap plus) ◁ ((swapPath (l' ≫ f) ◁ γ) ▷ swapPath r)) dualCell_counit).trans ?_
  refine (whiskerLeft_whiskerLeft_whiskerRight_heq
    (f : plus ⟶ swap plus) (swapPath (l' ≫ f)) unit (swapPath r)).trans ?_
  exact congr_arg_heq (fun p : plus ⟶ plus ↦ (p ◁ unit) ▷ swapPath r) hf

private lemma reassoc_counit_succ_diagram (A B : AugmentedSimplexCategory) :
    ((ofCard 1 ⊗ B) ◁ (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ (A ⊗ ofCard 1))) =
      eqToHom (eq_of_card_eq (by simp only [card_tensorObj, card_ofCard]; omega)) ≫
      ((ofCard 1 ◁ (B ◁ (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ A))) ▷ ofCard 1) ≫
      eqToHom (eq_of_card_eq (by simp only [card_tensorObj, card_ofCard]; omega)) := by
  let s := inclusion.map (SimplexCategory.σ (0 : Fin 1))
  have h1 := ((conj_eqToHom_iff_heq' _ _ _ _).mp
    (whiskerLeft_whiskerRight (ofCard 1) (B ◁ (s ▷ A)) (ofCard 1))).symm
  have h2 : B ◁ s ▷ A ▷ ofCard 1 =
      eqToHom (tensorObj_assoc B (inclusion.obj ⦋1⦌ ⊗ A) (ofCard 1)).symm ≫
        (B ◁ (s ▷ A)) ▷ ofCard 1 ≫
      eqToHom (tensorObj_assoc B (inclusion.obj ⦋0⦌ ⊗ A) (ofCard 1)) :=
    (conj_eqToHom_iff_heq' _ _ _ _).mpr
      ((conj_eqToHom_iff_heq' _ _ _ _).mp (whiskerLeft_whiskerRight B (s ▷ A) (ofCard 1))).symm
  have h3 : s ▷ (A ⊗ ofCard 1) =
      eqToHom (tensorObj_assoc (inclusion.obj ⦋1⦌) A (ofCard 1)).symm ≫
        (s ▷ A) ▷ ofCard 1 ≫
      eqToHom (tensorObj_assoc (inclusion.obj ⦋0⦌) A (ofCard 1)) :=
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

private lemma cutInclusion_map_plusOrdinal_whiskerRight_whiskerLeft
    (A : plus ⟶ plus) {p q : plus ⟶ plus} (α : p ⟶ q) (S : plus ⟶ plus) :
    cutInclusion.map (plusOrdinal.map ((A ◁ α) ▷ S)).op ≍
      plusOrdinal.obj S ◁
        (cutInclusion.map (plusOrdinal.map α).op ▷ plusOrdinal.obj A) := by
  have h1 := map_op_conj_eqToHom_heq cutInclusion (plusOrdinal_map_whiskerRight (A ◁ α) S)
  have h2 := heq_of_eq (inclusion_map_cut_map_whiskerLeft (plusOrdinal.obj S)
    (plusOrdinal.map (A ◁ α)))
  have h3 := map_op_conj_eqToHom_heq (cutInclusion ⋙ tensorLeft (plusOrdinal.obj S))
    (plusOrdinal_map_whiskerLeft A α)
  have h4 := congr_arg_heq (fun k ↦ plusOrdinal.obj S ◁ k)
    (inclusion_map_cut_map_whiskerRight (plusOrdinal.map α) (plusOrdinal.obj A))
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at h2 h4
  exact h1.trans (h2.trans (h3.trans h4))

end Helpers

/-! ### Objects and right whiskering -/

/-- Under cut duality, the negative endomorphism ordinal of a mixed composite
`p ≫ q` is the disjoint ordinal sum of `botOrdinal.obj q` and `topOrdinal.obj p`. -/
theorem cut_minusOrdinal_obj_comp (p : minus ⟶ plus) (q : plus ⟶ minus) :
    cut.obj (minusOrdinal.obj (p ≫ q)) =
      botTopOrdinalSum.obj (botOrdinal.obj q, topOrdinal.obj p) := by
  have hp : (topOrdinal.obj p).obj.len = p.length / 2 :=
    congrArg (fun X : TopPreserving ↦ X.obj.len) (topOrdinal_obj_eq p)
  have hq : (botOrdinal.obj q).obj.len = q.length / 2 :=
    congrArg (fun X : BotPreserving ↦ X.obj.len) (botOrdinal_obj_eq q)
  have hpmod : p.length % 2 = 1 := p.walkingAdjunction_length_mod_two
  have hqmod : q.length % 2 = 1 := q.walkingAdjunction_length_mod_two
  have hpq : (p ≫ q).length = p.length + q.length := Path.length_comp p q
  have hsp : plusSimplex.obj (plusOrdinal.obj (swapPath (p ≫ q))) = swapPath (p ≫ q) :=
    plusSimplex_obj_plusOrdinal_obj _
  have hl : (p ≫ q).length = 2 * (plusOrdinal.obj (swapPath (p ≫ q))).card :=
    (length_swapPath _).symm.trans ((congrArg Path.length hsp).symm.trans
      (length_plusSimplex_obj _))
  apply WideSubcategory.ext; apply _root_.SimplexCategory.ext
  rw [cut_obj, minusOrdinal_obj, botTopOrdinalSum_obj]
  dsimp only [unop_op, EndpointPreserving.mk, len_mk]
  omega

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
    have hq : (botOrdinal.obj r).obj.len = r.length / 2 :=
      congrArg (fun X : BotPreserving ↦ X.obj.len) (botOrdinal_obj_eq r)
    have hmod : r.length % 2 = 1 := r.walkingAdjunction_length_mod_two
    have hrlen : (g ≫ r').length = g.length + (botOrdinal.obj r).obj.len * (f.length + g.length) :=
      (Path.length_comp g r').trans <| congrArg (g.length + ·) <|
        (Path.length_loopPow (f ≫ g) _).trans (congrArg (_ * ·) (Path.length_comp f g))
    exact (length_swapPath r).trans (Eq.trans (by rw [length_f, length_g]; omega) hrlen.symm)
  have hr' : BotPreserving.mk (plusOrdinal.obj r').card = botOrdinal.obj r := by
    apply WideSubcategory.ext; apply _root_.SimplexCategory.ext
    simp [r', plusOrdinal_obj_loopPow, card_ofCard]
  have h1 := map_op_conj_eqToHom_heq (plusOrdinal.op ⋙ cut) (dualCell_whiskerRight α r)
  have h2 := map_op_conj_eqToHom_heq cut (plusOrdinal_map_whiskerRight_g_comp (dualCell α) r')
  have hhr : cut.map (plusOrdinal.map (dualCell α ▷ swapPath r)).op ≍
      cut.map (plusOrdinal.map (dualCell α ▷ (g ≫ r'))).op :=
    congr_arg_heq (fun x : minus ⟶ plus ↦
      cut.map (plusOrdinal.map (dualCell α ▷ x)).op) hr
  have hrhs := cut_map_whiskerLeft_forgetBot (plusOrdinal.obj r') (botOrdinal.map (dualCell α))
  rw [Quiver.Hom.unop_inj (minusOrdinal_map (α ▷ r))]
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine h1.trans (hhr.trans (h2.trans ((heq_of_eq hrhs).trans ?_)))
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact congr_arg_heq
    (fun X : BotPreserving ↦ botTopOrdinalSum.map (𝟙 X ×ₘ topOrdinal.map α)) hr'

/-! ### Left whiskering -/

private lemma cut_map_plusOrdinal_whiskerLeft_f_dualCell_unit
    (l r' : plus ⟶ plus) :
    inclusion.map (cut.map (plusOrdinal.map (f ◁ dualCell ((l ◁ unit) ▷ (r' ≫ f)))).op).hom =
      eqToHom (cut_f_swapPath_eq ((l ≫ 𝟙 plus) ≫ (r' ≫ f))) ≫
      (forgetBot.map (botOrdinal.map ((l ◁ unit) ▷ (r' ≫ f))) ▷ ofCard 1) ≫
      eqToHom (cut_f_swapPath_eq ((l ≫ (f ≫ g)) ≫ (r' ≫ f))).symm := by
  have hL : cutInclusion.map (plusOrdinal.map (f ◁ dualCell ((l ◁ unit) ▷ (r' ≫ f)))).op ≍
      cutInclusion.map (plusOrdinal.map ((l ◁ ((f ◁ counit) ▷ g)) ▷ r')).op :=
    map_op_conj_eqToHom_heq (plusOrdinal.op ⋙ cutInclusion) (f_whiskerLeft_dualCell_unit l r')
  have hmid := cutInclusion_map_plusOrdinal_whiskerRight_whiskerLeft l ((f ◁ counit) ▷ g) r'
  have hcounit : cutInclusion.map (plusOrdinal.map ((f ◁ counit) ▷ g)).op =
      ofCard 1 ◁ (WithInitial.starInitial.to (ofCard 1) ▷ ofCard 1) := by
    dsimp only [cutInclusion, Functor.comp_map, wideSubcategoryInclusion, wideInducedFunctor]
    rw [plusOrdinal_map_counit]
    exact cut_map_sigma_zero_eq_whisker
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
  refine (congr_arg_heq (fun k ↦ plusOrdinal.obj r' ◁ (k ▷ plusOrdinal.obj l)) hcounit).trans ?_
  refine (heq_of_eq (reassoc_unit_diagram (plusOrdinal.obj l) (plusOrdinal.obj r'))).trans ?_
  simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, eqToHom_map, MonoidalCategory.eqToHom_whiskerRight,
    MonoidalCategory.whiskerLeft_eqToHom, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_comp_eqToHom_iff, heq_eqToHom_comp_iff]
  exact hf'

private lemma plusOrdinal_obj_comp_f_g (l' : plus ⟶ plus) :
    plusOrdinal.obj (l' ≫ f ≫ g) = plusOrdinal.obj l' ⊗ ofCard 1 := by
  have h1 : plusOrdinal.obj (f ≫ g) = ofCard 1 :=
    (congrArg plusOrdinal.obj (Quiver.Path.loopPow_one (f ≫ g)).symm).trans
      (plusOrdinal_obj_loopPow 1)
  rw [plusOrdinal_obj_comp, h1]
  exact tensorObj_comm _ _

private lemma forgetBot_botOrdinal_map_whiskerLeft_counit (l' : plus ⟶ plus) :
    forgetBot.map (botOrdinal.map ((l' ≫ f) ◁ counit)) =
      eqToHom (by
        rw [botOrdinal_obj_eq, forgetBot_obj]
        exact eq_of_card_eq (by
          have hl := length_plusSimplex_obj (plusOrdinal.obj l')
          have h1 : ((l' ≫ f) ≫ (g ≫ f)).length = (l'.length + f.length) + (g.length + f.length) :=
            (Path.length_comp _ _).trans (congrArg₂ (· + ·) (Path.length_comp l' f)
              (Path.length_comp g f))
          rw [plusSimplex_obj_plusOrdinal_obj] at hl
          dsimp only [BotPreserving.mk, inclusion, WithInitial.incl]
          simp only [card_of, card_tensorObj]
          rw [h1, length_f, length_g]
          omega)) ≫
        (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ plusOrdinal.obj l') ≫
      eqToHom (by
        rw [Category.comp_id, ← plusOrdinal_obj_comp_g, Category.assoc, plusOrdinal_obj_comp_f_g]
        exact eq_of_card_eq (by
          dsimp only [inclusion, WithInitial.incl]
          simp only [card_tensorObj, card_of, card_ofCard]
          omega)) := by
  have h1 := heq_of_eq (congrArg (fun γ ↦ forgetBot.map (botOrdinal.map γ))
    (Bicategory.comp_whiskerLeft l' f counit))
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Functor.map_comp, eqToHom_map,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at h1
  have h2 : forgetBot.map (botOrdinal.map (l' ◁ (f ◁ counit))) ≍
      inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ plusOrdinal.obj l' := by
    have h2a := map_conj_eqToHom_heq forgetBot (botOrdinal_map_whiskerLeft l' (f ◁ counit))
    have h2b := congr_arg_heq
      (fun (x : BotPreserving.mk 1 ⟶ BotPreserving.mk 0) ↦
        forgetBot.map (BotPreserving.ordinalSum.map (Prod.mkHom x (𝟙 (plusOrdinal.obj l')))))
      botOrdinal_map_whiskerLeft_counit
    have hs :=
      inclusion_map_ordinalSumRight (BotPreserving.σ (0 : Fin 1)).hom (𝟙 (plusOrdinal.obj l'))
    rw [MonoidalCategory.tensorHom_id] at hs
    refine h2a.trans (h2b.trans ((conj_eqToHom_heq hs).trans ?_))
    exact congr_arg_heq (fun x ↦ inclusion.map x ▷ plusOrdinal.obj l')
      (BotPreserving.σ_hom (0 : Fin 1))
  exact eq_conj_eqToHom_of_heq (h1.trans h2)

private lemma cut_map_plusOrdinal_whiskerLeft_f_dualCell_counit_zero
    (l' : plus ⟶ plus) :
    inclusion.map (cut.map (plusOrdinal.map
      (f ◁ dualCell (((l' ≫ f) ◁ counit) ▷ 𝟙 minus))).op).hom =
      eqToHom (cut_f_swapPath_eq (((l' ≫ f) ≫ (g ≫ f)) ≫ 𝟙 minus)) ≫
      (forgetBot.map (botOrdinal.map (((l' ≫ f) ◁ counit) ▷ 𝟙 minus)) ▷ ofCard 1) ≫
      eqToHom (cut_f_swapPath_eq (((l' ≫ f) ≫ 𝟙 minus) ≫ 𝟙 minus)).symm := by
  have hL : cutInclusion.map (plusOrdinal.map (f ◁ dualCell (((l' ≫ f) ◁ counit) ▷ 𝟙 minus))).op ≍
      cutInclusion.map (plusOrdinal.map (((l' ≫ f ≫ g) ◁ unit) ▷ swapPath (𝟙 minus))).op :=
    map_op_conj_eqToHom_heq (plusOrdinal.op ⋙ cutInclusion)
      (f_whiskerLeft_dualCell_counit l' (𝟙 minus))
  have hmid := cutInclusion_map_plusOrdinal_whiskerRight_whiskerLeft
    (l' ≫ f ≫ g) unit (swapPath (𝟙 minus))
  have hunit : cutInclusion.map (plusOrdinal.map unit).op =
      inclusion.map (SimplexCategory.σ (0 : Fin 1)) := by
    dsimp only [cutInclusion, Functor.comp_map, wideSubcategoryInclusion, wideInducedFunctor]
    rw [plusOrdinal_map_unit]
    exact congrArg inclusion.map (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
  have hR := heq_of_eq (congrArg (fun γ ↦ forgetBot.map (botOrdinal.map γ) ▷ ofCard 1)
    (Bicategory.whiskerRight_id ((l' ≫ f) ◁ counit)))
  simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    Functor.map_comp, eqToHom_map, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.eqToHom_whiskerRight, forgetBot_botOrdinal_map_whiskerLeft_counit,
    Category.assoc, eqToHom_trans, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at hR
  have hstar_obj : plusOrdinal.obj (swapPath (𝟙 minus)) = .star :=
    congrArg unop minusOrdinal_obj_id
  have hwr := ((conj_eqToHom_iff_heq' _ _ _ _).mp
    (whiskerRight_whiskerRight (inclusion.map (SimplexCategory.σ (0 : Fin 1)))
      (plusOrdinal.obj l') (ofCard 1))).symm
  have hstar := star_whiskerLeft
    (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ (plusOrdinal.obj l' ⊗ ofCard 1))
  apply eq_of_heq
  refine (hL.trans hmid).trans ?_
  refine (congr_arg_heq (fun x ↦ plusOrdinal.obj (swapPath (𝟙 minus)) ◁
    (x ▷ plusOrdinal.obj (l' ≫ f ≫ g))) hunit).trans ?_
  refine (congr_arg_heq (fun T ↦ plusOrdinal.obj (swapPath (𝟙 minus)) ◁
    (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ T)) (plusOrdinal_obj_comp_f_g l')).trans ?_
  refine (congr_arg_heq (fun S ↦ S ◁ (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷
    (plusOrdinal.obj l' ⊗ ofCard 1))) hstar_obj).trans ?_
  refine (heq_of_eq hstar).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact hwr.trans hR.symm

private lemma plusOrdinal_obj_swapPath_g_loopPow (b' : ℕ) :
    plusOrdinal.obj (swapPath (g ≫ ((f ≫ g).loopPow b' ≫ f))) =
      ofCard 1 ⊗ plusOrdinal.obj ((f ≫ g).loopPow b') := by
  have hp : (swapPath (g ≫ ((f ≫ g).loopPow b' ≫ f)) : plus ⟶ plus) =
      (f ≫ g).loopPow (b' + 1) := by
    apply WalkingAdjunctionQuiver.length_injective
    have hl : (g ≫ ((f ≫ g).loopPow b' ≫ f)).length =
        g.length + (b' * (f.length + g.length) + f.length) :=
      (Path.length_comp g _).trans <| congrArg (g.length + ·) <|
        (Path.length_comp _ f).trans <| congrArg (· + f.length) <|
          (Path.length_loopPow (f ≫ g) b').trans (congrArg (b' * ·) (Path.length_comp f g))
    have hr : ((f ≫ g).loopPow (b' + 1)).length = (b' + 1) * (f.length + g.length) :=
      (Path.length_loopPow (f ≫ g) _).trans (congrArg ((b' + 1) * ·) (Path.length_comp f g))
    exact (length_swapPath _).trans
      (hl.trans (Eq.trans (by rw [length_f, length_g]; omega) hr.symm))
  rw [congrArg plusOrdinal.obj hp, plusOrdinal_obj_loopPow]
  exact eq_of_card_eq (by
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
  have hL : cutInclusion.map (plusOrdinal.map (f ◁ dualCell (((l' ≫ f) ◁ counit) ▷ r))).op ≍
      cutInclusion.map (plusOrdinal.map (((l' ≫ f ≫ g) ◁ unit) ▷ swapPath r)).op :=
    map_op_conj_eqToHom_heq (plusOrdinal.op ⋙ cutInclusion) (f_whiskerLeft_dualCell_counit l' r)
  have hmid := cutInclusion_map_plusOrdinal_whiskerRight_whiskerLeft
    (l' ≫ f ≫ g) unit (swapPath r)
  have hunit : cutInclusion.map (plusOrdinal.map unit).op =
      inclusion.map (SimplexCategory.σ (0 : Fin 1)) := by
    dsimp only [cutInclusion, Functor.comp_map, wideSubcategoryInclusion, wideInducedFunctor]
    rw [plusOrdinal_map_unit]
    exact congrArg inclusion.map (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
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
  refine (congr_arg_heq (fun x ↦ plusOrdinal.obj (swapPath r) ◁
    (x ▷ plusOrdinal.obj (l' ≫ f ≫ g))) hunit).trans ?_
  refine (congr_arg_heq (fun T ↦ plusOrdinal.obj (swapPath r) ◁
    (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ T)) (plusOrdinal_obj_comp_f_g l')).trans ?_
  refine (congr_arg_heq (fun S ↦ S ◁ (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷
    (plusOrdinal.obj l' ⊗ ofCard 1))) (plusOrdinal_obj_swapPath_g_loopPow b')).trans ?_
  refine (heq_of_eq
    (reassoc_counit_succ_diagram (plusOrdinal.obj l') (plusOrdinal.obj r₁))).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact hf'.trans hR'

private lemma cut_map_plusOrdinal_whiskerLeft_f_dualCell_id (p : plus ⟶ minus) :
    inclusion.map (cut.map (plusOrdinal.map (f ◁ dualCell (𝟙 p))).op).hom =
      𝟙 (inclusion.obj (cut.obj (op (plusOrdinal.obj (f ≫ swapPath p)))).obj) := by
  let fp : plus ⟶ plus := f ≫ swapPath p
  have hwl : f ◁ dualCell (𝟙 p) = 𝟙 fp := by
    rw [dualCell_id]
    exact Bicategory.whiskerLeft_id (b := swap plus) (c := swap minus) f (swapPath p)
  have h1 : plusOrdinal.map (𝟙 fp) = 𝟙 (plusOrdinal.obj fp) := plusOrdinal.map_id fp
  have h2 := congrArg (fun x ↦ inclusion.map (cut.map x.op).hom) h1
  rw [op_id, cut.map_id, WideSubcategory.id_def, inclusion.map_id] at h2
  exact (congrArg (fun x ↦ inclusion.map (cut.map (plusOrdinal.map x).op).hom) hwl).trans h2

private lemma cut_map_plusOrdinal_whiskerLeft_f_dualCell_comp
    {q₁ q₂ q₃ : plus ⟶ minus} (α : q₁ ⟶ q₂) (γ : q₂ ⟶ q₃) :
    inclusion.map (cut.map (plusOrdinal.map (f ◁ dualCell (α ≫ γ))).op).hom =
      inclusion.map (cut.map (plusOrdinal.map (f ◁ dualCell α)).op).hom ≫
        inclusion.map (cut.map (plusOrdinal.map (f ◁ dualCell γ)).op).hom := by
  let f1 : plus ⟶ plus := f ≫ swapPath q₁
  let f2 : plus ⟶ plus := f ≫ swapPath q₂
  let f3 : plus ⟶ plus := f ≫ swapPath q₃
  let c1 : f2 ⟶ f1 := f ◁ dualCell α
  let c2 : f3 ⟶ f2 := f ◁ dualCell γ
  have hwl : f ◁ dualCell (α ≫ γ) = c2 ≫ c1 := by
    rw [dualCell_comp]
    exact Bicategory.whiskerLeft_comp (b := swap plus) (c := swap minus) f
      (dualCell γ) (dualCell α)
  have h1 : plusOrdinal.map (c2 ≫ c1) = plusOrdinal.map c2 ≫ plusOrdinal.map c1 :=
    plusOrdinal.map_comp c2 c1
  have h2 := congrArg (fun x ↦ inclusion.map (cut.map x.op).hom) h1
  rw [op_comp, cut.map_comp, WideSubcategory.comp_def, inclusion.map_comp] at h2
  exact (congrArg (fun x ↦ inclusion.map (cut.map (plusOrdinal.map x).op).hom) hwl).trans h2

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
      rw [cut_map_plusOrdinal_whiskerLeft_f_dualCell_id p,
        botOrdinal.map_id, forgetBot.map_id, MonoidalCategory.id_whiskerRight]
      exact eq_conj_eqToHom_of_heq (congr_arg_heq (fun X ↦ 𝟙 X) (cut_f_swapPath_eq p))
    comp_mem := fun {q₁ q₂ q₃} α γ hα hγ ↦ by
      dsimp only [W] at hα hγ ⊢
      rw [cut_map_plusOrdinal_whiskerLeft_f_dualCell_comp α γ, hα, hγ,
        botOrdinal.map_comp, forgetBot.map_comp, MonoidalCategory.comp_whiskerRight]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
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
      eqToHom (by
        exact (congrArg (· ≫ swapPath r) (loopPow_comp_f_botOrdinal_obj (swapPath p)).symm).trans
          (Path.comp_assoc _ f (swapPath r))) ≫
        ((f ≫ g).loopPow (topOrdinal.obj p).obj.len ◁ (f ◁ dualCell β)) ≫
      eqToHom (by
        exact (Path.comp_assoc _ f (swapPath q)).symm.trans
          (congrArg (· ≫ swapPath q) (loopPow_comp_f_botOrdinal_obj (swapPath p)))) := by
  let p' : plus ⟶ plus := (f ≫ g).loopPow (topOrdinal.obj p).obj.len
  have hp : swapPath p = p' ≫ f := (loopPow_comp_f_botOrdinal_obj (swapPath p)).symm
  have hcw := whiskerLeft_comp_heq p' f (dualCell β)
  have hmain : swapPath p ◁ dualCell β ≍ p' ◁ (f ◁ dualCell β) :=
    (congr_arg_heq (fun t : plus ⟶ minus ↦ t ◁ dualCell β) hp).trans hcw
  exact eq_conj_eqToHom_of_heq hmain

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
  rw [Quiver.Hom.unop_inj (minusOrdinal_map (p ◁ β))]
  have h0 := map_op_conj_eqToHom_heq (plusOrdinal.op ⋙ cutInclusion) (dualCell_whiskerLeft p β)
  have h1 := map_op_conj_eqToHom_heq (plusOrdinal.op ⋙ cutInclusion) (swapPath_whiskerLeft_eq p β)
  have h2 := map_op_conj_eqToHom_heq cutInclusion
    (plusOrdinal_map_whiskerLeft p' (f ◁ dualCell β))
  have h3 := heq_of_eq (inclusion_map_cut_map_whiskerRight
    (plusOrdinal.map (f ◁ dualCell β)) (plusOrdinal.obj p'))
  simp only [Category.assoc, eqToHom_trans, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    cut_map_plusOrdinal_whiskerLeft_f_dualCell, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.eqToHom_whiskerRight] at h3
  have hwr := whiskerRight_whiskerRight (forgetBot.map (botOrdinal.map β)) (ofCard 1)
    (plusOrdinal.obj p')
  have hcard : ofCard 1 ⊗ plusOrdinal.obj p' = inclusion.obj (topOrdinal.obj p).obj :=
    eq_of_card_eq (by
      dsimp only [inclusion, WithInitial.incl]
      simp [card_tensorObj, card_ofCard, p', plusOrdinal_obj_loopPow, Nat.add_comm])
  have hrhs : I.map (botTopOrdinalSum.map (botOrdinal.map β ×ₘ 𝟙 (topOrdinal.obj p))) =
      forgetBot.map (botOrdinal.map β) ▷ inclusion.obj (topOrdinal.obj p).obj := by
    dsimp only [I]
    rw [Functor.comp_map]
    dsimp only [wideSubcategoryInclusion, wideInducedFunctor]
    rw [botTopOrdinalSum_map_hom]
    have hincl := inclusion_map_tensorHomOf (botOrdinal.map β).hom (𝟙 (topOrdinal.obj p).obj)
    exact hincl.trans ((congrArg (_ ⊗ₘ ·) (inclusion.map_id (topOrdinal.obj p).obj)).trans
      (MonoidalCategory.tensorHom_id _ (inclusion.obj (topOrdinal.obj p).obj)))
  apply eq_of_heq
  simp only [Functor.map_comp, eqToHom_map, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine h0.trans (h1.trans (h2.trans (h3.trans ((heq_of_eq hwr).trans ?_))))
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine (congr_arg_heq (fun T ↦ forgetBot.map (botOrdinal.map β) ▷ T) hcard).trans ?_
  exact heq_of_eq hrhs.symm

/-! ### Horizontal composition functors -/

/-- Under `cut`, the horizontal composite cell `α ▷ q₁ ≫ p₂ ◁ β` is
`botTopOrdinalSum.map (botOrdinal.map β ×ₘ topOrdinal.map α)` up to boundary transports. -/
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
