/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.TopOrdinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation
public import Mathlib.CategoryTheory.Functor.Currying
import TauCeti.CategoryTheory.EqToHom

/-!
# Horizontal composition of mixed and positive walking-adjunction cells

Prepending the generating left adjoint `f` to a path from `minus` to `plus`
forgets preservation of the greatest vertex in its top-preserving ordinal
interpretation. Consequently, horizontal composition of a mixed cell from
`minus` to `plus` with a positive endomorphism cell is top-preserving ordinal
sum in reversed factor order: the positive ordinal comes first, and the
top-preserving ordinal comes second.

This gives the equality of the full two-variable composition functor together
with both whiskering specializations and explicit boundary transports. Positive
source and target paths may be empty.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal sum in Mathlib through its top-preserving
restriction, together with Mathlib's uncurrying of bicategorical composition.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Opposite Simplicial
open TauCeti.AugmentedSimplexCategory TauCeti.SimplexCategory
open _root_.AugmentedSimplexCategory _root_.SimplexCategory
open scoped CategoryTheory.Prod

private theorem whiskerLeft_whiskerLeft_whiskerRight_heq
    {a b c d e : WalkingAdjunction} (p : a ⟶ b) (q : b ⟶ c)
    {u v : c ⟶ d} (α : u ⟶ v) (r : d ⟶ e) :
    p ◁ ((q ◁ α) ▷ r) ≍ ((p ≫ q) ◁ α) ▷ r := by
  rw [Bicategory.whisker_assoc_symm]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rw [Bicategory.comp_whiskerLeft_symm]
  simp only [Bicategory.comp_whiskerRight, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.eqToHom_whiskerRight, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rfl

private theorem precomp_f_unit_mem (l : minus ⟶ plus) (r : plus ⟶ plus) :
    plusOrdinal.map (f ◁ ((l ◁ unit) ▷ r)) ≍
      inclusion.map (topOrdinal.map ((l ◁ unit) ▷ r)).hom := by
  obtain ⟨a, rfl⟩ : ∃ a, l = (g ≫ f).loopPow a ≫ g :=
    ⟨(topOrdinal.obj l).obj.len, (loopPow_comp_g_topOrdinal_obj l).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = (f ≫ g).loopPow b :=
    ⟨(plusOrdinal.obj r).card, by
      rw [← plusSimplex_obj_ofCard _, ofCard_card, plusSimplex_obj_plusOrdinal_obj]⟩
  have hfl : f ≫ ((g ≫ f).loopPow a ≫ g) = (f ≫ g).loopPow (a + 1) := by
    apply WalkingAdjunctionQuiver.length_injective
    simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
    omega
  have hcell : f ◁ ((((g ≫ f).loopPow a ≫ g) ◁ unit) ▷ (f ≫ g).loopPow b) ≍
      ((f ≫ g).loopPow (a + 1) ◁ unit) ▷ (f ≫ g).loopPow b :=
    (whiskerLeft_whiskerLeft_whiskerRight_heq _ _ _ _).trans
      (congr_arg_heq (fun s ↦ (s ◁ unit) ▷ (f ≫ g).loopPow b) hfl)
  have hlhs := (plusOrdinal.map_heq (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
      omega)
    (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
      omega) hcell).trans
    (plusOrdinal_map_unit_whiskered (n := a + 1) (m := b) (k := a + b) (by omega))
  have hrhs := (wideSubcategoryInclusion preservesTop ⋙ inclusion).map_heq
    (by rw [topOrdinal_obj_eq]; congr 1
        simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_g, length_id]; omega)
    (by rw [topOrdinal_obj_eq]; congr 1
        simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f, length_g]; omega)
    (topOrdinal_map_unit_whiskered a b)
  have hδ : inclusion.map (_root_.SimplexCategory.δ (n := a + b) ⟨b, by omega⟩) ≍
      (wideSubcategoryInclusion preservesTop ⋙ inclusion).map
        (TopPreserving.δ (n := a + b) ⟨b, by omega⟩) := by
    simp only [Functor.comp_map, wideSubcategoryInclusion.map, TopPreserving.δ_hom]
    have hi : (⟨b, by omega⟩ : Fin (a + b + 1)).castSucc = ⟨b, by omega⟩ := Fin.ext rfl
    rw [hi]
    rfl
  exact hlhs.trans (hδ.trans hrhs.symm)

private theorem precomp_f_counit_mem (l : minus ⟶ minus) (r : minus ⟶ plus) :
    plusOrdinal.map (f ◁ ((l ◁ counit) ▷ r)) ≍
      inclusion.map (topOrdinal.map ((l ◁ counit) ▷ r)).hom := by
  obtain ⟨a, rfl⟩ : ∃ a, l = (g ≫ f).loopPow a := by
    refine ⟨l.length / 2, WalkingAdjunctionQuiver.length_injective _ _ ?_⟩
    have hev : l.length % 2 = 0 := l.walkingAdjunction_length_mod_two
    rw [length_gf_loopPow]; omega
  obtain ⟨b, rfl⟩ : ∃ b, r = (g ≫ f).loopPow b ≫ g :=
    ⟨(topOrdinal.obj r).obj.len, (loopPow_comp_g_topOrdinal_obj r).symm⟩
  have hfl : f ≫ (g ≫ f).loopPow a = (f ≫ g).loopPow a ≫ f := by
    apply WalkingAdjunctionQuiver.length_injective
    simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f]
    omega
  have hr' : (g ≫ f).loopPow b ≫ g = g ≫ (f ≫ g).loopPow b := by
    apply WalkingAdjunctionQuiver.length_injective
    simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_g]
    omega
  have hcell : f ◁ (((g ≫ f).loopPow a ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g)) ≍
      (((f ≫ g).loopPow a ≫ f) ◁ counit) ▷ (g ≫ (f ≫ g).loopPow b) :=
    (whiskerLeft_whiskerLeft_whiskerRight_heq _ _ _ _).trans
      ((congr_arg_heq (fun s ↦ (s ◁ counit) ▷ ((g ≫ f).loopPow b ≫ g)) hfl).trans
        (congr_arg_heq (fun t ↦ (((f ≫ g).loopPow a ≫ f) ◁ counit) ▷ t) hr'))
  have hlhs := (plusOrdinal.map_heq (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
      omega)
    (by
      apply WalkingAdjunctionQuiver.length_injective
      simp only [length_comp, length_id, length_gf_loopPow, length_fg_loopPow, length_f, length_g]
      omega) hcell).trans (plusOrdinal_map_counit_whiskered a b)
  have hrhs := (wideSubcategoryInclusion preservesTop ⋙ inclusion).map_heq
    (by rw [topOrdinal_obj_eq]; congr 1
        simp only [length_comp, length_gf_loopPow, length_f, length_g]; omega)
    (by rw [topOrdinal_obj_eq]; congr 1
        simp only [length_comp, length_gf_loopPow, length_g, length_id]; omega)
    (topOrdinal_map_counit_whiskered a b)
  have hσ : inclusion.map (_root_.SimplexCategory.σ (n := a + b) ⟨b, by omega⟩) ≍
      (wideSubcategoryInclusion preservesTop ⋙ inclusion).map
        (TopPreserving.σ (n := a + b) ⟨b, by omega⟩) := by
    simp only [Functor.comp_map, wideSubcategoryInclusion.map, TopPreserving.σ_hom]
    rfl
  exact hlhs.trans (hσ.trans hrhs.symm)

/-- Prepending `f` to a mixed cell from `minus` to `plus` forgets preservation
of the greatest vertex. -/
theorem precomp_f_comp_plusOrdinal :
    precomp plus f ⋙ plusOrdinal =
      topOrdinal ⋙ wideSubcategoryInclusion preservesTop ⋙ inclusion := by
  refine CategoryTheory.Functor.ext plusOrdinal_obj_f_comp ?_
  let W : MorphismProperty (minus ⟶ plus) := fun _ _ α ↦
    plusOrdinal.map (f ◁ α) ≍ inclusion.map (topOrdinal.map α).hom
  have hmult : W.IsMultiplicative := {
    id_mem p := by
      dsimp only [W]
      rw [Bicategory.whiskerLeft_id, plusOrdinal.map_id, topOrdinal.map_id, WideSubcategory.id_def,
        inclusion.map_id]
      congr 1
      exact plusOrdinal_obj_f_comp p
    comp_mem α β hα hβ := by
      dsimp only [W] at hα hβ ⊢
      rw [Bicategory.whiskerLeft_comp, plusOrdinal.map_comp, topOrdinal.map_comp,
        WideSubcategory.comp_def, inclusion.map_comp]
      exact heq_comp (plusOrdinal_obj_f_comp _) (plusOrdinal_obj_f_comp _)
        (plusOrdinal_obj_f_comp _) hα hβ }
  have htop : W = ⊤ :=
    MorphismProperty.eq_top_of_walkingAdjunction_generators W precomp_f_unit_mem
      precomp_f_counit_mem
  intro p q α
  have hα : W α := W.of_eq_top htop α
  exact (conj_eqToHom_iff_heq _ _ (plusOrdinal_obj_f_comp p)
    (plusOrdinal_obj_f_comp q)).mpr hα

/-- Left whiskering a mixed cell from `minus` to `plus` by `f` forgets preservation
of the greatest vertex, with explicit boundary transports. -/
theorem plusOrdinal_map_whiskerLeft_f {p q : minus ⟶ plus} (α : p ⟶ q) :
    plusOrdinal.map (f ◁ α) =
      eqToHom (plusOrdinal_obj_f_comp p) ≫
        inclusion.map (topOrdinal.map α).hom ≫
          eqToHom (plusOrdinal_obj_f_comp q).symm :=
  Functor.congr_hom precomp_f_comp_plusOrdinal α

/-- Concatenating a mixed path from `minus` to `plus` with a positive endopath
gives their top-preserving ordinal sum, with the positive factor first. -/
theorem topOrdinal_obj_comp_plus (p : minus ⟶ plus) (r : plus ⟶ plus) :
    topOrdinal.obj (p ≫ r) =
      TopPreserving.ordinalSum.obj (plusOrdinal.obj r, topOrdinal.obj p) := by
  apply WideSubcategory.ext
  apply WithInitial.of.inj
  calc
    inclusion.obj (topOrdinal.obj (p ≫ r)).obj = plusOrdinal.obj (f ≫ (p ≫ r)) :=
      (plusOrdinal_obj_f_comp (p ≫ r)).symm
    _ = plusOrdinal.obj ((f ≫ p) ≫ r) := by rw [Strict.assoc]
    _ = plusOrdinal.obj r ⊗ plusOrdinal.obj (f ≫ p) := plusOrdinal_obj_comp _ _
    _ = plusOrdinal.obj r ⊗ inclusion.obj (topOrdinal.obj p).obj := by
      rw [plusOrdinal_obj_f_comp]
    _ = inclusion.obj (TopPreserving.ordinalSum.obj (plusOrdinal.obj r, topOrdinal.obj p)).obj :=
      (inclusion_obj_ordinalSumLeftObj _ _).symm

/-- Horizontal pasting of a mixed cell from `minus` to `plus` with a positive
endomorphism cell is top-preserving ordinal sum, with reversed factors. Positive
source and target paths may be empty. -/
theorem topOrdinal_map_whiskerRight_comp_whiskerLeft_plus
    {p q : minus ⟶ plus} {r s : plus ⟶ plus} (α : p ⟶ q) (β : r ⟶ s) :
    topOrdinal.map (α ▷ r ≫ q ◁ β) =
      eqToHom (topOrdinal_obj_comp_plus p r) ≫
        TopPreserving.ordinalSum.map (plusOrdinal.map β ×ₘ topOrdinal.map α) ≫
          eqToHom (topOrdinal_obj_comp_plus q s).symm := by
  let incl : TopPreserving ⥤ AugmentedSimplexCategory :=
    wideSubcategoryInclusion preservesTop ⋙ inclusion
  have : incl.Faithful := inferInstanceAs (wideSubcategoryInclusion _ ⋙ inclusion).Faithful
  apply incl.map_injective
  conv_rhs => simp only [Functor.map_comp, eqToHom_map]
  simp only [incl, Functor.comp_map, wideSubcategoryInclusion.map,
    TopPreserving.ordinalSum_map_hom]
  -- Reduce the WideSubcategory wrappers in TopPreserving.ordinalSum to
  -- inclusion_map_ordinalSumLeft.
  erw [inclusion_map_ordinalSumLeft]
  have hcell : eqToHom (Strict.assoc f p r).symm ≫ ((f ◁ α) ▷ r ≫ (f ≫ q) ◁ β) ≫
      eqToHom (Strict.assoc f q s) = f ◁ (α ▷ r ≫ q ◁ β) := by
    rw [Bicategory.whiskerLeft_comp, Bicategory.whisker_assoc, Bicategory.comp_whiskerLeft]
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hf := congrArg plusOrdinal.map hcell.symm
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at hf
  rw [plusOrdinal_map_whiskerLeft_f, plusOrdinal_map_whiskerRight_comp_whiskerLeft,
    plusOrdinal_map_whiskerLeft_f] at hf
  apply eq_of_heq
  -- Reassociate and strip eqToHom transports across the WideSubcategory wrapper.
  repeat erw [Category.assoc]
  repeat (first | erw [eqToHom_trans] | erw [heq_eqToHom_comp_iff] | erw [heq_comp_eqToHom_iff])
  have hh := heq_of_eq hf
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff,
    heq_comp_eqToHom_iff] at hh
  refine hh.trans ?_
  have hten : ∀ {A₁ A₂ B C : AugmentedSimplexCategory} {g : B ⟶ C}
      (hA : A₁ = B) (hB : A₂ = C),
      (plusOrdinal.map β ⊗ₘ (eqToHom hA ≫ g ≫ eqToHom hB.symm)) ≍ (plusOrdinal.map β ⊗ₘ g) := by
    rintro A₁ A₂ B C g rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  exact hten (plusOrdinal_obj_f_comp p) (plusOrdinal_obj_f_comp q)

/-- Right whiskering a mixed cell from `minus` to `plus` by a positive endopath
prepends the positive ordinal block to the top-preserving ordinal map. -/
theorem topOrdinal_map_whiskerRight_plus {p q : minus ⟶ plus}
    (α : p ⟶ q) (r : plus ⟶ plus) :
    topOrdinal.map (α ▷ r) =
      eqToHom (topOrdinal_obj_comp_plus p r) ≫
        TopPreserving.ordinalSum.map (𝟙 (plusOrdinal.obj r) ×ₘ topOrdinal.map α) ≫
          eqToHom (topOrdinal_obj_comp_plus q r).symm := by
  have h := topOrdinal_map_whiskerRight_comp_whiskerLeft_plus α (𝟙 r)
  simpa only [Bicategory.whiskerLeft_id, Category.comp_id, plusOrdinal.map_id] using h

/-- Left whiskering a positive cell by a mixed path from `minus` to `plus`
applies the positive ordinal map on the first block and fixes the second block. -/
theorem topOrdinal_map_whiskerLeft_plus (r : minus ⟶ plus)
    {p q : plus ⟶ plus} (α : p ⟶ q) :
    topOrdinal.map (r ◁ α) =
      eqToHom (topOrdinal_obj_comp_plus r p) ≫
        TopPreserving.ordinalSum.map (plusOrdinal.map α ×ₘ 𝟙 (topOrdinal.obj r)) ≫
          eqToHom (topOrdinal_obj_comp_plus r q).symm := by
  have h := topOrdinal_map_whiskerRight_comp_whiskerLeft_plus (𝟙 r) α
  simpa only [Bicategory.id_whiskerRight, Category.id_comp, topOrdinal.map_id] using h

/-- The two-variable horizontal composition functor `hom(-,+) × hom(+,+) → hom(-,+)`
is intertwined with top-preserving ordinal sum, with reversed factors. -/
theorem uncurry_precomposing_comp_topOrdinal_plus :
    Functor.uncurry.obj (precomposing minus plus plus) ⋙ topOrdinal =
      (topOrdinal.prod plusOrdinal) ⋙
        CategoryTheory.Prod.swap _ _ ⋙ TopPreserving.ordinalSum := by
  refine CategoryTheory.Functor.ext (fun X ↦ topOrdinal_obj_comp_plus X.1 X.2) ?_
  intro X Y α
  exact topOrdinal_map_whiskerRight_comp_whiskerLeft_plus α.1 α.2

/-- Postcomposition by a positive endopath is intertwined with top-preserving
ordinal sum by its positive ordinal on the left. -/
theorem postcomp_comp_topOrdinal_plus (r : plus ⟶ plus) :
    postcomp minus r ⋙ topOrdinal =
      ((Functor.const (minus ⟶ plus)).obj (plusOrdinal.obj r)).prod' topOrdinal ⋙
        TopPreserving.ordinalSum := by
  refine CategoryTheory.Functor.ext (fun p ↦ topOrdinal_obj_comp_plus p r) ?_
  intro p q α
  exact topOrdinal_map_whiskerRight_plus α r

/-- Precomposition by a mixed path from `minus` to `plus` is intertwined with
top-preserving ordinal sum by its top-preserving ordinal on the right. -/
theorem precomp_comp_topOrdinal_plus (r : minus ⟶ plus) :
    precomp plus r ⋙ topOrdinal =
      plusOrdinal.prod' ((Functor.const (plus ⟶ plus)).obj (topOrdinal.obj r)) ⋙
        TopPreserving.ordinalSum := by
  refine CategoryTheory.Functor.ext (fun p ↦ topOrdinal_obj_comp_plus r p) ?_
  intro p q α
  exact topOrdinal_map_whiskerLeft_plus r α

end TauCeti.WalkingAdjunction
