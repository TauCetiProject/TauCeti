/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.TopOrdinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Horizontal composition of mixed and positive walking-adjunction cells

Horizontal composition of a mixed cell from `minus` to `plus` with a positive
endomorphism cell is top-preserving ordinal sum in reversed factor order: the
positive ordinal comes first, and the top-preserving ordinal comes second. The
proof reduces to positive horizontal composition by prepending `f`, using the
greatest-vertex-forgetting comparison from `TopOrdinal`.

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

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Simplicial
open TauCeti.AugmentedSimplexCategory TauCeti.SimplexCategory
open _root_.AugmentedSimplexCategory _root_.SimplexCategory
open scoped CategoryTheory.Prod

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
  apply (wideSubcategoryInclusion preservesTop ⋙ inclusion).map_injective
  apply eq_of_heq
  conv_rhs => simp only [Functor.map_comp, eqToHom_map]
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine HEq.trans ?_ (TopPreserving.inclusion_map_ordinalSum_heq _ _).symm
  have hcell : eqToHom (Strict.assoc f p r).symm ≫ ((f ◁ α) ▷ r ≫ (f ≫ q) ◁ β) ≫
      eqToHom (Strict.assoc f q s) = f ◁ (α ▷ r ≫ q ◁ β) := by
    rw [Bicategory.whiskerLeft_comp, Bicategory.whisker_assoc, Bicategory.comp_whiskerLeft]
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hf := congrArg plusOrdinal.map hcell.symm
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    plusOrdinal_map_whiskerLeft_f, plusOrdinal_map_whiskerRight_comp_whiskerLeft,
    plusOrdinal_map_whiskerLeft_f] at hf
  have hh := heq_of_eq hf
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at hh
  refine hh.trans ?_
  have hten : ∀ {A₁ A₂ B C : AugmentedSimplexCategory} {g : B ⟶ C}
      (hA : A₁ = B) (hB : A₂ = C),
      (plusOrdinal.map β ⊗ₘ (eqToHom hA ≫ g ≫ eqToHom hB.symm)) ≍ (plusOrdinal.map β ⊗ₘ g) := by
    rintro A₁ A₂ B C g rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, heq_eq_eq]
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
