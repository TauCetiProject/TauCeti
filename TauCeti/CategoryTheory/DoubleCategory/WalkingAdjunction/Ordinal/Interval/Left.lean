/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.BotLeft
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Interval.Action
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Negative
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing
public import TauCeti.AlgebraicTopology.SimplexCategory.CutDuality
import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.BotAction
import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Generation
import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing.OrdinalSum
import TauCeti.CategoryTheory.Bicategory.Strict.Basic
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

private lemma hobj_f (p : minus ⟶ minus) :
    (botOrdinal.obj (f ≫ p)).obj = (cut.obj (minusOrdinal.obj p)).obj := by
  have h := congrArg WideSubcategory.obj (botOrdinal_obj_comp_negative f p)
  simpa [botOrdinal_obj_f] using h

private lemma whiskerLeft_f_unit_LHS_heq (l : minus ⟶ plus) (r : plus ⟶ minus) :
    HEq (forgetBot.map (botOrdinal.map (f ◁ ((l ◁ unit) ▷ r))))
      (inclusion.map (SimplexCategory.δ (n := r.length / 2 + l.length / 2 + 1)
        ⟨r.length / 2 + 1, by omega⟩)) := by
  have hl_mod : l.length % 2 = 1 := l.walkingAdjunction_length_mod_two
  have hr_mod : r.length % 2 = 1 := r.walkingAdjunction_length_mod_two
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
  exact h1.symm.trans (h2.trans (plusOrdinal_map_unit_whiskered
    (n := l.length / 2 + 1) (m := r.length / 2 + 1)
    (k := r.length / 2 + l.length / 2 + 1) (by omega)))

private lemma whiskerLeft_f_unit_dual_heq (l : minus ⟶ plus) (r : plus ⟶ minus) :
    HEq (plusOrdinal.map (dualCell ((l ◁ unit) ▷ r)))
      (inclusion.map (SimplexCategory.σ (n := r.length / 2 + l.length / 2)
        ⟨r.length / 2, by omega⟩)) := by
  have hl_mod : l.length % 2 = 1 := l.walkingAdjunction_length_mod_two
  have hr_mod : r.length % 2 = 1 := r.walkingAdjunction_length_mod_two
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
      ((((f ≫ g).loopPow (l.length / 2) ≫ f) ◁ counit) ▷
        (g ≫ (f ≫ g).loopPow (r.length / 2))) := by
    rw [hswl, hswr]
    rfl
  have hs : swapPath ((l ≫ (f ≫ g)) ≫ r) =
      (((f ≫ g).loopPow (l.length / 2) ≫ f) ≫ (g ≫ f)) ≫
        (g ≫ (f ≫ g).loopPow (r.length / 2)) := by
    simp only [← hswl, ← hswr, swapPath_comp, swapPath_f, swapPath_g]
    -- The swapped endpoints reduce to the named walking-adjunction endpoints.
    rfl
  have ht : swapPath ((l ≫ 𝟙 plus) ≫ r) =
      (((f ≫ g).loopPow (l.length / 2) ≫ f) ≫ 𝟙 minus) ≫
        (g ≫ (f ≫ g).loopPow (r.length / 2)) := by
    simp only [← hswl, ← hswr, swapPath_comp, swapPath_id]
    -- The swapped endpoints reduce to the named walking-adjunction endpoints.
    rfl
  have hd := plusOrdinal.map_heq hs ht
    ((dualCell_whiskerLeft_whiskerRight_heq l unit r).trans
      (by rw [dualCell_unit]; exact hreassoc))
  refine hd.trans ((plusOrdinal_map_counit_whiskered (l.length / 2) (r.length / 2)).trans ?_)
  exact inclusion.map_heq (by ext; dsimp; omega) (by ext; dsimp; omega)
    (σ_heq_of_eq (by omega) rfl)

private lemma whiskerLeft_f_unit_RHS_heq (l : minus ⟶ plus) (r : plus ⟶ minus) :
    HEq (cut.map (minusOrdinal.map ((l ◁ unit) ▷ r))).hom
      (SimplexCategory.δ (n := r.length / 2 + l.length / 2 + 1)
        ⟨r.length / 2 + 1, by omega⟩) := by
  have hl_mod : l.length % 2 = 1 := l.walkingAdjunction_length_mod_two
  have hr_mod : r.length % 2 = 1 := r.walkingAdjunction_length_mod_two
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
  have hl_mod : l.length % 2 = 1 := l.walkingAdjunction_length_mod_two
  have hr_mod : r.length % 2 = 1 := r.walkingAdjunction_length_mod_two
  apply inclusion.map_injective
  apply eq_of_heq
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  refine (whiskerLeft_f_unit_LHS_heq l r).trans ?_
  refine (inclusion.map_heq ?_ ?_ (whiskerLeft_f_unit_RHS_heq l r)).symm <;>
    · ext; simp [length_comp, length_f, length_g]; omega

private lemma whiskerLeft_f_counit_reassoc_heq (l r : minus ⟶ minus) :
    HEq ((f ◁ ((l ◁ counit) ▷ r)) ▷ g)
      ((((f ≫ g).loopPow (l.length / 2) ≫ f) ◁ counit) ▷
        (g ≫ (f ≫ g).loopPow (r.length / 2))) := by
  have hl_mod : l.length % 2 = 0 := l.walkingAdjunction_length_mod_two
  have hr_mod : r.length % 2 = 0 := r.walkingAdjunction_length_mod_two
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
  refine (whisker_assoc_heq f (l ◁ counit) (r ≫ g)).symm.trans ?_
  refine ((Bicategory.postcomp _ (r ≫ g)).map_heq
    (Strict.assoc _ _ _).symm (Strict.assoc _ _ _).symm
    (comp_whiskerLeft_heq f l counit)).trans ?_
  rw [hfl, hrg]
  rfl

private lemma whiskerLeft_f_counit_LHS_heq (l r : minus ⟶ minus) :
    HEq (forgetBot.map (botOrdinal.map (f ◁ ((l ◁ counit) ▷ r))))
      (inclusion.map (SimplexCategory.σ (n := r.length / 2 + l.length / 2)
        ⟨r.length / 2, by omega⟩)) := by
  have h1 := heq_of_eq (plusOrdinal_map_whiskerRight_g (f ◁ ((l ◁ counit) ▷ r)))
  rw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at h1
  have hl_mod : l.length % 2 = 0 := l.walkingAdjunction_length_mod_two
  have hr_mod : r.length % 2 = 0 := r.walkingAdjunction_length_mod_two
  have hs : (f ≫ (l ≫ (g ≫ f)) ≫ r) ≫ g =
      (((f ≫ g).loopPow (l.length / 2) ≫ f) ≫ (g ≫ f)) ≫
        (g ≫ (f ≫ g).loopPow (r.length / 2)) :=
    WalkingAdjunctionQuiver.length_injective _ _ (by
      dsimp only [CategoryStruct.comp]
      simp [Quiver.Path.length_comp]
      omega)
  have ht : (f ≫ (l ≫ 𝟙 minus) ≫ r) ≫ g =
      (((f ≫ g).loopPow (l.length / 2) ≫ f) ≫ 𝟙 minus) ≫
        (g ≫ (f ≫ g).loopPow (r.length / 2)) :=
    WalkingAdjunctionQuiver.length_injective _ _ (by
      dsimp only [CategoryStruct.comp, CategoryStruct.id]
      simp [Quiver.Path.length_comp]
      omega)
  have h2 := plusOrdinal.map_heq hs ht (whiskerLeft_f_counit_reassoc_heq l r)
  refine h1.symm.trans (h2.trans
    ((plusOrdinal_map_counit_whiskered (l.length / 2) (r.length / 2)).trans ?_))
  exact inclusion.map_heq (by ext; dsimp; omega) (by ext; dsimp; omega)
    (σ_heq_of_eq (by omega) rfl)

private lemma whiskerLeft_f_counit_dual_heq (l r : minus ⟶ minus)
    (hpos : 0 < l.length / 2 + r.length / 2) :
    HEq (plusOrdinal.map (dualCell ((l ◁ counit) ▷ r)))
      (inclusion.map (SimplexCategory.δ (n := r.length / 2 + l.length / 2 - 1)
        ⟨r.length / 2, by omega⟩)) := by
  have hl_mod : l.length % 2 = 0 := l.walkingAdjunction_length_mod_two
  have hr_mod : r.length % 2 = 0 := r.walkingAdjunction_length_mod_two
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
    ((dualCell_whiskerLeft_whiskerRight_heq l counit r).trans
      (by rw [dualCell_counit, hswl, hswr]; rfl))
  exact hd.trans (plusOrdinal_map_unit_whiskered (n := l.length / 2)
    (m := r.length / 2) (k := r.length / 2 + l.length / 2 - 1) (by omega))

private lemma whiskerLeft_f_counit_RHS_heq (l r : minus ⟶ minus)
    (hpos : 0 < l.length / 2 + r.length / 2) :
    HEq (cut.map (minusOrdinal.map ((l ◁ counit) ▷ r))).hom
      (SimplexCategory.σ (n := r.length / 2 + l.length / 2) ⟨r.length / 2, by omega⟩) := by
  have hl_mod : l.length % 2 = 0 := l.walkingAdjunction_length_mod_two
  have hr_mod : r.length % 2 = 0 := r.walkingAdjunction_length_mod_two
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
  have hl_mod : l.length % 2 = 0 := l.walkingAdjunction_length_mod_two
  have hr_mod : r.length % 2 = 0 := r.walkingAdjunction_length_mod_two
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
    (fun p ↦ (botOrdinal_obj_comp_negative f p).trans (by rw [botOrdinal_obj_f]; rfl))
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
      eqToHom (botOrdinal_obj_comp_negative r p) ≫
        EndpointGluing.intervalBot.map (cut.map (minusOrdinal.map α), 𝟙 (botOrdinal.obj r)) ≫
          eqToHom (botOrdinal_obj_comp_negative r q).symm :=
  Functor.congr_hom (precomp_comp_botOrdinal_minus r) α

end TauCeti.WalkingAdjunction
