/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction
public import TauCeti.AlgebraicTopology.SimplexCategory.OrdinalSum

/-!
# Endpoint gluing as left and right ordinal-sum actions

Gluing a fixed top-preserving ordinal of dimension `n` to a bottom-preserving
ordinal is ordinal sum with a fixed block of `n` vertices, after forgetting
bottom preservation. Dually, gluing a top-preserving ordinal to a fixed
bottom-preserving ordinal with `n + 1` vertices is right ordinal sum with the
corresponding `n`-vertex augmented ordinal after forgetting top preservation.
The last vertex of the first factor is shared with the bottom vertex of the
second factor. Both comparisons are equalities of functors and include the
empty fixed block.

These describe the left and right actions of the mixed hom-categories in
the finite-ordinal model of the walking adjunction.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal sum in Mathlib and the two restrictions that
characterize endpoint gluing.
-/

public section

open CategoryTheory MonoidalCategory Simplicial
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory

namespace AugmentedSimplexCategory

open _root_.SimplexCategory

private theorem tensor_gluing_obj (A : AugmentedSimplexCategory) (X : BotPreserving) :
    A ⊗ forgetBot.obj X =
      inclusion.obj (EndpointGluing.functor.obj (TopPreserving.mk A.card, X)) := by
  cases A with
  | star =>
    simp only [forgetBot_obj, EndpointGluing.functor_obj, card_star,
      TopPreserving.mk, Nat.zero_add]
    -- tensorObj with star is the identity; inclusion.obj and SimplexCategory.mk recover X.obj.
    rfl
  | of A =>
    rw [forgetBot_obj]
    -- Normalize the object wrappers to compare ordinal dimensions.
    change WithInitial.of ⦋A.len + X.obj.len + 1⦌ =
      WithInitial.of ⦋(A.len + 1) + X.obj.len⦌
    congr 2
    omega

private theorem tensor_gluing_map_of (A : SimplexCategory)
    {X Y : BotPreserving} (f : X ⟶ Y) :
    (forgetBot ⋙ tensorLeft (WithInitial.of A)).map f =
      eqToHom (tensor_gluing_obj _ X) ≫
        inclusion.map (EndpointGluing.map (𝟙 (TopPreserving.mk (A.len + 1))) f) ≫
          eqToHom (tensor_gluing_obj _ Y).symm := by
  apply _root_.AugmentedSimplexCategory.hom_ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  simp only [toOrderHom_comp, OrderHom.comp_coe, Function.comp_apply]
  -- Extended rewriting identifies the nonempty endpoint wrappers of the transports.
  erw [toOrderHom_eqToHom, toOrderHom_eqToHom, toOrderHom_inclusion_map,
    toOrderHom_of]
  simp only [Fin.val_cast]
  -- The tensor functor and the wide-subcategory inclusion hide their nonempty endpoints.
  change ((tensorHomOf (𝟙 A) f.hom).toOrderHom i).val = _
  by_cases hi : i.val < A.len + 1
  · let j : Fin (A.len + 1) := ⟨i.val, hi⟩
    have he : i = (j.castAdd (X.obj.len + 1)).cast (Nat.succ_add A.len _) :=
      Fin.ext rfl
    rw [he, tensorHomOf_apply_castAdd]
    have h := congrArg (fun k ↦ (k.toOrderHom (j.castSucc)).val)
      (EndpointGluing.gluingInl_map (𝟙 (TopPreserving.mk (A.len + 1))) f)
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      gluingInl_apply, Fin.val_mk] at h
    exact h.symm
  · let j : Fin (X.obj.len + 1) := ⟨i.val - (A.len + 1), by
      have hi' : i.val < A.len + X.obj.len + 1 + 1 := i.isLt
      omega⟩
    have he : i = (j.natAdd (A.len + 1)).cast (Nat.succ_add A.len _) := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [he, tensorHomOf_apply_natAdd]
    have h := congrArg (fun k ↦ (k.toOrderHom j).val)
      (EndpointGluing.gluingInr_map (𝟙 (TopPreserving.mk (A.len + 1))) f)
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      gluingInr_apply, Fin.val_mk] at h
    exact h.symm

-- Mathlib's `AugmentedSimplexCategory.tensorHom` computes directly on `.star` and
-- `WithInitial.of` constructors, so whiskering reduces to `inclusion.map` or `tensorHomOf`.
private theorem inclusion_map_tensorLeft_star {X Y : SimplexCategory} (f : X ⟶ Y) :
    (.star : AugmentedSimplexCategory) ◁ inclusion.map f = inclusion.map f := rfl

private theorem inclusion_map_tensorRight_star {X Y : SimplexCategory} (f : X ⟶ Y) :
    inclusion.map f ▷ (.star : AugmentedSimplexCategory) = inclusion.map f := rfl

private theorem inclusion_map_tensorRight_of (A : SimplexCategory) {X Y : SimplexCategory}
    (f : X ⟶ Y) :
    inclusion.map f ▷ WithInitial.of A = inclusion.map (tensorHomOf f (𝟙 A)) := rfl

private theorem inclusion_map_eq_of_eqToHom_comp {X Y U V : SimplexCategory}
    {A B : AugmentedSimplexCategory}
    {k : A ⟶ B} {f : X ⟶ Y} {g : U ⟶ V}
    (hX : X = U) (hY : Y = V) (hA : A = inclusion.obj U) (hB : B = inclusion.obj V)
    (hk : k ≍ inclusion.map f)
    (hg : eqToHom hX ≫ g = f ≫ eqToHom hY) :
    k = eqToHom hA ≫ inclusion.map g ≫ eqToHom hB.symm := by
  subst hX hY hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg ⊢
  rw [hg]
  exact eq_of_heq hk

/-- Left ordinal sum after forgetting bottom preservation is endpoint gluing
with the fixed ordinal of cuts. The fixed augmented ordinal may be empty. -/
theorem forgetBot_comp_tensorLeft_eq_gluing (A : AugmentedSimplexCategory) :
    forgetBot ⋙ tensorLeft A =
      ((Functor.const BotPreserving).obj (TopPreserving.mk A.card)).prod' (𝟭 _) ⋙
        EndpointGluing.functor ⋙ inclusion := by
  refine CategoryTheory.Functor.ext (tensor_gluing_obj A) ?_
  intro X Y f
  cases A with
  | star =>
    have hg := EndpointGluing.gluingInr_map (𝟙 (TopPreserving.mk 0)) f
    simp only [gluingInr_mk_zero_left] at hg
    have hk' : (tensorLeft .star).map (forgetBot.map f) ≍ inclusion.map f.hom :=
      heq_of_eq (inclusion_map_tensorLeft_star f.hom)
    simp only [Functor.comp_map, Functor.prod'_map, Functor.const_obj_map, Functor.id_map,
      EndpointGluing.functor_map, card_star]
    exact inclusion_map_eq_of_eqToHom_comp (by simp) (by simp) (tensor_gluing_obj .star X)
      (tensor_gluing_obj .star Y) hk' hg
  | of A => exact tensor_gluing_map_of A f

private theorem ordinalSumRightObj_eq_gluing (A : AugmentedSimplexCategory) (X : TopPreserving) :
    ordinalSumRightObj X.obj A = EndpointGluing.functor.obj (X, adjoinBot.obj A) := by
  ext
  simp [EndpointGluing.functor_obj, adjoinBot_obj]

private theorem tensorRight_gluing_obj (A : AugmentedSimplexCategory) (X : TopPreserving) :
    inclusion.obj X.obj ⊗ A =
      inclusion.obj (EndpointGluing.functor.obj (X, adjoinBot.obj A)) :=
  (inclusion_obj_ordinalSumRightObj X.obj A).symm.trans
    (congrArg inclusion.obj (ordinalSumRightObj_eq_gluing A X))

private theorem ordinalSumRightObj_eq_gluing_of (A : SimplexCategory) (X : TopPreserving) :
    tensorObjOf X.obj A = ⦋X.obj.len + (A.len + 1)⦌ := by
  ext
  simp [Nat.add_assoc]

private theorem eqToHom_comp_gluing_map_of (A : SimplexCategory)
    {X Y : TopPreserving} (f : X ⟶ Y) :
    eqToHom (ordinalSumRightObj_eq_gluing_of A X) ≫
        EndpointGluing.map f (𝟙 (BotPreserving.mk (A.len + 1))) =
      tensorHomOf f.hom (𝟙 A) ≫ eqToHom (ordinalSumRightObj_eq_gluing_of A Y) := by
  apply Hom.ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  obtain ⟨i, rfl⟩ := (Fin.rightInverse_cast (Nat.succ_add X.obj.len (A.len + 1))).surjective i
  induction i using Fin.addCases with
  | left j =>
    have h := congrArg (fun k ↦ (k.toOrderHom j).val)
      (EndpointGluing.gluingInl_map f (𝟙 (BotPreserving.mk (A.len + 1))))
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      gluingInl_apply] at h
    have hi : (Fin.castOrderIso (congrArg (fun t : SimplexCategory ↦ t.len + 1)
        (ordinalSumRightObj_eq_gluing_of A X))).toOrderEmbedding.toOrderHom
          ((j.castAdd (A.len + 1)).cast (Nat.succ_add X.obj.len (A.len + 1))) =
        (⟨j.val, by omega⟩ : Fin (X.obj.len + (A.len + 1) + 1)) := by
      apply Fin.ext
      simp [Fin.castOrderIso]
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      _root_.SimplexCategory.eqToHom_toOrderHom, tensorHomOf_apply_castAdd]
    rw [hi]
    simp only [OrderEmbedding.toOrderHom_coe, OrderIso.coe_toOrderEmbedding,
      Fin.castOrderIso_apply, Fin.val_cast, Fin.val_castAdd]
    exact h
  | right j =>
    have h := congrArg (fun k ↦ (k.toOrderHom j.succ).val)
      (EndpointGluing.gluingInr_map f (𝟙 (BotPreserving.mk (A.len + 1))))
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      gluingInr_apply, Fin.val_mk, WideSubcategory.id_def, id_toOrderHom,
      OrderHom.id_coe, id_eq, Fin.val_succ] at h
    have hi : (Fin.castOrderIso (congrArg (fun t : SimplexCategory ↦ t.len + 1)
        (ordinalSumRightObj_eq_gluing_of A X))).toOrderEmbedding.toOrderHom
          ((j.natAdd (X.obj.len + 1)).cast (Nat.succ_add X.obj.len (A.len + 1))) =
        (⟨X.obj.len + (j.val + 1), by omega⟩ : Fin (X.obj.len + (A.len + 1) + 1)) := by
      apply Fin.ext
      simp [Fin.castOrderIso]
      omega
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      _root_.SimplexCategory.eqToHom_toOrderHom, tensorHomOf_apply_natAdd, id_toOrderHom,
      OrderHom.id_coe, id_eq]
    rw [hi, h]
    simp only [OrderEmbedding.toOrderHom_coe, OrderIso.coe_toOrderEmbedding,
      Fin.castOrderIso_apply, Fin.val_cast, Fin.val_natAdd]
    omega

private theorem tensorRight_gluing_map_of (A : SimplexCategory)
    {X Y : TopPreserving} (f : X ⟶ Y) :
    ((wideSubcategoryInclusion preservesTop ⋙ inclusion) ⋙
        tensorRight (WithInitial.of A)).map f =
      eqToHom (tensorRight_gluing_obj (WithInitial.of A) X) ≫
        inclusion.map (EndpointGluing.map f (𝟙 (BotPreserving.mk (A.len + 1)))) ≫
          eqToHom (tensorRight_gluing_obj (WithInitial.of A) Y).symm := by
  have hk' : ((wideSubcategoryInclusion preservesTop ⋙ inclusion) ⋙
      tensorRight (WithInitial.of A)).map f ≍ inclusion.map (tensorHomOf f.hom (𝟙 A)) :=
    heq_of_eq (inclusion_map_tensorRight_of A f.hom)
  exact inclusion_map_eq_of_eqToHom_comp
    (ordinalSumRightObj_eq_gluing_of A X) (ordinalSumRightObj_eq_gluing_of A Y)
    (tensorRight_gluing_obj (WithInitial.of A) X)
    (tensorRight_gluing_obj (WithInitial.of A) Y)
    hk' (eqToHom_comp_gluing_map_of A f)

/-- Right ordinal sum after forgetting top preservation is endpoint gluing
with the bottom-adjoined ordinal. The fixed augmented ordinal may be empty. -/
theorem wideSubcategoryInclusion_preservesTop_comp_tensorRight_eq_gluing
    (A : AugmentedSimplexCategory) :
    (wideSubcategoryInclusion preservesTop ⋙ inclusion) ⋙ tensorRight A =
      (𝟭 TopPreserving).prod' ((Functor.const TopPreserving).obj (adjoinBot.obj A)) ⋙
        EndpointGluing.functor ⋙ inclusion := by
  refine CategoryTheory.Functor.ext (tensorRight_gluing_obj A) ?_
  intro X Y f
  cases A with
  | star =>
    have hg := EndpointGluing.gluingInl_map f (𝟙 (BotPreserving.mk 0))
    simp only [gluingInl_mk_zero_right] at hg
    have hk' : (tensorRight .star).map
        ((wideSubcategoryInclusion preservesTop ⋙ inclusion).map f) ≍
        inclusion.map f.hom :=
      heq_of_eq (inclusion_map_tensorRight_star f.hom)
    simp only [Functor.comp_map, Functor.prod'_map, Functor.id_map, Functor.const_obj_map,
      EndpointGluing.functor_map]
    exact inclusion_map_eq_of_eqToHom_comp rfl rfl (tensorRight_gluing_obj .star X)
      (tensorRight_gluing_obj .star Y) hk' hg
  | of A =>
    simp only [Functor.comp_map, Functor.prod'_map, Functor.id_map, Functor.const_obj_map,
      EndpointGluing.functor_map]
    exact tensorRight_gluing_map_of A f

end AugmentedSimplexCategory
