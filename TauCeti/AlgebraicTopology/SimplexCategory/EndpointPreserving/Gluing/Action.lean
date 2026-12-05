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
# Endpoint gluing as an action on bottom-preserving ordinals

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
    apply _root_.AugmentedSimplexCategory.hom_ext
    apply OrderHom.ext
    funext i
    have h := congrArg (fun k ↦ k.toOrderHom i)
      (EndpointGluing.gluingInr_map (𝟙 (TopPreserving.mk 0)) f)
    simp only [gluingInr_mk_zero_left, comp_toOrderHom, OrderHom.comp_coe] at h
    have hv := congrArg Fin.val h
    simp only [_root_.SimplexCategory.eqToHom_toOrderHom,
      OrderEmbedding.toOrderHom_coe] at hv
    apply Fin.ext
    simp only [toOrderHom_comp, OrderHom.comp_coe, Function.comp_apply]
    -- The fixed block is empty; its tensor action is the identity.
    erw [toOrderHom_eqToHom, toOrderHom_eqToHom, toOrderHom_inclusion_map]
    simp only [Fin.val_cast]
    simp only [Functor.comp_map, Functor.prod'_map, Functor.const_obj_map, Functor.id_map]
    -- Unfold `toOrderHom` on `AugmentedSimplexCategory.inclusion.obj` to match `f.hom`.
    erw [toOrderHom_of]
    -- The empty tensor block acts identically on the underlying simplex map.
    change (f.hom.toOrderHom i).val = _
    exact hv.symm
  | of A => exact tensor_gluing_map_of A f

private theorem tensorRight_gluing_obj (A : AugmentedSimplexCategory) (X : TopPreserving) :
    inclusion.obj X.obj ⊗ A =
      inclusion.obj (EndpointGluing.functor.obj (X, adjoinBot.obj A)) := by
  cases A with
  | star =>
    simp only [adjoinBot_obj, card_star, EndpointGluing.functor_obj, Nat.add_zero]
    -- tensorObj with star on the right is the identity; inclusion.obj and mk recover X.obj.
    rfl
  | of A =>
    -- Normalize the object wrappers to compare ordinal dimensions.
    change WithInitial.of ⦋X.obj.len + A.len + 1⦌ =
      WithInitial.of ⦋X.obj.len + (A.len + 1)⦌
    congr 2

private theorem tensorRight_gluing_obj_of (A : SimplexCategory) (X : TopPreserving) :
    inclusion.obj X.obj ⊗ WithInitial.of A = inclusion.obj ⦋X.obj.len + (A.len + 1)⦌ :=
  tensorRight_gluing_obj (WithInitial.of A) X

private theorem tensorRight_gluing_map_of_ge (A : SimplexCategory)
    {X Y : TopPreserving} (f : X ⟶ Y)
    (i : Fin (inclusion.obj X.obj ⊗ WithInitial.of A).card)
    (hi : ¬i.val < X.obj.len + 1) :
    ((tensorHomOf f.hom (𝟙 A)).toOrderHom i).val =
      ((EndpointGluing.map f (𝟙 (BotPreserving.mk (A.len + 1)))).toOrderHom
        (Fin.cast (congrArg card (tensorRight_gluing_obj_of A X)) i)).val := by
  let j : Fin (A.len + 1) := ⟨i.val - (X.obj.len + 1), by
    have hi' : i.val < X.obj.len + A.len + 1 + 1 := i.isLt
    omega⟩
  have he : i = (j.natAdd (X.obj.len + 1)).cast (Nat.succ_add X.obj.len _) := by
    apply Fin.ext
    dsimp [j]
    omega
  conv_lhs => rw [he, tensorHomOf_apply_natAdd]
  have h := congrArg (fun k ↦ (k.toOrderHom j.succ).val)
    (EndpointGluing.gluingInr_map f (𝟙 (BotPreserving.mk (A.len + 1))))
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    gluingInr_apply, Fin.val_mk, WideSubcategory.id_def, id_toOrderHom,
    OrderHom.id_coe, id_eq, Fin.val_succ] at h
  have hc : Fin.cast (congrArg card (tensorRight_gluing_obj_of A X)) i =
      (⟨X.obj.len + (j.val + 1), by
        have hj := j.isLt
        dsimp [j] at hj
        omega⟩ : Fin (X.obj.len + (A.len + 1) + 1)) := by
    apply Fin.ext
    simp only [Fin.val_cast]
    dsimp [j]
    omega
  -- Identify the casted index across the inclusion-endpoint wrapper.
  erw [hc, h]
  simp only [Fin.val_cast, Fin.val_natAdd, id_toOrderHom, OrderHom.id_coe, id_eq]
  omega

private theorem tensorRight_gluing_map_of (A : SimplexCategory)
    {X Y : TopPreserving} (f : X ⟶ Y) :
    ((wideSubcategoryInclusion preservesTop ⋙ inclusion) ⋙
        tensorRight (WithInitial.of A)).map f =
      eqToHom (tensorRight_gluing_obj_of A X) ≫
        inclusion.map (EndpointGluing.map f (𝟙 (BotPreserving.mk (A.len + 1)))) ≫
          eqToHom (tensorRight_gluing_obj_of A Y).symm := by
  apply _root_.AugmentedSimplexCategory.hom_ext
  -- Normalize the composite functor object to match `tensorRight_gluing_obj_of`.
  change (toOrderHom (((wideSubcategoryInclusion preservesTop ⋙ inclusion) ⋙
    tensorRight (WithInitial.of A)).map f) :
      Fin (inclusion.obj X.obj ⊗ WithInitial.of A).card →o
        Fin (inclusion.obj Y.obj ⊗ WithInitial.of A).card) =
    toOrderHom (eqToHom (tensorRight_gluing_obj_of A X) ≫
      inclusion.map (EndpointGluing.map f (𝟙 (BotPreserving.mk (A.len + 1)))) ≫
        eqToHom (tensorRight_gluing_obj_of A Y).symm)
  apply OrderHom.ext
  funext i
  apply Fin.ext
  simp only [toOrderHom_comp, OrderHom.comp_coe, Function.comp_apply]
  -- Extended rewriting identifies the nonempty endpoint wrappers of the transports.
  erw [toOrderHom_eqToHom, toOrderHom_eqToHom, toOrderHom_inclusion_map,
    toOrderHom_of]
  simp only [Fin.val_cast]
  -- The tensor functor and the wide-subcategory inclusion hide their nonempty endpoints.
  change ((tensorHomOf f.hom (𝟙 A)).toOrderHom i).val = _
  by_cases hi : i.val < X.obj.len + 1
  · let j : Fin (X.obj.len + 1) := ⟨i.val, hi⟩
    have he : i = (j.castAdd (A.len + 1)).cast (Nat.succ_add X.obj.len _) :=
      Fin.ext rfl
    rw [he, tensorHomOf_apply_castAdd]
    have h := congrArg (fun k ↦ (k.toOrderHom j).val)
      (EndpointGluing.gluingInl_map f (𝟙 (BotPreserving.mk (A.len + 1))))
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      gluingInl_apply, Fin.val_mk] at h
    exact h.symm
  · -- Expose the glued map behind the inclusion wrapper to match `tensorRight_gluing_map_of_ge`.
    change ((tensorHomOf f.hom (𝟙 A)).toOrderHom i).val =
      ((EndpointGluing.map f (𝟙 (BotPreserving.mk (A.len + 1)))).toOrderHom
        (Fin.cast _ i)).val
    exact tensorRight_gluing_map_of_ge A f i hi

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
    apply _root_.AugmentedSimplexCategory.hom_ext
    apply OrderHom.ext
    funext i
    have h := congrArg (fun k ↦ k.toOrderHom i)
      (EndpointGluing.gluingInl_map f (𝟙 (BotPreserving.mk 0)))
    simp only [gluingInl_mk_zero_right, comp_toOrderHom, OrderHom.comp_coe] at h
    have hv := congrArg Fin.val h
    simp only [_root_.SimplexCategory.eqToHom_toOrderHom,
      OrderEmbedding.toOrderHom_coe] at hv
    apply Fin.ext
    simp only [toOrderHom_comp, OrderHom.comp_coe, Function.comp_apply]
    -- The fixed block is empty; its tensor action is the identity.
    erw [toOrderHom_eqToHom, toOrderHom_eqToHom, toOrderHom_inclusion_map]
    simp only [Fin.val_cast]
    simp only [Functor.comp_map, Functor.prod'_map, Functor.const_obj_map, Functor.id_map]
    -- Unfold `toOrderHom` on `AugmentedSimplexCategory.inclusion.obj` to match `f.hom`.
    erw [toOrderHom_of]
    -- The empty tensor block acts identically on the underlying simplex map.
    change (f.hom.toOrderHom i).val = _
    exact hv.symm
  | of A => exact tensorRight_gluing_map_of A f

end AugmentedSimplexCategory
