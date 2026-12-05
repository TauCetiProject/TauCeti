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
bottom preservation. The last vertex of the fixed ordinal is shared with the
bottom vertex of the variable ordinal. The comparison is an equality of
functors and includes the empty fixed block.

This describes the action of a negative-to-positive path on mixed cells in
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
  rw [forgetBot_obj, ← inclusion_obj, ← inclusion_obj_ordinalSumLeftObj X.obj A]
  apply congrArg inclusion.obj
  ext
  simp only [len_ordinalSumLeftObj, EndpointGluing.functor_obj, TopPreserving.mk, len_mk]

private theorem inr_comp_eqToHom_tensor_gluing_obj (A : AugmentedSimplexCategory)
    (X : BotPreserving) :
    inr A (forgetBot.obj X) ≫ eqToHom (tensor_gluing_obj A X) =
      inclusion.map (gluingInr (TopPreserving.mk A.card).obj X.obj) := by
  apply _root_.AugmentedSimplexCategory.hom_ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  have hr :
      (toOrderHom (inclusion.map (gluingInr (TopPreserving.mk A.card).obj X.obj)) i).val =
        A.card + i.val := by
    have h1 := congrArg (fun f ↦ (f i).val)
      (toOrderHom_inclusion_map (gluingInr (TopPreserving.mk A.card).obj X.obj))
    have h2 := congrArg Fin.val (gluingInr_apply (TopPreserving.mk A.card).obj X.obj i)
    simp only [TopPreserving.mk, len_mk] at h2
    exact h1.trans h2
  simp only [toOrderHom_comp, OrderHom.comp_coe, Function.comp_apply,
    toOrderHom_eqToHom, Fin.val_cast, toOrderHom_inr_val]
  exact hr.symm

private theorem inl_comp_eqToHom_tensor_gluing_obj (A : SimplexCategory)
    (X : BotPreserving) :
    inl (.of A) (forgetBot.obj X) ≫ eqToHom (tensor_gluing_obj (.of A) X) =
      inclusion.map
        (gluingInl A ⦋1⦌ ≫ gluingInl (TopPreserving.mk (A.len + 1)).obj X.obj) := by
  apply _root_.AugmentedSimplexCategory.hom_ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  have hl : (toOrderHom (inl (.of A) (forgetBot.obj X)) i).val = i.val := by
    rw [forgetBot_obj]
    have h1 := congrArg (fun f ↦ (f i).val) (toOrderHom_of (inl (.of A) (.of X.obj)))
    have h2 := congrArg Fin.val (inl'_eval A X.obj i)
    simp only [Fin.val_cast] at h2
    exact h1.trans h2
  have hr : (toOrderHom (inclusion.map (gluingInl A ⦋1⦌ ≫
      gluingInl (TopPreserving.mk (A.len + 1)).obj X.obj)) i).val = i.val := by
    have h1 := congrArg (fun f ↦ (f i).val)
      (toOrderHom_inclusion_map (gluingInl A ⦋1⦌ ≫
        gluingInl (TopPreserving.mk (A.len + 1)).obj X.obj))
    rw [comp_toOrderHom] at h1
    have h2 := congrArg Fin.val (gluingInl_apply
      (TopPreserving.mk (A.len + 1)).obj X.obj ((gluingInl A ⦋1⦌).toOrderHom i))
    have h3 := congrArg Fin.val (gluingInl_apply A ⦋1⦌ i)
    exact h1.trans (h2.trans h3)
  simp only [toOrderHom_comp, OrderHom.comp_coe, Function.comp_apply,
    toOrderHom_eqToHom, Fin.val_cast, hl]
  exact hr.symm

/-- Left ordinal sum after forgetting bottom preservation is endpoint gluing
with the fixed ordinal of cuts. The fixed augmented ordinal may be empty. -/
theorem forgetBot_comp_tensorLeft_eq_gluing (A : AugmentedSimplexCategory) :
    forgetBot ⋙ tensorLeft A =
      ((Functor.const BotPreserving).obj (TopPreserving.mk A.card)).prod' (𝟭 _) ⋙
        EndpointGluing.functor ⋙ inclusion := by
  refine CategoryTheory.Functor.ext (tensor_gluing_obj A) ?_
  intro X Y f
  rw [← Category.assoc, eq_comm, comp_eqToHom_iff, eq_comm]
  simp only [Functor.comp_map, Functor.prod'_map, Functor.const_obj_map, Functor.id_map]
  apply tensorObj_hom_ext
  · rw [← Category.assoc, MonoidalCategory.curriedTensor_obj_map,
      ← MonoidalCategory.id_tensorHom, inl_comp_tensorHom, Category.id_comp]
    cases A with
    | star => exact WithInitial.starInitial.hom_ext _ _
    | of A =>
      rw [inl_comp_eqToHom_tensor_gluing_obj, ← Category.assoc,
        inl_comp_eqToHom_tensor_gluing_obj]
      have h := congrArg (gluingInl A ⦋1⦌ ≫ ·)
        (EndpointGluing.gluingInl_map (𝟙 (TopPreserving.mk (A.len + 1))) f)
      rw [← Category.assoc, WideSubcategory.id_def, Category.id_comp] at h
      exact (congrArg inclusion.map h).symm.trans (Functor.map_comp inclusion _ _)
  · rw [← Category.assoc, MonoidalCategory.curriedTensor_obj_map,
      ← MonoidalCategory.id_tensorHom, inr_comp_tensorHom, Category.assoc,
      inr_comp_eqToHom_tensor_gluing_obj, ← Category.assoc,
      inr_comp_eqToHom_tensor_gluing_obj]
    -- forgetBot is exposed and reduces to inclusion.map f.hom, and EndpointGluing.functor
    -- reduces to EndpointGluing.map at the glued simplex objects.
    change inclusion.map f.hom ≫ inclusion.map (gluingInr (TopPreserving.mk A.card).obj Y.obj) =
      inclusion.map (gluingInr (TopPreserving.mk A.card).obj X.obj) ≫
        inclusion.map (EndpointGluing.map (𝟙 (TopPreserving.mk A.card)) f)
    rw [← Functor.map_comp, ← Functor.map_comp, EndpointGluing.gluingInr_map]

end AugmentedSimplexCategory
