/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction.OrdinalSum
import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing.Action
import TauCeti.CategoryTheory.EqToHom

/-!
# Endpoint gluing with an adjoined bottom vertex as ordinal sum

Gluing an interval-preserving map on the left of a bottom-preserving map obtained by
freely adjoining a bottom vertex agrees with gluing the singleton bottom-preserving
interval first and then taking right ordinal sum. Because `adjoinBot` preserves
vertices above the newly adjoined bottom and endpoint-preserving maps preserve the
gluing vertex, this holds as an equality of functors for every augmented ordinal,
including the empty ordinal.

This is used to identify left whiskering of negative cells by a mixed path with endpoint gluing
(see `TauCeti.WalkingAdjunction.precomp_comp_botOrdinal_minus`).

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

The proofs build on Robin Carlier's ordinal sum in Mathlib through its bottom-preserving
restriction (`inclusion_map_ordinalSumRight`) and the right ordinal-sum action description of
endpoint gluing (`wideSubcategoryInclusion_preservesTop_comp_tensorRight_eq_gluing`).
-/

public section

open CategoryTheory Simplicial
open scoped CategoryTheory.Prod MonoidalCategory

namespace TauCeti.SimplexCategory.EndpointGluing

open _root_.SimplexCategory _root_.AugmentedSimplexCategory
open TauCeti.AugmentedSimplexCategory

/-- Gluing an interval with an adjoined bottom vertex agrees on objects with
gluing the singleton first and taking right ordinal sum. -/
theorem intervalBot_obj_adjoinBot (X : EndpointPreserving) (A : AugmentedSimplexCategory) :
    intervalBot.obj (X, adjoinBot.obj A) =
      BotPreserving.ordinalSum.obj (intervalBot.obj (X, BotPreserving.mk 0), A) := by
  apply WideSubcategory.ext
  ext
  simp

/-- Gluing an interval with the identity on the singleton bottom-preserving ordinal
is the underlying endpoint-preserving map up to boundary transports. -/
theorem intervalBot_map_mk_zero_hom {X Y : EndpointPreserving} (f : X ⟶ Y) :
    (intervalBot.map (X := (X, BotPreserving.mk 0)) (Y := (Y, BotPreserving.mk 0))
        (f, 𝟙 (BotPreserving.mk 0))).hom =
      eqToHom (by ext; simp) ≫ f.hom ≫ eqToHom (by ext; simp) := by
  have h := gluingInl_map (X := ⟨X.obj⟩) (X' := ⟨Y.obj⟩)
    ⟨f.hom, ((preservesEndpoints_iff _).1 f.property).2⟩ (𝟙 (BotPreserving.mk 0))
  simp only [gluingInl_mk_zero_right, eqToHom_comp_iff] at h
  exact (intervalBot_map_hom f (𝟙 (BotPreserving.mk 0))).trans h

/-- Gluing an interval with the identity on an adjoined-bottom ordinal equals gluing the
singleton first and taking right ordinal sum with the augmented ordinal. -/
theorem intervalBot_map_id_adjoinBot {X Y : EndpointPreserving} (f : X ⟶ Y)
    (A : AugmentedSimplexCategory) :
    intervalBot.map (X := (X, adjoinBot.obj A)) (Y := (Y, adjoinBot.obj A))
        (f, 𝟙 (adjoinBot.obj A)) =
      eqToHom (intervalBot_obj_adjoinBot X A) ≫
        BotPreserving.ordinalSum.map
          (intervalBot.map (X := (X, BotPreserving.mk 0)) (Y := (Y, BotPreserving.mk 0))
            (f, 𝟙 (BotPreserving.mk 0)) ×ₘ 𝟙 A) ≫
          eqToHom (intervalBot_obj_adjoinBot Y A).symm := by
  apply WideSubcategory.hom_ext
  apply inclusion.map_injective
  apply eq_of_heq
  have hA := Functor.congr_hom
    (AugmentedSimplexCategory.wideSubcategoryInclusion_preservesTop_comp_tensorRight_eq_gluing A)
    (⟨f.hom, ((preservesEndpoints_iff _).1 f.property).2⟩ : (⟨X.obj⟩ : TopPreserving) ⟶ ⟨Y.obj⟩)
  simp only [Functor.comp_map, Functor.prod'_map, Functor.id_map, Functor.const_obj_map,
    EndpointGluing.functor_map, wideSubcategoryInclusion.map] at hA
  rw [conj_eqToHom_iff_heq'] at hA
  have hL :
      inclusion.map (intervalBot.map (X := (X, adjoinBot.obj A)) (Y := (Y, adjoinBot.obj A))
        (f, 𝟙 (adjoinBot.obj A))).hom ≍
        (MonoidalCategory.tensorRight A).map (inclusion.map f.hom) := by
    rw [intervalBot_map_hom]
    exact hA.symm
  let g := (intervalBot.map (X := (X, BotPreserving.mk 0)) (Y := (Y, BotPreserving.mk 0))
    (f, 𝟙 (BotPreserving.mk 0))).hom
  have hm := congrArg inclusion.map (intervalBot_map_mk_zero_hom f)
  simp only [Functor.map_comp, eqToHom_map] at hm
  rw [conj_eqToHom_iff_heq'] at hm
  have hr :
      inclusion.map (eqToHom (intervalBot_obj_adjoinBot X A) ≫
        BotPreserving.ordinalSum.map
          (intervalBot.map (X := (X, BotPreserving.mk 0)) (Y := (Y, BotPreserving.mk 0))
            (f, 𝟙 (BotPreserving.mk 0)) ×ₘ 𝟙 A) ≫
          eqToHom (intervalBot_obj_adjoinBot Y A).symm).hom =
        eqToHom (congrArg inclusion.obj (congrArg WideSubcategory.obj
            (intervalBot_obj_adjoinBot X A))) ≫
          inclusion.map (ordinalSumRight.map (g ×ₘ 𝟙 A)) ≫
          eqToHom (congrArg inclusion.obj (congrArg WideSubcategory.obj
            (intervalBot_obj_adjoinBot Y A).symm)) := by
    simp only [WideSubcategory.comp_def, WideSubcategory.eqToHom_hom,
      BotPreserving.ordinalSum_map_hom, Functor.map_comp, eqToHom_map]
    rfl
  rw [conj_eqToHom_iff_heq'] at hr
  have ho := (conj_eqToHom_iff_heq _ _ (inclusion_obj_ordinalSumRightObj _ A)
    (inclusion_obj_ordinalSumRightObj _ A)).mp (inclusion_map_ordinalSumRight g (𝟙 A))
  rw [MonoidalCategory.tensorHom_id] at ho
  have hR₃ := Functor.map_heq (MonoidalCategory.tensorRight A)
    (congrArg inclusion.obj (by ext; simp))
    (congrArg inclusion.obj (by ext; simp)) hm
  exact hL.trans (hr.trans (ho.trans hR₃)).symm

/-- Prepending an endpoint-preserving map to an adjoined-bottom ordinal agrees with
gluing the singleton first and applying right ordinal sum, as an equality of functors. -/
theorem intervalBot_adjoinBot_eq_ordinalSum (A : AugmentedSimplexCategory) :
    (𝟭 EndpointPreserving).prod' ((Functor.const EndpointPreserving).obj (adjoinBot.obj A)) ⋙
        intervalBot =
      ((𝟭 EndpointPreserving).prod'
          ((Functor.const EndpointPreserving).obj (BotPreserving.mk 0)) ⋙
            intervalBot).prod' ((Functor.const EndpointPreserving).obj A) ⋙
        BotPreserving.ordinalSum := by
  refine CategoryTheory.Functor.ext (fun X ↦ intervalBot_obj_adjoinBot X A) fun X Y f ↦ ?_
  simpa [Functor.comp_map] using intervalBot_map_id_adjoinBot f A

end TauCeti.SimplexCategory.EndpointGluing
