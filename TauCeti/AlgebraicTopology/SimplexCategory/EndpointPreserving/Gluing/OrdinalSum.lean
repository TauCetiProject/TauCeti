/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction.OrdinalSum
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
restriction, together with the existing characterization `eq_intervalBot_map_iff`.
-/

public section

open CategoryTheory Simplicial
open scoped CategoryTheory.Prod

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
  simp only [gluingInl_mk_zero_right] at h
  -- Match the underlying interval map across its `WideSubcategory` boundary wrappers.
  erw [intervalBot_map_hom, ← eqToHom_comp_iff]
  exact h

private theorem gluingInl_comp_ordinalSum_adjoinBot {X Y : EndpointPreserving}
    (f : X ⟶ Y) (A : AugmentedSimplexCategory) :
    gluingInl X.obj (adjoinBot.obj A).obj ≫
        (eqToHom (intervalBot_obj_adjoinBot X A) ≫
          BotPreserving.ordinalSum.map
            (intervalBot.map (X := (X, BotPreserving.mk 0)) (Y := (Y, BotPreserving.mk 0))
              (f, 𝟙 (BotPreserving.mk 0)) ×ₘ 𝟙 A) ≫
          eqToHom (intervalBot_obj_adjoinBot Y A).symm).hom =
      f.hom ≫ gluingInl Y.obj (adjoinBot.obj A).obj := by
  rw [WideSubcategory.comp_def, WideSubcategory.comp_def,
    WideSubcategory.eqToHom_hom, WideSubcategory.eqToHom_hom,
    BotPreserving.ordinalSum_map_hom]
  cases A with
  | star =>
    rw [ordinalSumRight_map_star, intervalBot_map_mk_zero_hom]
    -- `gluingInl _ (adjoinBot.obj .star).obj` reduces to `eqToHom` after unfolding `adjoinBot`.
    erw [gluingInl_mk_zero_right, gluingInl_mk_zero_right]
    apply eq_of_heq
    -- Reassociate and strip `eqToHom` transports around `f.hom`.
    repeat erw [Category.assoc]
    refine (eqToHom_comp_heq_iff _ _ _).mpr ?_
    refine (eqToHom_comp_heq_iff _ _ _).mpr ?_
    refine (eqToHom_comp_heq_iff _ _ _).mpr ?_
    refine (heq_comp_eqToHom_iff _ _ ?_).mpr ?_
    · simp [intervalBot_obj]
    · erw [← Category.assoc, comp_eqToHom_heq_iff]
      exact (comp_eqToHom_heq_iff _ _ _).mpr HEq.rfl
  | of B =>
    rw [ordinalSumRight_map_of]
    apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro i; apply Fin.ext
    -- Expand composition to `toOrderHom` and strip the outer `eqToHom` transport on `.val`.
    repeat erw [SimplexCategory.comp_toOrderHom]
    simp only [OrderHom.comp_coe, Function.comp_apply]
    erw [SimplexCategory.eqToHom_toOrderHom_val]
    have hi : (eqToHom (congrArg WideSubcategory.obj
          (intervalBot_obj_adjoinBot X (.of B)))).toOrderHom
        ((gluingInl X.obj (adjoinBot.obj (.of B)).obj).toOrderHom i) =
        ((⟨i.val, by simp [intervalBot_obj]⟩ :
          Fin ((intervalBot.obj (X, BotPreserving.mk 0)).obj.len + 1)).castAdd (B.len + 1)).cast
          (Nat.succ_add (intervalBot.obj (X, BotPreserving.mk 0)).obj.len (B.len + 1)) := by
      apply Fin.ext
      -- Unfold `WideSubcategory.obj` and `adjoinBot.obj` wrappers when computing vertex indices.
      erw [SimplexCategory.eqToHom_toOrderHom_val, gluingInl_apply]
      simp
    -- Transport `hi` and `tensorHomOf_apply_castAdd` across `BotPreserving` wrappers.
    erw [hi, tensorHomOf_apply_castAdd]
    -- Unfold `intervalBot.map` and `EndpointPreserving` wrappers to reach vertex arithmetic.
    erw [intervalBot_map_mk_zero_hom, SimplexCategory.comp_toOrderHom,
      SimplexCategory.comp_toOrderHom, gluingInl_apply]
    simp only [OrderHom.comp_coe, Function.comp_apply, Fin.val_cast, Fin.val_castAdd]
    -- Strip the outer `eqToHom` transport.
    erw [SimplexCategory.eqToHom_toOrderHom_val]

private lemma endpointPreserving_hom_last_val {X Y : EndpointPreserving} (f : X ⟶ Y)
    (a : Fin (X.obj.len + 1)) (ha : a.val = X.obj.len) :
    (f.hom.toOrderHom a).val = Y.obj.len := by
  have : a = Fin.last X.obj.len := Fin.ext ha
  subst this
  -- Unfold `EndpointPreserving` to apply the top-preservation law to `f.hom`.
  erw [EndpointPreserving.hom_toOrderHom_last]
  simp

private theorem gluingInr_comp_ordinalSum_adjoinBot_of {X Y : EndpointPreserving}
    (f : X ⟶ Y) {B : SimplexCategory} :
    gluingInr X.obj (adjoinBot.obj (.of B)).obj ≫
        (eqToHom (congrArg WideSubcategory.obj (intervalBot_obj_adjoinBot X (.of B))) ≫
          ordinalSumRight.map
            ((intervalBot.map (X := (X, BotPreserving.mk 0)) (Y := (Y, BotPreserving.mk 0))
                (f, 𝟙 (BotPreserving.mk 0)) ×ₘ
                𝟙 (WithInitial.of B : AugmentedSimplexCategory)).1.hom ×ₘ
              (intervalBot.map (X := (X, BotPreserving.mk 0)) (Y := (Y, BotPreserving.mk 0))
                (f, 𝟙 (BotPreserving.mk 0)) ×ₘ
                𝟙 (WithInitial.of B : AugmentedSimplexCategory)).2) ≫
          eqToHom (congrArg WideSubcategory.obj (intervalBot_obj_adjoinBot Y (.of B)).symm)) =
      gluingInr Y.obj (adjoinBot.obj (.of B)).obj := by
  rw [ordinalSumRight_map_of]
  apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro j; apply Fin.ext
  -- Expand composition to `toOrderHom` and strip the outer `eqToHom` transport on `.val`.
  repeat erw [SimplexCategory.comp_toOrderHom]
  simp only [OrderHom.comp_coe, Function.comp_apply, WithInitial.down_id]
  erw [SimplexCategory.eqToHom_toOrderHom_val]
  induction j using Fin.cases with
  | zero =>
    have hj : (eqToHom (congrArg WideSubcategory.obj
          (intervalBot_obj_adjoinBot X (.of B)))).toOrderHom
        ((gluingInr X.obj (adjoinBot.obj (.of B)).obj).toOrderHom 0) =
        ((Fin.last (intervalBot.obj (X, BotPreserving.mk 0)).obj.len).castAdd
          (B.len + 1)).cast (Nat.succ_add (intervalBot.obj (X, BotPreserving.mk 0)).obj.len
          (B.len + 1)) := by
      apply Fin.ext
      -- Unfold `WideSubcategory.obj` and `adjoinBot.obj` wrappers when computing vertex `0`.
      erw [SimplexCategory.eqToHom_toOrderHom_val, gluingInr_apply]
      simp [intervalBot_obj]
    -- Transport `hj` and `tensorHomOf_apply_castAdd` across `BotPreserving` wrappers.
    erw [hj, tensorHomOf_apply_castAdd]
    -- Unfold `intervalBot.map` and `adjoinBot.obj` wrappers when computing vertex `0`.
    erw [intervalBot_map_mk_zero_hom, SimplexCategory.comp_toOrderHom,
      SimplexCategory.comp_toOrderHom, gluingInr_apply]
    simp only [OrderHom.comp_coe, Function.comp_apply, Fin.val_cast, Fin.val_castAdd,
      Fin.val_zero, Nat.add_zero]
    -- Strip the outer `eqToHom` transport across `BotPreserving` wrappers.
    erw [SimplexCategory.eqToHom_toOrderHom_val]
    refine (endpointPreserving_hom_last_val f _ ?_).trans rfl
    -- Evaluate the inner `eqToHom` transport on `Fin.last`.
    erw [SimplexCategory.eqToHom_toOrderHom_val]
    simp [intervalBot_obj]
  | succ k =>
    have hj : (eqToHom (congrArg WideSubcategory.obj
          (intervalBot_obj_adjoinBot X (.of B)))).toOrderHom
        ((gluingInr X.obj (adjoinBot.obj (.of B)).obj).toOrderHom k.succ) =
        ((⟨k.val, k.isLt⟩ : Fin (B.len + 1)).natAdd
          ((intervalBot.obj (X, BotPreserving.mk 0)).obj.len + 1)).cast
          (Nat.succ_add (intervalBot.obj (X, BotPreserving.mk 0)).obj.len (B.len + 1)) := by
      apply Fin.ext
      -- Unfold `WideSubcategory.obj` and `adjoinBot.obj` wrappers when computing `k.succ`.
      erw [SimplexCategory.eqToHom_toOrderHom_val, gluingInr_apply]
      simp [intervalBot_obj]
      omega
    -- Transport `hj`, `tensorHomOf_apply_natAdd`, and `gluingInr_apply` across wrappers.
    erw [hj, tensorHomOf_apply_natAdd, gluingInr_apply]
    simp only [Fin.val_cast, Fin.val_natAdd, SimplexCategory.id_toOrderHom, OrderHom.id_coe,
      id_eq, intervalBot_obj, BotPreserving.mk, SimplexCategory.len_mk, Fin.val_succ]
    omega

private theorem gluingInr_comp_ordinalSum_adjoinBot {X Y : EndpointPreserving}
    (f : X ⟶ Y) (A : AugmentedSimplexCategory) :
    gluingInr X.obj (adjoinBot.obj A).obj ≫
        (eqToHom (intervalBot_obj_adjoinBot X A) ≫
          BotPreserving.ordinalSum.map
            (intervalBot.map (X := (X, BotPreserving.mk 0)) (Y := (Y, BotPreserving.mk 0))
              (f, 𝟙 (BotPreserving.mk 0)) ×ₘ 𝟙 A) ≫
          eqToHom (intervalBot_obj_adjoinBot Y A).symm).hom =
      gluingInr Y.obj (adjoinBot.obj A).obj := by
  rw [WideSubcategory.comp_def, WideSubcategory.comp_def,
    WideSubcategory.eqToHom_hom, WideSubcategory.eqToHom_hom,
    BotPreserving.ordinalSum_map_hom]
  cases A with
  | star =>
    rw [ordinalSumRight_map_star, intervalBot_map_mk_zero_hom]
    apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro j; apply Fin.ext
    obtain rfl := Fin.eq_zero j
    -- Strip `SimplexCategory.comp` and boundary `eqToHom`s without unifying wrapper types.
    repeat erw [SimplexCategory.comp_toOrderHom]
    simp only [OrderHom.comp_coe]
    -- Strip outer `eqToHom` transports on `.val`.
    erw [SimplexCategory.eqToHom_toOrderHom_val, SimplexCategory.eqToHom_toOrderHom_val]
    refine (endpointPreserving_hom_last_val f _ ?_).trans ?_
    · -- Evaluate the nested `eqToHom` transports on `gluingInr _ 0`.
      erw [SimplexCategory.eqToHom_toOrderHom_val, SimplexCategory.eqToHom_toOrderHom_val,
        gluingInr_apply, Fin.val_mk, Fin.val_zero]
      simp
    · -- Unfold `adjoinBot.obj .star` and evaluate `0 : Fin 1`.
      erw [gluingInr_apply, Fin.val_mk, Fin.val_zero]
      simp
  | of B => exact gluingInr_comp_ordinalSum_adjoinBot_of f (B := B)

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
  symm
  refine (eq_intervalBot_map_iff f (𝟙 (adjoinBot.obj A)) _).2
    ⟨gluingInl_comp_ordinalSum_adjoinBot f A, ?_⟩
  -- Unfold `(𝟙 (adjoinBot.obj A)).hom` in the right-gluing hypothesis.
  erw [WideSubcategory.id_def, Category.id_comp]
  exact gluingInr_comp_ordinalSum_adjoinBot f A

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
