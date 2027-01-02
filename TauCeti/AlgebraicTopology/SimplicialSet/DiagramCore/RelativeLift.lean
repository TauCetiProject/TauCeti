/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import TauCeti.AlgebraicTopology.SimplicialObject.MatchingLifts
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutProduct
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying
import TauCeti.CategoryTheory.Monoidal.Closed.Pushout

/-!
# Relative lifts for cores of diagram quasicategories

Given monomorphisms `A ⟶ B` and `L ⟶ K`, a family of `K`-diagrams in `Fun(B, Q)`
extends along a monic weak homotopy equivalence with prescribed restrictions to
`L` and to `Fun(A, Q)`. Uncurrying reduces the two conditions to a single restriction
along the pushout-product of the two monomorphisms.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Proposition 2.14.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits

universe u

open SSet in
/-- The core of the functor quasicategory into `Q` takes pushouts of shapes to pullbacks.
An edge of the glued diagram is an equivalence precisely when both restrictions are. -/
public theorem CategoryTheory.IsPushout.isPullback_core_map_pre_app
    {P U V W : SSet.{u}} {a : U ⟶ V} {b : U ⟶ W} {l : V ⟶ P} {r : W ⟶ P}
    (sq : IsPushout a b l r) (Q : SSet.{u}) [Q.Quasicategory] :
    IsPullback (core.map ((pre l).app Q)) (core.map ((pre r).app Q))
      (core.map ((pre a).app Q)) (core.map ((pre b).app Q)) := by
  have h := sq.isPullback_pre_app Q
  refine IsPullback.mk' ?_ ?_ ?_
  · rw [← core.map_comp, ← core.map_comp, h.w]
  · intro T f g hl hr
    rw [← cancel_mono ((ihom P).obj Q).core.ι]
    apply h.hom_ext
    · rw [Category.assoc, Category.assoc, ← core.map_ι, ← Category.assoc, hl, Category.assoc]
    · rw [Category.assoc, Category.assoc, ← core.map_ι, ← Category.assoc, hr, Category.assoc]
  · intro T v w hvw
    have e : (v ≫ ((ihom V).obj Q).core.ι) ≫ (pre a).app Q =
        (w ≫ ((ihom W).obj Q).core.ι) ≫ (pre b).app Q := by
      rw [Category.assoc, Category.assoc, ← core.map_ι, ← core.map_ι,
        ← Category.assoc, hvw, Category.assoc]
    let f := h.lift _ _ e
    have hl : f ≫ (pre l).app Q = v ≫ ((ihom V).obj Q).core.ι := h.lift_fst _ _ _
    have hr : f ≫ (pre r).app Q = w ≫ ((ihom W).obj Q).core.ι := h.lift_snd _ _ _
    have hf : Subcomplex.range f ≤ ((ihom P).obj Q).core := by
      rw [range_le_core_iff]
      intro y
      apply Edge.isEquivalence_of_isPushout sq
      · apply (Edge.edge_mem_core_iff _).mp
        rw [Edge.map_edge, Edge.mk'_edge, ← NatTrans.comp_app_apply, hl]
        exact (v.app _ y).property
      · apply (Edge.edge_mem_core_iff _).mp
        rw [Edge.map_edge, Edge.mk'_edge, ← NatTrans.comp_app_apply, hr]
        exact (w.app _ y).property
    refine ⟨Subcomplex.lift f hf, ?_, ?_⟩
    · rw [← cancel_mono ((ihom V).obj Q).core.ι, Category.assoc,
        core.map_ι, Subcomplex.lift_ι_assoc, hl]
    · rw [← cancel_mono ((ihom W).obj Q).core.ι, Category.assoc,
        core.map_ι, Subcomplex.lift_ι_assoc, hr]

namespace SSet.diagramCore

variable {X Y A B L K Q : SSet.{u}}

private lemma pre_whiskerRight_app_comp_ihomCurryIso_hom (j : A ⟶ B) :
    (pre (j ▷ K)).app Q ≫ (ihomCurryIso A K Q).hom =
      (ihomCurryIso B K Q).hom ≫ (ihom K).map ((pre j).app Q) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_pre, uncurry_natural_right,
    uncurry_pre_app, ihomCurryIso_hom, uncurry_uncurry_ihomCurry,
    associator_inv_naturality_left_assoc]

private def curryCoreIso (B K Q : SSet.{u}) :
    ((ihom (B ⊗ K)).obj Q).core.toSSet ≅ ((ihom K).obj ((ihom B).obj Q)).core.toSSet :=
  SSet.coreFunctor.mapIso (ihomCurryIso B K Q)

private lemma pre_comp_uncurry (d : L ⟶ K) :
    core.map ((pre d).app ((ihom B).obj Q)) ≫ (curryCoreIso B L Q).inv =
      (curryCoreIso B K Q).inv ≫ core.map ((pre (B ◁ d)).app Q) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (core.map_comp _ _).symm.trans
    ((congrArg core.map (pre_whiskerLeft_app_comp_ihomCurryIso_hom (A := B) Q d)).symm.trans
      (core.map_comp _ _))

private lemma ihom_map_pre_comp_uncurry (j : A ⟶ B) :
    core.map ((ihom K).map ((pre j).app Q)) ≫ (curryCoreIso A K Q).inv =
      (curryCoreIso B K Q).inv ≫ core.map ((pre (j ▷ K)).app Q) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (core.map_comp _ _).symm.trans
    ((congrArg core.map (pre_whiskerRight_app_comp_ihomCurryIso_hom
      (K := K) (Q := Q) j)).symm.trans (core.map_comp _ _))

variable [Q.Quasicategory]

private lemma exists_lift_core_map_pre (i : X ⟶ Y) [Mono i] [IsWeakHomotopyEquivalence i]
    (j : A ⟶ B) [Mono j] (u : X ⟶ ((ihom B).obj Q).core) (w : Y ⟶ ((ihom A).obj Q).core)
    (h : u ≫ core.map ((pre j).app Q) = i ≫ w) :
    ∃ t : Y ⟶ ((ihom B).obj Q).core, i ≫ t = u ∧ t ≫ core.map ((pre j).app Q) = w := by
  have sq : CommSq u i (core.map ((pre j).app Q)) w := ⟨h⟩
  have := SimplicialObject.hasLiftingProperty_of_weakHomotopyEquivalence i
    (core.map ((pre j).app Q))
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

private lemma exists_lift_product (i : X ⟶ Y) [Mono i] [IsWeakHomotopyEquivalence i]
    (j : A ⟶ B) [Mono j] (d : L ⟶ K) [Mono d]
    (u : X ⟶ ((ihom (B ⊗ K)).obj Q).core)
    (w : Y ⟶ ((ihom (A ⊗ K)).obj Q).core)
    (v : Y ⟶ ((ihom (B ⊗ L)).obj Q).core)
    (huv : u ≫ core.map ((pre (B ◁ d)).app Q) = i ≫ v)
    (huw : u ≫ core.map ((pre (j ▷ K)).app Q) = i ≫ w)
    (hvw : v ≫ core.map ((pre (j ▷ L)).app Q) = w ≫ core.map ((pre (A ◁ d)).app Q)) :
    ∃ t : Y ⟶ ((ihom (B ⊗ K)).obj Q).core, i ≫ t = u ∧
      t ≫ core.map ((pre (B ◁ d)).app Q) = v ∧ t ≫ core.map ((pre (j ▷ K)).app Q) = w := by
  let p : pushout (j ▷ L) (A ◁ d) ⟶ B ⊗ K :=
    pushout.desc (B ◁ d) (j ▷ K) (whisker_exchange j d).symm
  have : Mono p := mono_pushoutProduct j d
  have h := (IsPushout.of_hasPushout (j ▷ L) (A ◁ d)).isPullback_core_map_pre_app Q
  have hl : core.map ((pre p).app Q) ≫ core.map ((pre (pushout.inl (j ▷ L) (A ◁ d))).app Q) =
      core.map ((pre (B ◁ d)).app Q) := by
    rw [← core.map_comp, ← NatTrans.comp_app, ← pre_map, pushout.inl_desc]
  have hr : core.map ((pre p).app Q) ≫ core.map ((pre (pushout.inr (j ▷ L) (A ◁ d))).app Q) =
      core.map ((pre (j ▷ K)).app Q) := by
    rw [← core.map_comp, ← NatTrans.comp_app, ← pre_map, pushout.inr_desc]
  have eq : u ≫ core.map ((pre p).app Q) = i ≫ h.lift v w hvw := by
    apply h.hom_ext
    · rw [Category.assoc, Category.assoc, hl, h.lift_fst, huv]
    · rw [Category.assoc, Category.assoc, hr, h.lift_snd, huw]
  obtain ⟨t, ht, hp⟩ := exists_lift_core_map_pre i p u _ eq
  refine ⟨t, ht, ?_, ?_⟩
  · rw [← hl, ← Category.assoc, hp, h.lift_fst]
  · rw [← hr, ← Category.assoc, hp, h.lift_snd]

/-- Extend a family relative to the restriction of the target diagrams along `j`. -/
public theorem exists_lift_pre_zero (i : X ⟶ Y) [Mono i] [IsWeakHomotopyEquivalence i]
    (j : A ⟶ B) [Mono j] (u : X ⟶ ((ihom K).obj ((ihom B).obj Q)).core)
    (w : Y ⟶ ((ihom K).obj ((ihom A).obj Q)).core)
    (huw : u ≫ core.map ((ihom K).map ((pre j).app Q)) = i ≫ w) :
    ∃ t : Y ⟶ ((ihom K).obj ((ihom B).obj Q)).core,
      i ≫ t = u ∧ t ≫ core.map ((ihom K).map ((pre j).app Q)) = w := by
  have : Mono (j ▷ K) := (tensorRight K).map_mono j
  obtain ⟨t, ht, hw⟩ := exists_lift_core_map_pre i (j ▷ K)
    (u ≫ (curryCoreIso B K Q).inv) (w ≫ (curryCoreIso A K Q).inv)
    (by rw [Category.assoc, ← ihom_map_pre_comp_uncurry, ← Category.assoc, huw, Category.assoc])
  refine ⟨t ≫ (curryCoreIso B K Q).hom, ?_, ?_⟩
  · rw [← Category.assoc, (Iso.eq_comp_inv _).mp ht]
  · rw [← cancel_mono (curryCoreIso A K Q).inv, Category.assoc, ihom_map_pre_comp_uncurry,
      Category.assoc, Iso.hom_inv_id_assoc, hw]

/-- Extend a family relative to the restrictions in both diagram variables.
The two prescribed families must agree on the intersection. -/
public theorem exists_lift_pre (i : X ⟶ Y) [Mono i] [IsWeakHomotopyEquivalence i]
    (j : A ⟶ B) [Mono j] (d : L ⟶ K) [Mono d]
    (u : X ⟶ ((ihom K).obj ((ihom B).obj Q)).core)
    (w : Y ⟶ ((ihom K).obj ((ihom A).obj Q)).core)
    (v : Y ⟶ ((ihom L).obj ((ihom B).obj Q)).core)
    (huv : u ≫ core.map ((pre d).app ((ihom B).obj Q)) = i ≫ v)
    (huw : u ≫ core.map ((ihom K).map ((pre j).app Q)) = i ≫ w)
    (hvw : v ≫ core.map ((ihom L).map ((pre j).app Q)) =
      w ≫ core.map ((pre d).app ((ihom A).obj Q))) :
    ∃ t : Y ⟶ ((ihom K).obj ((ihom B).obj Q)).core, i ≫ t = u ∧
      t ≫ core.map ((pre d).app ((ihom B).obj Q)) = v ∧
      t ≫ core.map ((ihom K).map ((pre j).app Q)) = w := by
  obtain ⟨t, ht, hv, hw⟩ := exists_lift_product i j d (u ≫ (curryCoreIso B K Q).inv)
    (w ≫ (curryCoreIso A K Q).inv) (v ≫ (curryCoreIso B L Q).inv)
    (by rw [Category.assoc, ← pre_comp_uncurry, ← Category.assoc, huv, Category.assoc])
    (by rw [Category.assoc, ← ihom_map_pre_comp_uncurry, ← Category.assoc, huw, Category.assoc])
    (by rw [Category.assoc, Category.assoc, ← ihom_map_pre_comp_uncurry, ← pre_comp_uncurry,
      ← Category.assoc, hvw, Category.assoc])
  refine ⟨t ≫ (curryCoreIso B K Q).hom, ?_, ?_, ?_⟩
  · rw [← Category.assoc, (Iso.eq_comp_inv _).mp ht]
  · rw [← cancel_mono (curryCoreIso B L Q).inv, Category.assoc, pre_comp_uncurry,
      Category.assoc, Iso.hom_inv_id_assoc, hv]
  · rw [← cancel_mono (curryCoreIso A K Q).inv, Category.assoc, ihom_map_pre_comp_uncurry,
      Category.assoc, Iso.hom_inv_id_assoc, hw]

end SSet.diagramCore
