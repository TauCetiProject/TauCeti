/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import TauCeti.CategoryTheory.Subfunctor.Image
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Relative free abelian functors

For a functor `V : C ⥤ Type w` and a subfunctor `U : Subfunctor V`, the relative free abelian
functor `ℤ[V] / ℤ[U]` is `cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)`. A morphism
`u : V' ⟶ V` carrying `U' : Subfunctor V'` into `U` induces a morphism
`U'.relativeFreeMap U u h : ℤ[V'] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]`, functorially in maps of pairs.

For instance, for nested subfunctors `W ≤ U ≤ V`, the maps of pairs `(U, W) ⟶ (V, W) ⟶ (V, U)`
induce the two arrows `ℤ[U] / ℤ[W] ⟶ ℤ[V] / ℤ[W] ⟶ ℤ[V] / ℤ[U]` of the exact sequence of the
triple `(V, U, W)`.

## Main results

* `CategoryTheory.Subfunctor.relativeFreeMap`, `CategoryTheory.Subfunctor.π_comp_relativeFreeMap`:
  the induced morphism, characterized on the cokernel projection.
* `CategoryTheory.Subfunctor.relativeFreeMap_id`, `CategoryTheory.Subfunctor.relativeFreeMap_comp`:
  functoriality for maps of pairs `(V', U') ⟶ (V, U)`.
* `CategoryTheory.Subfunctor.isPushout_free_preimage`: for a monomorphism `u : V' ⟶ V`, the square
  `ℤ[u⁻¹ U] ⟶ ℤ[V']`, `ℤ[U] ⟶ ℤ[range u ⊔ U]` is a pushout.
* `CategoryTheory.Subfunctor.shortExact_relativeFreeMap`: for a monomorphism `u : V' ⟶ V`, the
  sequence `0 ⟶ ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U] ⟶ 0` is short exact.

## References

The construction follows `New.Variety.relFreeAb.map`, and the short exact sequence
`New.Variety.relFreeAb.shortExact_triple`, in `grh-lean`
(https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/RelativeChains.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), and a first Tau Ceti formalization by
weiwensangsang, whose proof of short exactness through a pushout square is followed here.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Subfunctor

/-- For a morphism `u : V' ⟶ V` carrying `U' : Subfunctor V'` into `U : Subfunctor V`, the
induced morphism `ℤ[V'] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]` on relative free abelian functors. -/
noncomputable def relativeFreeMap {V' V : C ⥤ Type w} (U' : Subfunctor V') (U : Subfunctor V)
    (u : V' ⟶ V) (h : U' ≤ U.preimage u) :
    cokernel (Functor.whiskerRight U'.ι AddCommGrpCat.free) ⟶
      cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  have hsq : (homOfLe h ≫ U.fromPreimage u) ≫ U.ι = U'.ι ≫ u := by simp [fromPreimage_ι]
  cokernel.map _ _ (Functor.whiskerRight (homOfLe h ≫ U.fromPreimage u) AddCommGrpCat.free)
    (Functor.whiskerRight u AddCommGrpCat.free) <| by
      simpa only [Functor.whiskerRight_comp] using
        congrArg (Functor.whiskerRight · AddCommGrpCat.free) hsq

/-- `U'.relativeFreeMap U u h` is induced by `ℤ[u] : ℤ[V'] ⟶ ℤ[V]` on cokernels. -/
@[reassoc (attr := simp)]
lemma π_comp_relativeFreeMap {V' V : C ⥤ Type w} (U' : Subfunctor V') (U : Subfunctor V)
    (u : V' ⟶ V) (h : U' ≤ U.preimage u) :
    cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free) ≫ U'.relativeFreeMap U u h =
      Functor.whiskerRight u AddCommGrpCat.free ≫
        cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.π_desc _ _ _

/-- The identity of `V` induces the identity of `ℤ[V] / ℤ[U]`. -/
@[simp]
lemma relativeFreeMap_id {V : C ⥤ Type w} (U : Subfunctor V) :
    U.relativeFreeMap U (𝟙 V) U.preimage_id.ge = 𝟙 _ := by
  simp only [relativeFreeMap, Functor.whiskerRight_id']
  exact cokernel.map_id _ _ _

/-- `Subfunctor.relativeFreeMap` is compatible with composition of maps of pairs. -/
@[reassoc (attr := simp)]
lemma relativeFreeMap_comp {V'' V' V : C ⥤ Type w} (U'' : Subfunctor V'') (U' : Subfunctor V')
    (U : Subfunctor V) (v : V'' ⟶ V') (u : V' ⟶ V) (h₁ : U'' ≤ U'.preimage v)
    (h₂ : U' ≤ U.preimage u) :
    U''.relativeFreeMap U' v h₁ ≫ U'.relativeFreeMap U u h₂ =
      U''.relativeFreeMap U (v ≫ u)
        (by simpa only [preimage_comp] using h₁.trans (U'.preimage_mono h₂ v)) :=
  (cancel_epi (cokernel.π _)).1 (by simp [Functor.whiskerRight_comp])

/-- For a monomorphism `u : V' ⟶ V` and `U : Subfunctor V`, the square of free abelian functors
with vertices `ℤ[u⁻¹ U]`, `ℤ[V']`, `ℤ[U]` and `ℤ[range u ⊔ U]` is a pushout. -/
lemma isPushout_free_preimage {V' V : C ⥤ Type w} (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    IsPushout (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)
      (Functor.whiskerRight (U.fromPreimage u) AddCommGrpCat.free)
      (Functor.whiskerRight (lift u (le_sup_left : range u ≤ range u ⊔ U)) AddCommGrpCat.free)
      (Functor.whiskerRight (homOfLe (le_sup_right : U ≤ range u ⊔ U)) AddCommGrpCat.free) :=
  IsPushout.of_forall_isPushout_app fun c ↦ by
    have : Mono ((range u ⊔ U).ι.app c) := (mono_iff_injective _).2 fun _ _ h ↦ Subtype.ext h
    have hpb : IsPullback ((U.preimage u).ι.app c) ((U.fromPreimage u).app c) (u.app c)
        (U.ι.app c) := by
      rw [Types.isPullback_iff]
      refine ⟨NatTrans.congr_app (U.fromPreimage_ι u).symm c, fun _ _ h ↦ Subtype.ext h.1,
        fun x y h ↦ ⟨⟨x, ?_⟩, rfl, Subtype.ext h⟩⟩
      change u.app c x ∈ U.obj c
      rw [h]
      exact y.property
    have hsurj : Set.range ((lift u (le_sup_left : range u ≤ range u ⊔ U)).app c) ⊔
        Set.range ((homOfLe (le_sup_right : U ≤ range u ⊔ U)).app c) = Set.univ := by
      refine Set.eq_univ_of_forall fun ⟨x, hx⟩ ↦ ?_
      rcases hx with ⟨y, rfl⟩ | hx
      · exact Or.inl ⟨y, rfl⟩
      · exact Or.inr ⟨⟨x, hx⟩, rfl⟩
    exact (Types.isPushout_of_isPullback_of_mono hpb (NatTrans.congr_app (lift_ι _ _) c)
      (NatTrans.congr_app (homOfLe_ι _) c) hsurj fun _ _ _ _ h ↦ Subtype.ext h).map
      AddCommGrpCat.free

/-- Equal subfunctors `U' = U` of `V` give an isomorphism `ℤ[V] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]`. -/
lemma isIso_relativeFreeMap_id_of_eq {V : C ⥤ Type w} {U' U : Subfunctor V} (e : U' = U)
    (h : U' ≤ U.preimage (𝟙 V)) : IsIso (U'.relativeFreeMap U (𝟙 V) h) := by
  subst e
  rw [relativeFreeMap_id]
  infer_instance

/-- `ℤ[u]` factors through `ℤ[range u ⊔ U] ⟶ ℤ[V]`. -/
private lemma whiskerRight_lift_sup_comp_ι {V' V : C ⥤ Type w} (u : V' ⟶ V) (U : Subfunctor V) :
    Functor.whiskerRight (lift u (le_sup_left : range u ≤ range u ⊔ U)) AddCommGrpCat.free ≫
      Functor.whiskerRight (range u ⊔ U).ι AddCommGrpCat.free =
        Functor.whiskerRight u AddCommGrpCat.free := by
  rw [← Functor.whiskerRight_comp, lift_ι]

/-- The composite `ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U]` vanishes. -/
lemma relativeFreeMap_comp_relativeFreeMap_sup {V' V : C ⥤ Type w} (u : V' ⟶ V)
    (U : Subfunctor V) :
    (U.preimage u).relativeFreeMap U u le_rfl ≫
      U.relativeFreeMap (range u ⊔ U) (𝟙 V) (le_sup_right.trans (preimage_id _).ge) = 0 := by
  refine (cancel_epi (cokernel.π _)).1 ?_
  rw [relativeFreeMap_comp, π_comp_relativeFreeMap, comp_zero, Category.comp_id,
    ← whiskerRight_lift_sup_comp_ι u U, Category.assoc, cokernel.condition, comp_zero]

/-- For a monomorphism `u : V' ⟶ V` and `U : Subfunctor V`, the sequence
`0 ⟶ ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U] ⟶ 0` is short exact. -/
theorem shortExact_relativeFreeMap {V' V : C ⥤ Type w} (u : V' ⟶ V) [Mono u]
    (U : Subfunctor V) :
    (ShortComplex.mk ((U.preimage u).relativeFreeMap U u le_rfl)
      (U.relativeFreeMap (range u ⊔ U) (𝟙 V) (le_sup_right.trans (preimage_id _).ge))
      (relativeFreeMap_comp_relativeFreeMap_sup u U)).ShortExact := by
  let a := Functor.whiskerRight (homOfLe (le_sup_right : U ≤ range u ⊔ U)) AddCommGrpCat.free
  let b := Functor.whiskerRight (range u ⊔ U).ι AddCommGrpCat.free
  have hab : a ≫ b = Functor.whiskerRight U.ι AddCommGrpCat.free := by
    rw [← Functor.whiskerRight_comp, homOfLe_ι]
  have := isIso_cokernel_map_of_isPushout (isPushout_free_preimage u U)
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (S₁ := ShortComplex.mk _ _ (relativeFreeMap_comp_relativeFreeMap_sup u U))
    (S₂ := TauCeti.cokernelCompSequence a b)
    (asIso (cokernel.map _ _ _ _ (isPushout_free_preimage u U).w.symm))
    (cokernel.mapIso (Functor.whiskerRight U.ι AddCommGrpCat.free) (a ≫ b) (Iso.refl _)
      (Iso.refl _) (by simp [hab])) (Iso.refl _) ?_ ?_).symm
    (TauCeti.cokernelCompSequence_shortExact a b)
  · exact coequalizer.hom_ext (by simp [b, reassoc_of% whiskerRight_lift_sup_comp_ι u U])
  · exact coequalizer.hom_ext (by simp [b])

end Subfunctor

end CategoryTheory
