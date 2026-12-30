/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Subfunctor.Image
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Subfunctor.Pushout

/-!
# Relative free abelian functors

For a functor `V : C ⥤ Type w` and a subfunctor `U : Subfunctor V`, the relative free abelian
functor `ℤ[V] / ℤ[U]` is `cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)`. A morphism
`u : V' ⟶ V` carrying `U' : Subfunctor V'` into `U` induces a morphism
`U'.relativeFreeMap U u h : ℤ[V'] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]`, functorially in maps of pairs.

For instance, for nested subfunctors `W ≤ U ≤ V`, the maps of pairs `(U, W) ⟶ (V, W) ⟶ (V, U)`
induce the two arrows `ℤ[U] / ℤ[W] ⟶ ℤ[V] / ℤ[W] ⟶ ℤ[V] / ℤ[U]` of the exact sequence of the
triple `(V, U, W)`: the case `u = U.ι` of `CategoryTheory.Subfunctor.shortExact_relativeFreeMap`.

## Main results

* `CategoryTheory.Subfunctor.relativeFreeMap`, `CategoryTheory.Subfunctor.π_comp_relativeFreeMap`:
  the induced morphism, characterized on the cokernel projection.
* `CategoryTheory.Subfunctor.relativeFreeMap_id`, `CategoryTheory.Subfunctor.relativeFreeMap_comp`:
  functoriality for maps of pairs `(V', U') ⟶ (V, U)`.
* `CategoryTheory.Subfunctor.relativeFreeIso`: an isomorphism `u : V' ≅ V` with
  `U' = U.preimage u.hom` induces an isomorphism `ℤ[V'] / ℤ[U'] ≅ ℤ[V] / ℤ[U]`.
* `CategoryTheory.Subfunctor.relativeFreeMap_eq_zero_of_range_le`: the induced morphism vanishes
  if `u` lands in `U`.
* `CategoryTheory.Subfunctor.shortExact_relativeFreeMap`: for `u : V' ⟶ V` injective off `u⁻¹ U`
  (e.g. a monomorphism), the sequence
  `0 ⟶ ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U] ⟶ 0` is short exact.
* `CategoryTheory.Subfunctor.isColimitCokernelCoforkHomOfLe`: for `U' ≤ A` with the same preimage
  in `A` as `U`, `ℤ[A] / ℤ[U ∩ A]` is the cokernel of `ℤ[U'] ⟶ ℤ[A]`.

## References

The construction follows `New.Variety.relFreeAb.map`, and the short exact sequence
`New.Variety.relFreeAb.shortExact_triple`, in `grh-lean` (https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/RelativeChains.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), and a first Tau Ceti formalization by
weiwensangsang (https://github.com/TauCetiProject/TauCeti/pull/53079), whose proof of short exactness through a pushout square is followed here.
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

/-- If `u : V' ⟶ V` lands in `U`, the map `ℤ[V'] ⟶ ℤ[V] / ℤ[U]` induced by `u` is zero. -/
lemma whiskerRight_comp_cokernel_π_eq_zero_of_range_le {V' V : C ⥤ Type w} (U : Subfunctor V)
    (u : V' ⟶ V) (hu : range u ≤ U) :
    Functor.whiskerRight u AddCommGrpCat.free ≫
      cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free) = 0 := by
  rw [← lift_ι u hu, Functor.whiskerRight_comp, Category.assoc, cokernel.condition, comp_zero]

/-- If `u : V' ⟶ V` lands in `U`, the induced map `ℤ[V'] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]` is zero. -/
lemma relativeFreeMap_eq_zero_of_range_le {V' V : C ⥤ Type w} (U' : Subfunctor V')
    (U : Subfunctor V) (u : V' ⟶ V) (h : U' ≤ U.preimage u) (hu : range u ≤ U) :
    U'.relativeFreeMap U u h = 0 := by
  refine (cancel_epi (cokernel.π _)).1 ?_
  rw [π_comp_relativeFreeMap, comp_zero, whiskerRight_comp_cokernel_π_eq_zero_of_range_le U u hu]

/-- The composite `ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U]` vanishes. -/
@[reassoc (attr := simp high)]
lemma relativeFreeMap_comp_relativeFreeMap_range_sup_eq_zero {V' V : C ⥤ Type w}
    (U : Subfunctor V) (u : V' ⟶ V) :
    (U.preimage u).relativeFreeMap U u le_rfl ≫
      U.relativeFreeMap (range u ⊔ U) (𝟙 V) (le_sup_right.trans (preimage_id _).ge) = 0 := by
  simp only [relativeFreeMap_comp, Category.comp_id]
  exact relativeFreeMap_eq_zero_of_range_le _ _ _ _ le_sup_left

/-- For `U : Subfunctor V` and `u : V' ⟶ V` injective off `u⁻¹ U` (e.g. a monomorphism), the
sequence `0 ⟶ ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U] ⟶ 0` is short exact. -/
theorem shortExact_relativeFreeMap {V' V : C ⥤ Type w} (U : Subfunctor V) (u : V' ⟶ V)
    (hu : ∀ c, Set.InjOn (u.app c) ((U.preimage u).obj c)ᶜ) :
    (ShortComplex.mk ((U.preimage u).relativeFreeMap U u le_rfl)
      (U.relativeFreeMap (range u ⊔ U) (𝟙 V) (le_sup_right.trans (preimage_id _).ge))
      (relativeFreeMap_comp_relativeFreeMap_range_sup_eq_zero U u)).ShortExact := by
  let a := Functor.whiskerRight (homOfLe (le_sup_right : U ≤ range u ⊔ U)) AddCommGrpCat.free
  let b := Functor.whiskerRight (range u ⊔ U).ι AddCommGrpCat.free
  have hab : a ≫ b = Functor.whiskerRight U.ι AddCommGrpCat.free := by
    rw [← Functor.whiskerRight_comp, homOfLe_ι]
  have sq :=
    (U.isPushout_preimage u hu).map ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free)
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (S₁ := ShortComplex.mk _ _ (relativeFreeMap_comp_relativeFreeMap_range_sup_eq_zero U u))
    (S₂ := TauCeti.cokernelCompSequence a b)
    (@asIso _ _ _ _ _ (isIso_cokernel_map_of_isPushout sq))
    (cokernelIsoOfEq hab.symm) (Iso.refl _) ?_ ?_).symm
    (TauCeti.cokernelCompSequence_shortExact a b)
  · exact coequalizer.hom_ext (by simp [a, b, ← Functor.whiskerRight_comp_assoc])
  · exact coequalizer.hom_ext (by simp [b])

/-- If `U' ≤ A` has the same preimage in `A` as `U`, the map `ℤ[U'] ⟶ ℤ[A]` dies in
`ℤ[A] / ℤ[U ∩ A]`. -/
@[reassoc]
lemma whiskerRight_homOfLe_comp_cokernel_π_eq_zero {V : C ⥤ Type w} {U A U' : Subfunctor V}
    (h : U' ≤ A) (hU : U'.preimage A.ι = U.preimage A.ι) :
    Functor.whiskerRight (homOfLe h) AddCommGrpCat.free ≫
      cokernel.π (Functor.whiskerRight (U.preimage A.ι).ι AddCommGrpCat.free) = 0 :=
  whiskerRight_comp_cokernel_π_eq_zero_of_range_le _ _ ((range_homOfLe h).trans hU).le

/-- If `U' ≤ A` has the same preimage in `A` as `U`, then `ℤ[A] / ℤ[U ∩ A]` is a cokernel of
`ℤ[U'] ⟶ ℤ[A]`. -/
noncomputable def isColimitCokernelCoforkHomOfLe {V : C ⥤ Type w} {U A U' : Subfunctor V}
    (h : U' ≤ A) (hU : U'.preimage A.ι = U.preimage A.ι) :
    IsColimit (CokernelCofork.ofπ _ (whiskerRight_homOfLe_comp_cokernel_π_eq_zero h hU)) :=
  isCokernelEpiComp (cokernelIsCokernel _)
    (Functor.whiskerRight (isoOfRangeEq (homOfLe h) ((range_homOfLe h).trans hU)).hom
      AddCommGrpCat.free) (by rw [← Functor.whiskerRight_comp, isoOfRangeEq_hom_ι])

/-- An isomorphism `u : V' ≅ V` identifying `U'` with the preimage of `U` induces an isomorphism
`ℤ[V'] / ℤ[U'] ≅ ℤ[V] / ℤ[U]` of relative free abelian functors. -/
noncomputable def relativeFreeIso {V' V : C ⥤ Type w} (U' : Subfunctor V') (U : Subfunctor V)
    (u : V' ≅ V) (h : U' = U.preimage u.hom) :
    cokernel (Functor.whiskerRight U'.ι AddCommGrpCat.free) ≅
      cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) where
  hom := U'.relativeFreeMap U u.hom h.le
  inv := U.relativeFreeMap U' u.inv
    (by rw [h, ← preimage_comp, u.inv_hom_id, preimage_id])
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The forward map of `relativeFreeIso` is the map of relative free functors along `u.hom`. -/
@[simp]
lemma relativeFreeIso_hom {V' V : C ⥤ Type w} (U' : Subfunctor V') (U : Subfunctor V)
    (u : V' ≅ V) (h : U' = U.preimage u.hom) :
    (U'.relativeFreeIso U u h).hom = U'.relativeFreeMap U u.hom h.le :=
  (rfl)

/-- The inverse of `relativeFreeIso` is the map of relative free functors along `u.inv`. -/
@[simp]
lemma relativeFreeIso_inv {V' V : C ⥤ Type w} (U' : Subfunctor V') (U : Subfunctor V)
    (u : V' ≅ V) (h : U' = U.preimage u.hom) :
    (U'.relativeFreeIso U u h).inv = U.relativeFreeMap U' u.inv
      (by rw [h, ← preimage_comp, u.inv_hom_id, preimage_id]) :=
  (rfl)

end Subfunctor

end CategoryTheory
