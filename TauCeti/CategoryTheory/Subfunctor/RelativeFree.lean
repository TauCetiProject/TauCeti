/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Subfunctor.MayerVietoris
import TauCeti.CategoryTheory.Subfunctor.Representable

/-!
# Relative free abelian functors, algebraic excision, and exact sequences of triples

For a functor `V : C ⥤ Type w` and a subfunctor `U : Subfunctor V`, the relative free abelian
functor `ℤ[V] / ℤ[U]` is `cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)`. A morphism
`u : V' ⟶ V` carrying `U' : Subfunctor V'` into `U` induces a morphism
`Subfunctor.relativeFreeMap u h : ℤ[V'] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]`.

## Main results

* `CategoryTheory.Subfunctor.relativeFreeMap`, `CategoryTheory.Subfunctor.π_comp_relativeFreeMap`,
  `CategoryTheory.Subfunctor.relativeFreeMap_id`, `CategoryTheory.Subfunctor.relativeFreeMap_comp`,
  `CategoryTheory.Subfunctor.relativeFreeIsoOfEq`:
  functoriality of `ℤ[V] / ℤ[U]` for maps of pairs `(V', U') ⟶ (V, U)` and isomorphism for equal
  subfunctors.
* `CategoryTheory.Subfunctor.isPushout_free_preimage`,
  `CategoryTheory.Subfunctor.relativeFreeExcisionIso`,
  `CategoryTheory.Subfunctor.π_comp_relativeFreeExcisionIso_hom`: for a monomorphism `u : V' ⟶ V`
  and `U : Subfunctor V`, the excision pushout square of free abelian functors and the induced
  canonical isomorphism `ℤ[V'] / ℤ[u⁻¹ U] ≅ ℤ[range u ⊔ U] / ℤ[U]`.
* `CategoryTheory.Subfunctor.relativeFreeMap_comp_relativeFreeMap_eq_zero`,
  `CategoryTheory.Subfunctor.shortExact_mk_relativeFreeMap`: for a monomorphism `u : V' ⟶ V` and
  `U : Subfunctor V`, the sequence
  `0 ⟶ ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U] ⟶ 0` is short exact.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/Etale/RelativeChains.lean` (`New.Variety.relFreeAb.map`,
`New.Variety.relFreeAb.shortExact_triple`), generalized to arbitrary universes `w, v, u` and
factored through `IsPushout.of_iso'` and `isIso_cokernel_map_of_isPushout`.
-/

public section

open CategoryTheory Limits Abelian

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- For a morphism `u : V' ⟶ V` carrying `U' : Subfunctor V'` into `U : Subfunctor V`, the
induced morphism `ℤ[V'] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]` on relative free abelian functors. -/
noncomputable def Subfunctor.relativeFreeMap {V' V : C ⥤ Type w}
    {U' : Subfunctor V'} {U : Subfunctor V} (u : V' ⟶ V) (h : U' ≤ U.preimage u) :
    cokernel (Functor.whiskerRight U'.ι AddCommGrpCat.free) ⟶
      cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.map _ _ (Functor.whiskerRight (Subfunctor.homOfLe h ≫ U.fromPreimage u)
    AddCommGrpCat.free) (Functor.whiskerRight u AddCommGrpCat.free) (by
      rw [← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp, Category.assoc,
        Subfunctor.fromPreimage_ι, Subfunctor.homOfLe_ι_assoc])

@[reassoc (attr := simp)]
lemma Subfunctor.π_comp_relativeFreeMap {V' V : C ⥤ Type w}
    {U' : Subfunctor V'} {U : Subfunctor V} (u : V' ⟶ V) (h : U' ≤ U.preimage u) :
    cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free) ≫ Subfunctor.relativeFreeMap u h =
      Functor.whiskerRight u AddCommGrpCat.free ≫
        cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.π_desc _ _ _

@[simp]
lemma Subfunctor.relativeFreeMap_id {V : C ⥤ Type w} (U : Subfunctor V)
    (h : U ≤ U.preimage (𝟙 V) := (U.preimage_id).ge) :
    Subfunctor.relativeFreeMap (U' := U) (U := U) (𝟙 V) h = 𝟙 _ := by
  apply coequalizer.hom_ext; simp

@[simp]
lemma Subfunctor.relativeFreeMap_comp {V'' V' V : C ⥤ Type w}
    {U'' : Subfunctor V''} {U' : Subfunctor V'} {U : Subfunctor V}
    (v : V'' ⟶ V') (u : V' ⟶ V) (h₁ : U'' ≤ U'.preimage v) (h₂ : U' ≤ U.preimage u) :
    Subfunctor.relativeFreeMap v h₁ ≫ Subfunctor.relativeFreeMap u h₂ =
      Subfunctor.relativeFreeMap (v ≫ u)
        (by rw [Subfunctor.preimage_comp]; exact h₁.trans (Subfunctor.preimage_mono h₂ v)) := by
  apply coequalizer.hom_ext; simp [Functor.whiskerRight_comp]

/-- For a monomorphism `u : V' ⟶ V` and `U : Subfunctor V`, the square of free abelian functors
formed by `u⁻¹ U`, `V'`, `U`, and `range u ⊔ U` is a pushout. -/
lemma Subfunctor.isPushout_free_preimage {V' V : C ⥤ Type w}
    (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    IsPushout
      (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)
      (Functor.whiskerRight (U.fromPreimage u) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.lift u
        (le_sup_left : Subfunctor.range u ≤ Subfunctor.range u ⊔ U)) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.homOfLe
        (le_sup_right : U ≤ Subfunctor.range u ⊔ U)) AddCommGrpCat.free) := by
  let W : Subfunctor V := Subfunctor.range u
  let F := (Functor.whiskeringRight C (Type w) AddCommGrpCat.{w}).obj AddCommGrpCat.free
  have htop : (Subfunctor.preimageIsoRangeInf u U).hom ≫
      Subfunctor.homOfLe (inf_le_left : W ⊓ U ≤ W) =
      (U.preimage u).ι ≫ (asIso (Subfunctor.toRange u)).hom :=
    Subfunctor.preimageIsoRangeInf_hom_comp_left u U
  have hleft : (Subfunctor.preimageIsoRangeInf u U).hom ≫
      Subfunctor.homOfLe (inf_le_right : W ⊓ U ≤ U) = U.fromPreimage u :=
    Subfunctor.preimageIsoRangeInf_hom_comp_right u U
  have hright : (asIso (Subfunctor.toRange u)).hom ≫
      Subfunctor.homOfLe (le_sup_left : W ≤ W ⊔ U) =
      Subfunctor.lift u (le_sup_left : W ≤ W ⊔ U) :=
    (cancel_mono (W ⊔ U).ι).mp (by simp [W])
  exact (W.isPushout_free U).of_iso'
    (F.mapIso (Subfunctor.preimageIsoRangeInf u U)) (F.mapIso (asIso (Subfunctor.toRange u)))
    (Iso.refl _) (Iso.refl _)
    (by simpa only [F, Functor.mapIso_hom, asIso_hom, Functor.whiskeringRight_obj_map,
      Functor.whiskerRight_comp] using congrArg F.map htop)
    (by simpa only [F, Functor.mapIso_hom, Iso.refl_hom, Category.comp_id,
      Functor.whiskeringRight_obj_map, Functor.whiskerRight_comp] using congrArg F.map hleft)
    (by simpa only [F, Functor.mapIso_hom, asIso_hom, Iso.refl_hom, Category.comp_id,
      Functor.whiskeringRight_obj_map, Functor.whiskerRight_comp] using congrArg F.map hright)
    (by simp)

/-- The canonical excision isomorphism `ℤ[V'] / ℤ[u⁻¹ U] ≅ ℤ[range u ⊔ U] / ℤ[U]` for a
monomorphism `u : V' ⟶ V` and a subfunctor `U : Subfunctor V`. -/
noncomputable def Subfunctor.relativeFreeExcisionIso {V' V : C ⥤ Type w}
    (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free) ≅
      cokernel (Functor.whiskerRight
        (Subfunctor.homOfLe (le_sup_right : U ≤ Subfunctor.range u ⊔ U)) AddCommGrpCat.free) :=
  haveI := isIso_cokernel_map_of_isPushout (Subfunctor.isPushout_free_preimage u U)
  asIso (cokernel.map _ _ _ _ (Subfunctor.isPushout_free_preimage u U).w.symm)

@[reassoc (attr := simp)]
lemma Subfunctor.π_comp_relativeFreeExcisionIso_hom {V' V : C ⥤ Type w}
    (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    cokernel.π (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free) ≫
        (Subfunctor.relativeFreeExcisionIso u U).hom =
      Functor.whiskerRight (Subfunctor.lift u (le_sup_left : Subfunctor.range u ≤
        Subfunctor.range u ⊔ U)) AddCommGrpCat.free ≫
        cokernel.π (Functor.whiskerRight
          (Subfunctor.homOfLe (le_sup_right : U ≤ Subfunctor.range u ⊔ U)) AddCommGrpCat.free) :=
  cokernel.π_desc _ _ _

private lemma whiskerRight_lift_ι {V' V : C ⥤ Type w} (u : V' ⟶ V) (U : Subfunctor V) :
    Functor.whiskerRight (Subfunctor.lift u
        (le_sup_left : Subfunctor.range u ≤ Subfunctor.range u ⊔ U)) AddCommGrpCat.free ≫
      Functor.whiskerRight (Subfunctor.range u ⊔ U).ι AddCommGrpCat.free =
      Functor.whiskerRight u AddCommGrpCat.free := by
  rw [← Functor.whiskerRight_comp, Subfunctor.lift_ι]

/-- The composite `ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U]` vanishes. -/
@[simp high]
lemma Subfunctor.relativeFreeMap_comp_relativeFreeMap_eq_zero {V' V : C ⥤ Type w}
    (u : V' ⟶ V) (U : Subfunctor V)
    (h₁ : U.preimage u ≤ U.preimage u := le_rfl)
    (h₂ : U ≤ (Subfunctor.range u ⊔ U).preimage (𝟙 V) :=
      le_sup_right.trans (Subfunctor.range u ⊔ U).preimage_id.ge) :
    Subfunctor.relativeFreeMap u h₁ ≫
      Subfunctor.relativeFreeMap (U' := U) (U := Subfunctor.range u ⊔ U) (𝟙 V) h₂ = 0 := by
  apply coequalizer.hom_ext
  simp only [Subfunctor.π_comp_relativeFreeMap_assoc, Subfunctor.π_comp_relativeFreeMap,
    comp_zero]
  rw [← whiskerRight_lift_ι u U]
  simp

/-- Equal subfunctors `U₁ = U₂` of `V` induce an isomorphism `ℤ[V] / ℤ[U₁] ≅ ℤ[V] / ℤ[U₂]`. -/
noncomputable def Subfunctor.relativeFreeIsoOfEq {V : C ⥤ Type w} {U₁ U₂ : Subfunctor V}
    (h : U₁ = U₂) :
    cokernel (Functor.whiskerRight U₁.ι AddCommGrpCat.free) ≅
      cokernel (Functor.whiskerRight U₂.ι AddCommGrpCat.free) where
  hom := Subfunctor.relativeFreeMap (𝟙 V) (h.le.trans U₂.preimage_id.ge)
  inv := Subfunctor.relativeFreeMap (𝟙 V) (h.ge.trans U₁.preimage_id.ge)
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The forward morphism of `Subfunctor.relativeFreeIsoOfEq h` is `relativeFreeMap (𝟙 V)`. -/
@[simp]
theorem Subfunctor.relativeFreeIsoOfEq_hom {V : C ⥤ Type w} {U₁ U₂ : Subfunctor V} (h : U₁ = U₂) :
    (Subfunctor.relativeFreeIsoOfEq h).hom =
      Subfunctor.relativeFreeMap (𝟙 V) (h.le.trans U₂.preimage_id.ge) :=
  (rfl)

/-- The inverse morphism of `Subfunctor.relativeFreeIsoOfEq h` is `relativeFreeMap (𝟙 V)`. -/
@[simp]
theorem Subfunctor.relativeFreeIsoOfEq_inv {V : C ⥤ Type w} {U₁ U₂ : Subfunctor V} (h : U₁ = U₂) :
    (Subfunctor.relativeFreeIsoOfEq h).inv =
      Subfunctor.relativeFreeMap (𝟙 V) (h.ge.trans U₁.preimage_id.ge) :=
  (rfl)

/-- Composing the cokernel projection with `(Subfunctor.relativeFreeIsoOfEq h).hom` yields the
cokernel projection for `U₂`. -/
@[reassoc (attr := simp)]
theorem Subfunctor.π_comp_relativeFreeIsoOfEq_hom {V : C ⥤ Type w} {U₁ U₂ : Subfunctor V}
    (h : U₁ = U₂) :
    cokernel.π (Functor.whiskerRight U₁.ι AddCommGrpCat.free) ≫
        (Subfunctor.relativeFreeIsoOfEq h).hom =
      cokernel.π (Functor.whiskerRight U₂.ι AddCommGrpCat.free) := by
  simp [Subfunctor.relativeFreeIsoOfEq]

/-- Composing the cokernel projection with `(Subfunctor.relativeFreeIsoOfEq h).inv` yields the
cokernel projection for `U₁`. -/
@[reassoc (attr := simp)]
theorem Subfunctor.π_comp_relativeFreeIsoOfEq_inv {V : C ⥤ Type w} {U₁ U₂ : Subfunctor V}
    (h : U₁ = U₂) :
    cokernel.π (Functor.whiskerRight U₂.ι AddCommGrpCat.free) ≫
        (Subfunctor.relativeFreeIsoOfEq h).inv =
      cokernel.π (Functor.whiskerRight U₁.ι AddCommGrpCat.free) := by
  simp [Subfunctor.relativeFreeIsoOfEq]

/-- For a monomorphism `u : V' ⟶ V` and a subfunctor `U : Subfunctor V`, the sequence of triples
`0 ⟶ ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U] ⟶ 0` is short exact. -/
theorem Subfunctor.shortExact_mk_relativeFreeMap {V' V : C ⥤ Type w}
    (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    (ShortComplex.mk
      (Subfunctor.relativeFreeMap u (le_rfl : U.preimage u ≤ U.preimage u))
      (Subfunctor.relativeFreeMap (U' := U) (U := Subfunctor.range u ⊔ U) (𝟙 V)
        (le_sup_right.trans (Subfunctor.range u ⊔ U).preimage_id.ge))
      (Subfunctor.relativeFreeMap_comp_relativeFreeMap_eq_zero u U)).ShortExact := by
  let W : Subfunctor V := Subfunctor.range u
  let a := Functor.whiskerRight (Subfunctor.homOfLe (le_sup_right : U ≤ W ⊔ U)) AddCommGrpCat.free
  let b := Functor.whiskerRight (W ⊔ U).ι AddCommGrpCat.free
  have hab : a ≫ b = Functor.whiskerRight U.ι AddCommGrpCat.free := by
    rw [← Functor.whiskerRight_comp, Subfunctor.homOfLe_ι]
  let e₂ : cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) ≅ cokernel (a ≫ b) :=
    cokernel.mapIso _ _ (Iso.refl _) (Iso.refl _) (by simp [hab])
  have h2 : cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free) ≫ e₂.hom =
      cokernel.π (a ≫ b) := by simp [e₂]
  refine ShortComplex.shortExact_of_iso (Iso.symm ?_) (TauCeti.cokernelCompSequence_shortExact a b)
  refine ShortComplex.isoMk (Subfunctor.relativeFreeExcisionIso u U) e₂ (Iso.refl _) ?_ ?_
  · refine (cancel_epi (cokernel.π (Functor.whiskerRight (U.preimage u).ι
      AddCommGrpCat.free))).mp ?_
    rw [TauCeti.cokernelCompSequence_f, Subfunctor.π_comp_relativeFreeExcisionIso_hom_assoc,
      cokernel.π_desc]
    simp [h2, b, W, reassoc_of% (whiskerRight_lift_ι u U)]
  · refine (cancel_epi (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).mp ?_
    rw [TauCeti.cokernelCompSequence_g, reassoc_of% h2, cokernel.π_desc]
    simp [b, W]

end CategoryTheory
