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
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Relative free abelian functors, algebraic excision, and exact sequences of triples

For a functor `V : C ⥤ Type w` and a subfunctor `U : Subfunctor V`, the relative free abelian
functor `ℤ[V] / ℤ[U]` is `cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)`. A morphism
`u : V' ⟶ V` carrying `U' : Subfunctor V'` into `U` induces a morphism
`Subfunctor.relativeFreeMap u h : ℤ[V'] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]`.

## Main results

* `CategoryTheory.Subfunctor.relativeFreeMap`, `CategoryTheory.Subfunctor.π_comp_relativeFreeMap`,
  `CategoryTheory.Subfunctor.relativeFreeMap_id`, `CategoryTheory.Subfunctor.relativeFreeMap_comp`:
  functoriality of `ℤ[V] / ℤ[U]` for maps of pairs `(V', U') ⟶ (V, U)`.
* `CategoryTheory.Subfunctor.relativeFreeExcisionIso`,
  `CategoryTheory.Subfunctor.π_comp_relativeFreeExcisionIso_hom`: for a monomorphism `u : V' ⟶ V`
  and `U : Subfunctor V`, the canonical excision isomorphism
  `ℤ[V'] / ℤ[u⁻¹ U] ≅ ℤ[range u ⊔ U] / ℤ[U]`.
* `CategoryTheory.Subfunctor.relativeFreeTripleShortComplex`,
  `CategoryTheory.Subfunctor.shortExact_relativeFreeTripleShortComplex`: for a monomorphism
  `u : V' ⟶ V` and `U : Subfunctor V`, the sequence
  `0 ⟶ ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U] ⟶ 0` is short exact.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/Etale/RelativeChains.lean` (`New.Variety.relFreeAb.map`,
`New.Variety.relFreeAb.shortExact_triple`), generalized to arbitrary universes `w, v, u` and
factored through `IsPushout.of_iso` and `isIso_cokernel_map_of_isPushout`.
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
  cokernel.desc _ (Functor.whiskerRight u AddCommGrpCat.free ≫ cokernel.π _) (by
    have hfac : U'.ι ≫ u = Subfunctor.homOfLe h ≫ U.fromPreimage u ≫ U.ι := by
      rw [Subfunctor.fromPreimage_ι, Subfunctor.homOfLe_ι_assoc]
    rw [← Functor.whiskerRight_comp_assoc, hfac, Functor.whiskerRight_comp_assoc,
      Functor.whiskerRight_comp_assoc, cokernel.condition, comp_zero, comp_zero])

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
      Subfunctor.relativeFreeMap (v ≫ u) (by
        rw [Subfunctor.preimage_comp]; exact fun c x hx ↦ h₂ c (h₁ c hx)) := by
  apply coequalizer.hom_ext; simp [Functor.whiskerRight_comp]

/-- The canonical excision isomorphism `ℤ[V'] / ℤ[u⁻¹ U] ≅ ℤ[range u ⊔ U] / ℤ[U]` for a
monomorphism `u : V' ⟶ V` and a subfunctor `U : Subfunctor V`. -/
noncomputable def Subfunctor.relativeFreeExcisionIso {V' V : C ⥤ Type w}
    (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free) ≅
      cokernel (Functor.whiskerRight
        (Subfunctor.homOfLe (le_sup_right : U ≤ Subfunctor.range u ⊔ U)) AddCommGrpCat.free) := by
  let W : Subfunctor V := Subfunctor.range u
  haveI : IsIso (Subfunctor.toRange u) := inferInstance
  let F := (Functor.whiskeringRight C (Type w) AddCommGrpCat.{w}).obj AddCommGrpCat.free
  let eTL := F.mapIso (Subfunctor.preimageIsoRangeInf u U)
  let eTR := F.mapIso (asIso (Subfunctor.toRange u))
  have hsq : IsPushout
      (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)
      (Functor.whiskerRight (U.fromPreimage u) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.lift u (le_sup_left : W ≤ W ⊔ U)) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.homOfLe (le_sup_right : U ≤ W ⊔ U)) AddCommGrpCat.free) :=
    (W.isPushout_free U).of_iso eTL.symm eTR.symm (Iso.refl _) (Iso.refl _)
      (by
        simp only [eTL, eTR, F, Iso.symm_hom, Functor.mapIso_inv, asIso_inv,
          Functor.whiskeringRight_obj_map, ← Functor.whiskerRight_comp]
        congr 1
        rw [Iso.eq_inv_comp, Subfunctor.preimageIsoRangeInf_hom_comp_left_assoc,
          IsIso.hom_inv_id, Category.comp_id])
      (by
        simp only [eTL, F, Iso.symm_hom, Functor.mapIso_inv, Iso.refl_hom, Category.comp_id,
          Functor.whiskeringRight_obj_map, ← Functor.whiskerRight_comp]
        congr 1
        rw [Iso.eq_inv_comp, Subfunctor.preimageIsoRangeInf_hom_comp_right])
      (by
        simp only [eTR, F, Iso.symm_hom, Functor.mapIso_inv, asIso_inv, Iso.refl_hom,
          Category.comp_id, Functor.whiskeringRight_obj_map, ← Functor.whiskerRight_comp]
        congr 1
        rw [IsIso.eq_inv_comp]
        exact (cancel_mono (W ⊔ U).ι).mp (by
          rw [Category.assoc, Subfunctor.homOfLe_ι, Subfunctor.toRange_ι, Subfunctor.lift_ι]))
      (by simp)
  haveI := isIso_cokernel_map_of_isPushout hsq
  exact asIso (cokernel.map _ _ _ _ hsq.w.symm)

@[reassoc (attr := simp)]
lemma Subfunctor.π_comp_relativeFreeExcisionIso_hom {V' V : C ⥤ Type w}
    (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    cokernel.π (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free) ≫
        (Subfunctor.relativeFreeExcisionIso u U).hom =
      Functor.whiskerRight (Subfunctor.lift u (le_sup_left : Subfunctor.range u ≤
        Subfunctor.range u ⊔ U)) AddCommGrpCat.free ≫
        cokernel.π (Functor.whiskerRight
          (Subfunctor.homOfLe (le_sup_right : U ≤ Subfunctor.range u ⊔ U)) AddCommGrpCat.free) := by
  simp [Subfunctor.relativeFreeExcisionIso]

/-- The short complex `ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U]` associated to
`u : V' ⟶ V` and `U : Subfunctor V`. -/
noncomputable def Subfunctor.relativeFreeTripleShortComplex {V' V : C ⥤ Type w}
    (u : V' ⟶ V) (U : Subfunctor V) :
    ShortComplex (C ⥤ AddCommGrpCat.{w}) :=
  ShortComplex.mk
    (Subfunctor.relativeFreeMap u (le_rfl : U.preimage u ≤ U.preimage u))
    (Subfunctor.relativeFreeMap (U' := U) (U := Subfunctor.range u ⊔ U) (𝟙 V)
      (by rw [Subfunctor.preimage_id]; exact le_sup_right))
    (by
      apply coequalizer.hom_ext
      have hfac : Functor.whiskerRight u AddCommGrpCat.free =
          Functor.whiskerRight (Subfunctor.lift u
            (le_sup_left : Subfunctor.range u ≤ Subfunctor.range u ⊔ U)) AddCommGrpCat.free ≫
          Functor.whiskerRight (Subfunctor.range u ⊔ U).ι AddCommGrpCat.free := by
        rw [← Functor.whiskerRight_comp, Subfunctor.lift_ι]
      rw [Subfunctor.π_comp_relativeFreeMap_assoc, Subfunctor.π_comp_relativeFreeMap,
        comp_zero, ← Functor.whiskerRight_comp_assoc, Category.comp_id, hfac, Category.assoc,
        cokernel.condition, comp_zero])

@[simp]
lemma Subfunctor.relativeFreeTripleShortComplex_X₁ {V' V : C ⥤ Type w}
    (u : V' ⟶ V) (U : Subfunctor V) :
    (Subfunctor.relativeFreeTripleShortComplex u U).X₁ =
      cokernel (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free) :=
  (rfl)

@[simp]
lemma Subfunctor.relativeFreeTripleShortComplex_X₂ {V' V : C ⥤ Type w}
    (u : V' ⟶ V) (U : Subfunctor V) :
    (Subfunctor.relativeFreeTripleShortComplex u U).X₂ =
      cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  (rfl)

@[simp]
lemma Subfunctor.relativeFreeTripleShortComplex_X₃ {V' V : C ⥤ Type w}
    (u : V' ⟶ V) (U : Subfunctor V) :
    (Subfunctor.relativeFreeTripleShortComplex u U).X₃ =
      cokernel (Functor.whiskerRight (Subfunctor.range u ⊔ U).ι AddCommGrpCat.free) :=
  (rfl)

@[simp]
lemma Subfunctor.relativeFreeTripleShortComplex_f {V' V : C ⥤ Type w}
    (u : V' ⟶ V) (U : Subfunctor V) :
    (Subfunctor.relativeFreeTripleShortComplex u U).f =
      eqToHom (Subfunctor.relativeFreeTripleShortComplex_X₁ u U) ≫
        Subfunctor.relativeFreeMap u (le_rfl : U.preimage u ≤ U.preimage u) ≫
        eqToHom (Subfunctor.relativeFreeTripleShortComplex_X₂ u U).symm := by
  exact (Category.id_comp _).symm.trans (Category.comp_id _).symm

@[simp]
lemma Subfunctor.relativeFreeTripleShortComplex_g {V' V : C ⥤ Type w}
    (u : V' ⟶ V) (U : Subfunctor V) :
    (Subfunctor.relativeFreeTripleShortComplex u U).g =
      eqToHom (Subfunctor.relativeFreeTripleShortComplex_X₂ u U) ≫
        Subfunctor.relativeFreeMap (U' := U) (U := Subfunctor.range u ⊔ U) (𝟙 V)
          (by rw [Subfunctor.preimage_id]; exact le_sup_right) ≫
        eqToHom (Subfunctor.relativeFreeTripleShortComplex_X₃ u U).symm := by
  exact (Category.id_comp _).symm.trans (Category.comp_id _).symm

/-- For a monomorphism `u : V' ⟶ V` and a subfunctor `U : Subfunctor V`, the sequence of triples
`0 ⟶ ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U] ⟶ 0` is short exact. -/
theorem Subfunctor.shortExact_relativeFreeTripleShortComplex {V' V : C ⥤ Type w}
    (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    (Subfunctor.relativeFreeTripleShortComplex u U).ShortExact := by
  let W : Subfunctor V := Subfunctor.range u
  let a := Functor.whiskerRight (Subfunctor.homOfLe (le_sup_right : U ≤ W ⊔ U)) AddCommGrpCat.free
  let b := Functor.whiskerRight (W ⊔ U).ι AddCommGrpCat.free
  have hab : a ≫ b = Functor.whiskerRight U.ι AddCommGrpCat.free := by
    rw [← Functor.whiskerRight_comp, Subfunctor.homOfLe_ι]
  let e₂ : cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) ≅ cokernel (a ≫ b) :=
    cokernel.mapIso _ _ (Iso.refl _) (Iso.refl _) (by simp [hab])
  have h2 : cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free) ≫ e₂.hom =
      cokernel.π (a ≫ b) := by simp [e₂]
  let e : Subfunctor.relativeFreeTripleShortComplex u U ≅ TauCeti.cokernelCompSequence a b :=
    ShortComplex.isoMk (Subfunctor.relativeFreeExcisionIso u U) e₂ (Iso.refl _)
      (by
        dsimp [Subfunctor.relativeFreeTripleShortComplex]
        refine (cancel_epi (cokernel.π (Functor.whiskerRight (U.preimage u).ι
          AddCommGrpCat.free))).mp ?_
        rw [Subfunctor.π_comp_relativeFreeExcisionIso_hom_assoc,
          Subfunctor.π_comp_relativeFreeMap_assoc, h2, cokernel.π_desc,
          ← Functor.whiskerRight_comp_assoc, Subfunctor.lift_ι])
      (by
        dsimp [Subfunctor.relativeFreeTripleShortComplex]
        refine (cancel_epi (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).mp ?_
        rw [reassoc_of% h2, cokernel.π_desc, Category.comp_id, Subfunctor.π_comp_relativeFreeMap]
        simp [b, W])
  exact ShortComplex.shortExact_of_iso e.symm (TauCeti.cokernelCompSequence_shortExact a b)

end CategoryTheory
