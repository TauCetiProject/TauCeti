/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.CategoryTheory.Sites.Canonical
public import TauCeti.CategoryTheory.Sites.EpiMono
public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Map
public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Represented

/-!
# Fibre products of quotient sheaves from compatible presentations

Let `J` be a subcanonical Grothendieck topology on a category `C`. Let `Rᵢ ⇉ Uᵢ` (`i = 1, 2`) be
equivalence relations, let `S ⇉ V` be a jointly monic pair, and let `aᵢ : Uᵢ ⟶ V`, `rᵢ : Rᵢ ⟶ S`
induce morphisms `Uᵢ/Rᵢ ⟶ V/S` of quotient sheaves. Assume that the atlas `U₂` is compatible with
`V`: the map `h_{U₂} ⟶ (U₂/R₂) ×_{V/S} h_V` is an epimorphism. Then `U₁ ×_V U₂` is an atlas of the
fibre product `(U₁/R₁) ×_{V/S} (U₂/R₂)`, and the relation is `R₁ ×_S R₂`.

## Main definitions

* `TauCeti.CategoryTheory.quotientSheaf.toPullbackMap`: the map
  `h_{U₁ ×_V U₂} ⟶ (U₁/R₁) ×_{V/S} (U₂/R₂)`.
* `TauCeti.CategoryTheory.quotientSheaf.pullbackMapIso`: the isomorphism
  `(U₁ ×_V U₂)/(R₁ ×_S R₂) ≅ (U₁/R₁) ×_{V/S} (U₂/R₂)`.

## Main results

* `TauCeti.CategoryTheory.quotientSheaf.epi_toPullbackMap`: `toPullbackMap` is an epimorphism if
  the atlas `U₂` is compatible with `V`.
* `TauCeti.CategoryTheory.quotientSheaf.isKernelPair_toPullbackMap`: its kernel pair is
  `h_{R₁ ×_S R₂}`.
* `TauCeti.CategoryTheory.quotientSheaf.pullbackMapIso_hom_fst`,
  `TauCeti.CategoryTheory.quotientSheaf.pullbackMapIso_hom_snd`: the isomorphism carries the
  projections of the fibre product to the maps of quotient sheaves that the projections of
  `U₁ ×_V U₂` induce.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343 (2017), Proposition 11.4 (fibre
  products of diamonds are obtained from compatible presentations).
-/

public section

open CategoryTheory Limits

namespace TauCeti.CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [J.Subcanonical]
  {S V R₁ U₁ R₂ U₂ W R' : C} {sV tV : S ⟶ V}
  {s₁ t₁ : R₁ ⟶ U₁} {s₂ t₂ : R₂ ⟶ U₂} {a₁ : U₁ ⟶ V} {a₂ : U₂ ⟶ V} {r₁ : R₁ ⟶ S}
  {r₂ : R₂ ⟶ S} {u₁ : W ⟶ U₁} {u₂ : W ⟶ U₂} {s' t' : R' ⟶ W} {ρ₁ : R' ⟶ R₁} {ρ₂ : R' ⟶ R₂}
  (hs₁ : r₁ ≫ sV = s₁ ≫ a₁) (ht₁ : r₁ ≫ tV = t₁ ≫ a₁) (hs₂ : r₂ ≫ sV = s₂ ≫ a₂)
  (ht₂ : r₂ ≫ tV = t₂ ≫ a₂)

section ToPullbackMap

variable [HasWeakSheafify J (Type (max v w))]

/-- The map `h_W ⟶ (U₁/R₁) ×_{V/S} (U₂/R₂)` with components `h uᵢ ≫ π`, for a commutative square
`u₁ ≫ a₁ = u₂ ≫ a₂`. -/
noncomputable def quotientSheaf.toPullbackMap (w : u₁ ≫ a₁ = u₂ ≫ a₂) :
    J.uliftYoneda.{w}.obj W ⟶
      pullback (quotientSheaf.map J a₁ r₁ hs₁ ht₁) (quotientSheaf.map J a₂ r₂ hs₂ ht₂) :=
  pullback.lift (J.uliftYoneda.{w}.map u₁ ≫ quotientSheaf.π J s₁ t₁)
    (J.uliftYoneda.{w}.map u₂ ≫ quotientSheaf.π J s₂ t₂) (by
      rw [Category.assoc, Category.assoc, quotientSheaf.π_map, quotientSheaf.π_map,
        ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, w])

/-- The first component of `quotientSheaf.toPullbackMap` is `h u₁ ≫ π`. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.toPullbackMap_fst (w : u₁ ≫ a₁ = u₂ ≫ a₂) :
    quotientSheaf.toPullbackMap J hs₁ ht₁ hs₂ ht₂ w ≫ pullback.fst _ _ =
      J.uliftYoneda.{w}.map u₁ ≫ quotientSheaf.π J s₁ t₁ :=
  pullback.lift_fst _ _ _

/-- The second component of `quotientSheaf.toPullbackMap` is `h u₂ ≫ π`. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.toPullbackMap_snd (w : u₁ ≫ a₁ = u₂ ≫ a₂) :
    quotientSheaf.toPullbackMap J hs₁ ht₁ hs₂ ht₂ w ≫ pullback.snd _ _ =
      J.uliftYoneda.{w}.map u₂ ≫ quotientSheaf.π J s₂ t₂ :=
  pullback.lift_snd _ _ _

end ToPullbackMap

variable [HasSheafify J (Type (max v w))]

/-- If `W = U₁ ×_V U₂` and the atlas `U₂` is compatible with `V`, that is
`h_{U₂} ⟶ (U₂/R₂) ×_{V/S} h_V` is an epimorphism, then `h_W ⟶ (U₁/R₁) ×_{V/S} (U₂/R₂)` is an
epimorphism. No condition on the atlas `U₁` is needed. -/
theorem quotientSheaf.epi_toPullbackMap (hW : IsPullback u₁ u₂ a₁ a₂)
    [Epi (pullback.lift (f := quotientSheaf.map.{w} J a₂ r₂ hs₂ ht₂) (quotientSheaf.π J s₂ t₂)
      (J.uliftYoneda.{w}.map a₂) (quotientSheaf.π_map a₂ r₂ hs₂ ht₂))] :
    Epi (quotientSheaf.toPullbackMap J hs₁ ht₁ hs₂ ht₂ hW.w) :=
  have : Epi (quotientSheaf.π.{w} J s₁ t₁) := quotientSheaf.epi_π
  MorphismProperty.pullbackLift_comp_of_isPullback (P := .epimorphisms _)
    (hW.map J.uliftYoneda.{w}) (quotientSheaf.π_map a₁ r₁ hs₁ ht₁)
    (quotientSheaf.π_map a₂ r₂ hs₂ ht₂) (.infer_property _) (.infer_property _)

/-- **The relation of the fibre product.** If `W = U₁ ×_V U₂` and `R' = R₁ ×_S R₂`, with the pair
`t' s'` over `(t₁, t₂)` and `(s₁, s₂)`, then `h_{R'} ⇉ h_W` is the kernel pair of
`quotientSheaf.toPullbackMap`. The pair `S ⇉ V` only has to be jointly monic. -/
theorem quotientSheaf.isKernelPair_toPullbackMap [IsEquivalenceRelation t₁ s₁]
    [IsEquivalenceRelation t₂ s₂] [JointlyMono₂ tV sV] (hW : IsPullback u₁ u₂ a₁ a₂)
    (hR' : IsPullback ρ₁ ρ₂ r₁ r₂) (ht'₁ : t' ≫ u₁ = ρ₁ ≫ t₁) (ht'₂ : t' ≫ u₂ = ρ₂ ≫ t₂)
    (hs'₁ : s' ≫ u₁ = ρ₁ ≫ s₁) (hs'₂ : s' ≫ u₂ = ρ₂ ≫ s₂) :
    IsKernelPair (quotientSheaf.toPullbackMap J hs₁ ht₁ hs₂ ht₂ hW.w)
      (J.uliftYoneda.{w}.map t') (J.uliftYoneda.{w}.map s') := by
  have k₁ := quotientSheaf.kernelPair.{w} (J := J) ‹IsEquivalenceRelation t₁ s₁›
  have k₂ := quotientSheaf.kernelPair.{w} (J := J) ‹IsEquivalenceRelation t₂ s₂›
  have hW' := hW.map J.uliftYoneda.{w}
  have hR := hR'.map J.uliftYoneda.{w}
  refine IsPullback.mk' (pullback.hom_ext ?_ ?_) (fun X m m' ht hs ↦ ?_) (fun X x y h ↦ ?_)
  · simp only [Category.assoc, quotientSheaf.toPullbackMap_fst, ← Functor.map_comp_assoc]
    exact quotientSheaf.uliftYoneda_map_π_eq_of_factor (J := J) ρ₁ ht'₁.symm hs'₁.symm
  · simp only [Category.assoc, quotientSheaf.toPullbackMap_snd, ← Functor.map_comp_assoc]
    exact quotientSheaf.uliftYoneda_map_π_eq_of_factor (J := J) ρ₂ ht'₂.symm hs'₂.symm
  · refine hR.hom_ext (k₁.hom_ext ?_ ?_) (k₂.hom_ext ?_ ?_)
    · simpa only [Category.assoc, ← Functor.map_comp, ht'₁] using ht =≫ J.uliftYoneda.{w}.map u₁
    · simpa only [Category.assoc, ← Functor.map_comp, hs'₁] using hs =≫ J.uliftYoneda.{w}.map u₁
    · simpa only [Category.assoc, ← Functor.map_comp, ht'₂] using ht =≫ J.uliftYoneda.{w}.map u₂
    · simpa only [Category.assoc, ← Functor.map_comp, hs'₂] using hs =≫ J.uliftYoneda.{w}.map u₂
  · have h₁ := h =≫ pullback.fst _ _
    have h₂ := h =≫ pullback.snd _ _
    simp only [Category.assoc, quotientSheaf.toPullbackMap_fst,
      quotientSheaf.toPullbackMap_snd] at h₁ h₂
    rw [← Category.assoc, ← Category.assoc] at h₁ h₂
    let l₁ := IsPullback.lift k₁ _ _ h₁
    let l₂ := IsPullback.lift k₂ _ _ h₂
    have hl : l₁ ≫ J.uliftYoneda.{w}.map r₁ = l₂ ≫ J.uliftYoneda.{w}.map r₂ := by
      refine JointlyMono₂.right_cancellation (p₁ := J.uliftYoneda.{w}.map tV)
        (p₂ := J.uliftYoneda.{w}.map sV) _ _ ?_ ?_
      · simp only [l₁, l₂, Category.assoc, ← Functor.map_comp, ht₁, ht₂]
        simp only [Functor.map_comp, IsPullback.lift_fst_assoc, Category.assoc, hW'.w]
      · simp only [l₁, l₂, Category.assoc, ← Functor.map_comp, hs₁, hs₂]
        simp only [Functor.map_comp, IsPullback.lift_snd_assoc, Category.assoc, hW'.w]
    refine ⟨hR.lift l₁ l₂ hl, hW'.hom_ext ?_ ?_, hW'.hom_ext ?_ ?_⟩
    · rw [Category.assoc, ← Functor.map_comp, ht'₁, Functor.map_comp, IsPullback.lift_fst_assoc]
      exact IsPullback.lift_fst k₁ _ _ _
    · rw [Category.assoc, ← Functor.map_comp, ht'₂, Functor.map_comp, IsPullback.lift_snd_assoc]
      exact IsPullback.lift_fst k₂ _ _ _
    · rw [Category.assoc, ← Functor.map_comp, hs'₁, Functor.map_comp, IsPullback.lift_fst_assoc]
      exact IsPullback.lift_snd k₁ _ _ _
    · rw [Category.assoc, ← Functor.map_comp, hs'₂, Functor.map_comp, IsPullback.lift_snd_assoc]
      exact IsPullback.lift_snd k₂ _ _ _

section Iso

variable [IsEquivalenceRelation t₁ s₁] [IsEquivalenceRelation t₂ s₂] [JointlyMono₂ tV sV]
  (hW : IsPullback u₁ u₂ a₁ a₂) (hR' : IsPullback ρ₁ ρ₂ r₁ r₂) (ht'₁ : t' ≫ u₁ = ρ₁ ≫ t₁)
  (ht'₂ : t' ≫ u₂ = ρ₂ ≫ t₂) (hs'₁ : s' ≫ u₁ = ρ₁ ≫ s₁) (hs'₂ : s' ≫ u₂ = ρ₂ ≫ s₂)
  [Epi (pullback.lift (f := quotientSheaf.map.{w} J a₂ r₂ hs₂ ht₂) (quotientSheaf.π J s₂ t₂)
    (J.uliftYoneda.{w}.map a₂) (quotientSheaf.π_map a₂ r₂ hs₂ ht₂))]

/-- **Fibre products from compatible presentations.** If the atlas `U₂` is compatible with `V`, the
quotient sheaf of `R₁ ×_S R₂` on `U₁ ×_V U₂` is `(U₁/R₁) ×_{V/S} (U₂/R₂)`. -/
noncomputable def quotientSheaf.pullbackMapIso :
    quotientSheaf.{w} J s' t' ≅
      pullback (quotientSheaf.map J a₁ r₁ hs₁ ht₁) (quotientSheaf.map J a₂ r₂ hs₂ ht₂) :=
  have := quotientSheaf.epi_toPullbackMap J hs₁ ht₁ hs₂ ht₂ hW
  have hk := quotientSheaf.isKernelPair_toPullbackMap J hs₁ ht₁ hs₂ ht₂ hW hR' ht'₁ ht'₂ hs'₁
    hs'₂
  have := quotientSheaf.isIso_desc_of_isKernelPair _ hk
  asIso (quotientSheaf.desc _ hk.w)

/-- The projection onto `(U₁ ×_V U₂)/(R₁ ×_S R₂)`, followed by
`quotientSheaf.pullbackMapIso`, is `quotientSheaf.toPullbackMap`. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.π_pullbackMapIso_hom :
    quotientSheaf.π J s' t' ≫
        (quotientSheaf.pullbackMapIso J hs₁ ht₁ hs₂ ht₂ hW hR' ht'₁ ht'₂ hs'₁ hs'₂).hom =
      quotientSheaf.toPullbackMap J hs₁ ht₁ hs₂ ht₂ hW.w :=
  quotientSheaf.π_desc _ _

/-- The map `quotientSheaf.toPullbackMap`, followed by the inverse of
`quotientSheaf.pullbackMapIso`, is the projection onto `(U₁ ×_V U₂)/(R₁ ×_S R₂)`. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.toPullbackMap_pullbackMapIso_inv :
    quotientSheaf.toPullbackMap J hs₁ ht₁ hs₂ ht₂ hW.w ≫
        (quotientSheaf.pullbackMapIso J hs₁ ht₁ hs₂ ht₂ hW hR' ht'₁ ht'₂ hs'₁ hs'₂).inv =
      quotientSheaf.π J s' t' :=
  (Iso.comp_inv_eq _).2
    (quotientSheaf.π_pullbackMapIso_hom J hs₁ ht₁ hs₂ ht₂ hW hR' ht'₁ ht'₂ hs'₁ hs'₂).symm

/-- Under `quotientSheaf.pullbackMapIso`, the first projection of the fibre product is the map
`(U₁ ×_V U₂)/(R₁ ×_S R₂) ⟶ U₁/R₁` induced by the first projections. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.pullbackMapIso_hom_fst :
    (quotientSheaf.pullbackMapIso J hs₁ ht₁ hs₂ ht₂ hW hR' ht'₁ ht'₂ hs'₁ hs'₂).hom ≫
        pullback.fst _ _ =
      quotientSheaf.map J u₁ ρ₁ hs'₁.symm ht'₁.symm :=
  quotientSheaf.hom_ext (by simp)

/-- Under `quotientSheaf.pullbackMapIso`, the second projection of the fibre product is the map
`(U₁ ×_V U₂)/(R₁ ×_S R₂) ⟶ U₂/R₂` induced by the second projections. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.pullbackMapIso_hom_snd :
    (quotientSheaf.pullbackMapIso J hs₁ ht₁ hs₂ ht₂ hW hR' ht'₁ ht'₂ hs'₁ hs'₂).hom ≫
        pullback.snd _ _ =
      quotientSheaf.map J u₂ ρ₂ hs'₂.symm ht'₂.symm :=
  quotientSheaf.hom_ext (by simp)

end Iso

end TauCeti.CategoryTheory
