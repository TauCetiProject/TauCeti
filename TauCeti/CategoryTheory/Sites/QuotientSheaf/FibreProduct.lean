/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.EpiMono
public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Map
public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Represented

/-!
# Fibre products of quotient sheaves from compatible presentations

Let `J` be a subcanonical Grothendieck topology on a category `C`. Let `Rᵢ ⇉ Uᵢ` (`i = 1, 2`) and
`S ⇉ V` be equivalence relations, and let `aᵢ : Uᵢ ⟶ V`, `rᵢ : Rᵢ ⟶ S` induce morphisms
`Uᵢ/Rᵢ ⟶ V/S` of quotient sheaves. Assume that the atlases are compatible: each map
`h_{Uᵢ} ⟶ (Uᵢ/Rᵢ) ×_{V/S} h_V` is an epimorphism. Then `U₁ ×_V U₂` is an atlas of the fibre
product `(U₁/R₁) ×_{V/S} (U₂/R₂)`, and the relation is `R₁ ×_S R₂`.

## Main definitions

* `TauCeti.CategoryTheory.quotientSheaf.toPullbackMap`: the map
  `h_{U₁ ×_V U₂} ⟶ (U₁/R₁) ×_{V/S} (U₂/R₂)`.
* `TauCeti.CategoryTheory.quotientSheaf.pullbackMapIso`: the isomorphism
  `(U₁ ×_V U₂)/(R₁ ×_S R₂) ≅ (U₁/R₁) ×_{V/S} (U₂/R₂)`.

## Main results

* `TauCeti.CategoryTheory.quotientSheaf.epi_toPullbackMap`: `toPullbackMap` is an epimorphism if
  the atlases are compatible.
* `TauCeti.CategoryTheory.quotientSheaf.isKernelPair_toPullbackMap`: its kernel pair is
  `h_{R₁ ×_S R₂}`.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343 (2017), Proposition 11.4 (fibre
  products of diamonds are obtained from compatible presentations).
-/

public section

open CategoryTheory Limits

namespace TauCeti.CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [J.Subcanonical]
  [HasSheafify J (Type (max v w))] {S V R₁ U₁ R₂ U₂ W R' : C} {sV tV : S ⟶ V}
  {s₁ t₁ : R₁ ⟶ U₁} {s₂ t₂ : R₂ ⟶ U₂} {a₁ : U₁ ⟶ V} {a₂ : U₂ ⟶ V} {r₁ : R₁ ⟶ S}
  {r₂ : R₂ ⟶ S} {u₁ : W ⟶ U₁} {u₂ : W ⟶ U₂} {s' t' : R' ⟶ W} {ρ₁ : R' ⟶ R₁} {ρ₂ : R' ⟶ R₂}
  (hs₁ : r₁ ≫ sV = s₁ ≫ a₁) (ht₁ : r₁ ≫ tV = t₁ ≫ a₁) (hs₂ : r₂ ≫ sV = s₂ ≫ a₂)
  (ht₂ : r₂ ≫ tV = t₂ ≫ a₂)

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

/-- If `W = U₁ ×_V U₂` and both atlases are compatible, then
`h_W ⟶ (U₁/R₁) ×_{V/S} (U₂/R₂)` is an epimorphism. -/
theorem quotientSheaf.epi_toPullbackMap (hW : IsPullback u₁ u₂ a₁ a₂)
    [Epi (pullback.lift (f := quotientSheaf.map.{w} J a₁ r₁ hs₁ ht₁) (quotientSheaf.π J s₁ t₁)
      (J.uliftYoneda.{w}.map a₁) (quotientSheaf.π_map a₁ r₁ hs₁ ht₁))]
    [Epi (pullback.lift (f := quotientSheaf.map.{w} J a₂ r₂ hs₂ ht₂) (quotientSheaf.π J s₂ t₂)
      (J.uliftYoneda.{w}.map a₂) (quotientSheaf.π_map a₂ r₂ hs₂ ht₂))] :
    Epi (quotientSheaf.toPullbackMap J hs₁ ht₁ hs₂ ht₂ hW.w) := by
  let m₁ := quotientSheaf.map.{w} J a₁ r₁ hs₁ ht₁
  let m₂ := quotientSheaf.map.{w} J a₂ r₂ hs₂ ht₂
  let p₁ := pullback.lift (f := m₁) _ _ (quotientSheaf.π_map a₁ r₁ hs₁ ht₁)
  let p₂ := pullback.lift (f := m₂) _ _ (quotientSheaf.π_map a₂ r₂ hs₂ ht₂)
  have bc : ∀ {X Y Z : Sheaf J (Type (max v w))} (f : X ⟶ Z) (g : Y ⟶ Z) [Epi g],
      Epi (pullback.fst f g) := fun f g _ ↦
    MorphismProperty.pullback_fst (P := MorphismProperty.epimorphisms _) f g
      (MorphismProperty.epimorphisms.infer_property g)
  have : Epi (quotientSheaf.π.{w} J sV tV) := quotientSheaf.epi_π
  have : Epi p₁ := by dsimp only [p₁, m₁]; infer_instance
  have : Epi p₂ := by dsimp only [p₂, m₂]; infer_instance
  -- Cover the fibre product by `G`, on which the image in `V/S` lifts to `h_V`.
  let G := pullback (pullback.fst m₁ m₂ ≫ m₁) (quotientSheaf.π.{w} J sV tV)
  let gF : G ⟶ pullback m₁ m₂ := pullback.fst _ _
  let gV : G ⟶ J.uliftYoneda.{w}.obj V := pullback.snd _ _
  let e₁ : G ⟶ pullback m₁ (quotientSheaf.π J sV tV) :=
    pullback.lift (gF ≫ pullback.fst _ _) gV
      (by rw [Category.assoc]; exact pullback.condition)
  let e₂ : G ⟶ pullback m₂ (quotientSheaf.π J sV tV) :=
    pullback.lift (gF ≫ pullback.snd _ _) gV
      (by rw [Category.assoc, ← pullback.condition (f := m₁)]; exact pullback.condition)
  let c₁ : pullback e₁ p₁ ⟶ G := pullback.fst _ _
  let c₂ : pullback e₂ p₂ ⟶ G := pullback.fst _ _
  let k₁ : pullback c₁ c₂ ⟶ J.uliftYoneda.{w}.obj U₁ := pullback.fst _ _ ≫ pullback.snd _ _
  let k₂ : pullback c₁ c₂ ⟶ J.uliftYoneda.{w}.obj U₂ := pullback.snd _ _ ≫ pullback.snd _ _
  have h₁ : k₁ ≫ p₁ = (pullback.fst c₁ c₂ ≫ c₁) ≫ e₁ :=
    (Category.assoc _ _ _).trans <|
      (congrArg (pullback.fst c₁ c₂ ≫ ·) pullback.condition.symm).trans (Category.assoc _ _ _).symm
  have h₂ : k₂ ≫ p₂ = (pullback.fst c₁ c₂ ≫ c₁) ≫ e₂ :=
    (Category.assoc _ _ _).trans <|
      (congrArg (pullback.snd c₁ c₂ ≫ ·) pullback.condition.symm).trans <|
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e₂) pullback.condition.symm)
  have ha : k₁ ≫ J.uliftYoneda.{w}.map a₁ = k₂ ≫ J.uliftYoneda.{w}.map a₂ := by
    have q₁ := h₁ =≫ pullback.snd _ _
    have q₂ := h₂ =≫ pullback.snd _ _
    simp only [p₁, p₂, e₁, e₂, Category.assoc, pullback.lift_snd] at q₁ q₂
    exact q₁.trans q₂.symm
  have : Epi gF := bc _ _
  have : Epi c₁ := bc _ _
  have : Epi c₂ := bc _ _
  have : Epi (pullback.fst c₁ c₂) := bc _ _
  refine epi_of_epi_fac (f := (hW.map J.uliftYoneda.{w}).lift k₁ k₂ ha)
    (h := (pullback.fst c₁ c₂ ≫ c₁) ≫ gF) (pullback.hom_ext ?_ ?_)
  · have q := h₁ =≫ pullback.fst _ _
    simp only [p₁, e₁, Category.assoc, pullback.lift_fst] at q
    simpa only [Category.assoc, quotientSheaf.toPullbackMap_fst, IsPullback.lift_fst_assoc] using q
  · have q := h₂ =≫ pullback.fst _ _
    simp only [p₂, e₂, Category.assoc, pullback.lift_fst] at q
    simpa only [Category.assoc, quotientSheaf.toPullbackMap_snd, IsPullback.lift_snd_assoc] using q

/-- **The relation of the fibre product.** If `W = U₁ ×_V U₂` and `R' = R₁ ×_S R₂`, with the pair
`t' s'` over `(t₁, t₂)` and `(s₁, s₂)`, then `h_{R'} ⇉ h_W` is the kernel pair of
`quotientSheaf.toPullbackMap`. -/
theorem quotientSheaf.isKernelPair_toPullbackMap [IsEquivalenceRelation t₁ s₁]
    [IsEquivalenceRelation t₂ s₂] [IsEquivalenceRelation tV sV] (hW : IsPullback u₁ u₂ a₁ a₂)
    (hR' : IsPullback ρ₁ ρ₂ r₁ r₂) (ht'₁ : t' ≫ u₁ = ρ₁ ≫ t₁) (ht'₂ : t' ≫ u₂ = ρ₂ ≫ t₂)
    (hs'₁ : s' ≫ u₁ = ρ₁ ≫ s₁) (hs'₂ : s' ≫ u₂ = ρ₂ ≫ s₂) :
    IsKernelPair (quotientSheaf.toPullbackMap J hs₁ ht₁ hs₂ ht₂ hW.w)
      (J.uliftYoneda.{w}.map t') (J.uliftYoneda.{w}.map s') := by
  have k₁ := quotientSheaf.kernelPair.{w} (J := J) ‹IsEquivalenceRelation t₁ s₁›
  have k₂ := quotientSheaf.kernelPair.{w} (J := J) ‹IsEquivalenceRelation t₂ s₂›
  have kV := quotientSheaf.kernelPair.{w} (J := J) ‹IsEquivalenceRelation tV sV›
  have hW' := hW.map J.uliftYoneda.{w}
  have hR := hR'.map J.uliftYoneda.{w}
  refine IsPullback.mk' (pullback.hom_ext ?_ ?_) (fun X m m' ht hs ↦ ?_) (fun X x y h ↦ ?_)
  · simp only [Category.assoc, quotientSheaf.toPullbackMap_fst, ← Functor.map_comp_assoc, ht'₁,
      hs'₁]
    simp only [Functor.map_comp, Category.assoc, quotientSheaf.condition]
  · simp only [Category.assoc, quotientSheaf.toPullbackMap_snd, ← Functor.map_comp_assoc, ht'₂,
      hs'₂]
    simp only [Functor.map_comp, Category.assoc, quotientSheaf.condition]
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
      refine kV.hom_ext ?_ ?_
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

/-- **Fibre products from compatible presentations.** For compatible atlases, the quotient sheaf
of `R₁ ×_S R₂` on `U₁ ×_V U₂` is `(U₁/R₁) ×_{V/S} (U₂/R₂)`. -/
noncomputable def quotientSheaf.pullbackMapIso [IsEquivalenceRelation t₁ s₁]
    [IsEquivalenceRelation t₂ s₂] [IsEquivalenceRelation tV sV] (hW : IsPullback u₁ u₂ a₁ a₂)
    (hR' : IsPullback ρ₁ ρ₂ r₁ r₂) (ht'₁ : t' ≫ u₁ = ρ₁ ≫ t₁) (ht'₂ : t' ≫ u₂ = ρ₂ ≫ t₂)
    (hs'₁ : s' ≫ u₁ = ρ₁ ≫ s₁) (hs'₂ : s' ≫ u₂ = ρ₂ ≫ s₂)
    [Epi (pullback.lift (f := quotientSheaf.map.{w} J a₁ r₁ hs₁ ht₁) (quotientSheaf.π J s₁ t₁)
      (J.uliftYoneda.{w}.map a₁) (quotientSheaf.π_map a₁ r₁ hs₁ ht₁))]
    [Epi (pullback.lift (f := quotientSheaf.map.{w} J a₂ r₂ hs₂ ht₂) (quotientSheaf.π J s₂ t₂)
      (J.uliftYoneda.{w}.map a₂) (quotientSheaf.π_map a₂ r₂ hs₂ ht₂))] :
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
theorem quotientSheaf.π_pullbackMapIso_hom [IsEquivalenceRelation t₁ s₁]
    [IsEquivalenceRelation t₂ s₂] [IsEquivalenceRelation tV sV] (hW : IsPullback u₁ u₂ a₁ a₂)
    (hR' : IsPullback ρ₁ ρ₂ r₁ r₂) (ht'₁ : t' ≫ u₁ = ρ₁ ≫ t₁) (ht'₂ : t' ≫ u₂ = ρ₂ ≫ t₂)
    (hs'₁ : s' ≫ u₁ = ρ₁ ≫ s₁) (hs'₂ : s' ≫ u₂ = ρ₂ ≫ s₂)
    [Epi (pullback.lift (f := quotientSheaf.map.{w} J a₁ r₁ hs₁ ht₁) (quotientSheaf.π J s₁ t₁)
      (J.uliftYoneda.{w}.map a₁) (quotientSheaf.π_map a₁ r₁ hs₁ ht₁))]
    [Epi (pullback.lift (f := quotientSheaf.map.{w} J a₂ r₂ hs₂ ht₂) (quotientSheaf.π J s₂ t₂)
      (J.uliftYoneda.{w}.map a₂) (quotientSheaf.π_map a₂ r₂ hs₂ ht₂))] :
    quotientSheaf.π J s' t' ≫
        (quotientSheaf.pullbackMapIso J hs₁ ht₁ hs₂ ht₂ hW hR' ht'₁ ht'₂ hs'₁ hs'₂).hom =
      quotientSheaf.toPullbackMap J hs₁ ht₁ hs₂ ht₂ hW.w :=
  quotientSheaf.π_desc _ _

end TauCeti.CategoryTheory
