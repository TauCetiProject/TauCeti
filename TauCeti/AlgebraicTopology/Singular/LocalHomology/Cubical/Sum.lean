/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.Topology.Separation.Basic

/-!
# Fundamental chains of a disjoint union

Let `X₁` and `X₂` be spaces containing open subsets `j₁(N₁)` and `j₂(N₂)`, their interiors, with
boundaries `∂Xᵢ = Xᵢ ∖ jᵢ(Nᵢ)`. The disjoint union `X₁ ⊔ X₂` has interior the image of
`N₁ ⊔ N₂` under `Sum.map j₁ j₂`, whose complement is `∂X₁ ⊔ ∂X₂`, and the two inclusions are
maps of pairs `(Xᵢ, ∂Xᵢ) ⟶ (X₁ ⊔ X₂, ∂X₁ ⊔ ∂X₂)` (`TopPair.sumInlMap`, `TopPair.sumInrMap`).

If classes `μᵢ` of the relative cubical homology `Hₙ(Xᵢ, ∂Xᵢ; k)` generate the local homology at
every interior point of `Xᵢ`, as fundamental classes relative to the boundary do, then so does
the sum `μ₁ + μ₂` of their images in `Hₙ(X₁ ⊔ X₂, ∂X₁ ⊔ ∂X₂; k)`
(`TauCeti.span_localHomologyRestriction_sumInlMap_add_sumInrMap_eq_top`). At a point of `X₁`, the
image of `μ₁` generates because the inclusion is an open embedding
(`TauCeti.span_homologyMap_cubicalChainComplexMap_eq_top`), and the image of `μ₂` vanishes because
the inclusion of `X₂` misses the point, so the map of pairs factors through `(X₂, X₂)`, which has
no relative homology. A chain representing `μ₁ + μ₂` is the sum of the images of chains
representing `μ₁` and `μ₂` (`TauCeti.isCubicalRepresentative_sumInlMap_add_sumInrMap`): the
fundamental chain of a disjoint union relative to its boundary is the sum of the fundamental chains
of its parts. For instance `[0, 1] ⊔ S¹` has fundamental chain the sum of the interval and a loop.

## Main definitions

* `TopPair.sumInlMap`, `TopPair.sumInrMap`: the inclusions `(Xᵢ, ∂Xᵢ) ⟶ (X₁ ⊔ X₂, ∂X₁ ⊔ ∂X₂)`.

## Main results

* `TauCeti.span_localHomologyRestriction_sumInlMap_add_sumInrMap_eq_top`: the sum of classes
  generating the local homology at the interior points of the parts generates the local homology
  at the interior points of the disjoint union.
* `TauCeti.isCubicalRepresentative_sumInlMap_add_sumInrMap`: it is represented by the sum of the
  images of representing chains of the parts.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology TopPair HomologicalComplex

universe u

variable {X₁ X₂ : TopCat.{u}} {N₁ N₂ : Type u} {j₁ : N₁ → X₁} {j₂ : N₂ → X₂}

namespace TopPair

/-- The first inclusion maps the boundary `X₁ ∖ j₁(N₁)` into the boundary of the disjoint union. -/
theorem mapsTo_inl_compl_range_sumMap :
    MapsTo (TopCat.ofHom (X := X₁) (Y := TopCat.of (X₁ ⊕ X₂)) ⟨Sum.inl, continuous_inl⟩)
      (range j₁)ᶜ (range (Sum.map j₁ j₂))ᶜ := by
  rintro x hx ⟨r | r, hr⟩
  · exact hx ⟨r, Sum.inl_injective hr⟩
  · exact Sum.inr_ne_inl hr

/-- The second inclusion maps the boundary `X₂ ∖ j₂(N₂)` into the boundary of the disjoint
union. -/
theorem mapsTo_inr_compl_range_sumMap :
    MapsTo (TopCat.ofHom (X := X₂) (Y := TopCat.of (X₁ ⊕ X₂)) ⟨Sum.inr, continuous_inr⟩)
      (range j₂)ᶜ (range (Sum.map j₁ j₂))ᶜ := by
  rintro x hx ⟨r | r, hr⟩
  · exact Sum.inl_ne_inr hr
  · exact hx ⟨r, Sum.inr_injective hr⟩

variable (j₁ j₂)

/-- The first inclusion `(X₁, X₁ ∖ j₁(N₁)) ⟶ (X₁ ⊔ X₂, X₁ ⊔ X₂ ∖ (j₁(N₁) ⊔ j₂(N₂)))` as a map of
pairs. -/
def sumInlMap :
    ofSubset (range j₁)ᶜ ⟶ ofSubset (X := TopCat.of (X₁ ⊕ X₂)) (range (Sum.map j₁ j₂))ᶜ :=
  ofSubsetMap _ mapsTo_inl_compl_range_sumMap

/-- The second inclusion `(X₂, X₂ ∖ j₂(N₂)) ⟶ (X₁ ⊔ X₂, X₁ ⊔ X₂ ∖ (j₁(N₁) ⊔ j₂(N₂)))` as a map of
pairs. -/
def sumInrMap :
    ofSubset (range j₂)ᶜ ⟶ ofSubset (X := TopCat.of (X₁ ⊕ X₂)) (range (Sum.map j₁ j₂))ᶜ :=
  ofSubsetMap _ mapsTo_inr_compl_range_sumMap

/-- The map of ambient spaces of `TopPair.sumInlMap` is the first inclusion. -/
@[simp]
theorem sumInlMap_fst :
    Hom.fst (sumInlMap j₁ j₂) = TopCat.ofHom (X := X₁) (Y := TopCat.of (X₁ ⊕ X₂))
      ⟨Sum.inl, continuous_inl⟩ :=
  ofSubsetMap_fst _ _

/-- The map of ambient spaces of `TopPair.sumInrMap` is the second inclusion. -/
@[simp]
theorem sumInrMap_fst :
    Hom.fst (sumInrMap j₁ j₂) = TopCat.ofHom (X := X₂) (Y := TopCat.of (X₁ ⊕ X₂))
      ⟨Sum.inr, continuous_inr⟩ :=
  ofSubsetMap_fst _ _

end TopPair

namespace TauCeti

variable {k : Type u} [Ring k]

/-- **The local class of a class carried in from the other summand vanishes.** Let `g : X → Y`
miss a point `y`. Then the image of every class of `Hₙ(X, B; k)` in the local cubical homology
`Hₙ(Y, Y ∖ {y}; k)` vanishes, read in singular homology: the map of pairs factors through
`(X, X)`, which has no relative homology. -/
private theorem singularCubicalHomologyIso_inv_homologyMap_eq_zero {X Y : TopCat.{u}} {B : Set X}
    {g : X ⟶ Y} {y : Y} (hg : ∀ x, g x ≠ y) (h : MapsTo g B {y}ᶜ) {n : ℕ}
    (v : ((ofSubset B).cubicalChainComplex k).homology n) :
    (TopPair.singularCubicalHomologyIso k (ofSubset ({y}ᶜ : Set Y)) n).inv.hom
      ((homologyMap (cubicalChainComplexMap k (ofSubsetMap g h)) n).hom v) = 0 := by
  have hfac : ofSubsetMap g h =
      ofSubsetMap (𝟙 X) (mapsTo_univ _ _) ≫ ofSubsetMap g (fun x _ ↦ hg x) :=
    (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ h (Category.id_comp _)).symm
  have hzero : IsZero ((ofSubset (univ : Set X)).singularHomology (ModuleCat.of k k) n) :=
    isZero_singularHomology_of_surjective_map _ _
      (fun x ↦ ⟨(⟨x, mem_univ x⟩ : (univ : Set X)), rfl⟩) n
  rw [← ModuleCat.comp_apply, singularCubicalHomologyIso_inv_naturality, hfac,
    TopPair.singularHomologyMap_comp, ModuleCat.comp_apply, ModuleCat.comp_apply,
    hzero.eq_of_tgt (TopPair.singularHomologyMap (ofSubsetMap (𝟙 X) (mapsTo_univ _ _))
      (ModuleCat.of k k) n) 0]
  simp

/-- **The local class of a sum, at a point of the first summand.** Let `μ ∈ Hₙ(X, X ∖ j(N); k)`
generate the local homology of `X` at `j r`, for an open embedding `j` into a `T₁` space. Let
`g : X → Y` be a map into a `T₁` space with `g ∘ j` an open embedding, sending `X ∖ j(N)` into
`Y ∖ B` for a set `B` containing `g (j r)`, and let `g' : X' → Y` send `B'` into `Y ∖ B` and miss
`g (j r)`. Then for every `μ' ∈ Hₙ(X', B'; k)` the sum `g_* μ + g'_* μ'` generates the local
homology of `Y` at `g (j r)`: the local class of `g_* μ` generates, and that of `g'_* μ'`
vanishes. -/
private theorem span_localHomologyRestriction_add_eq_top {X X' : TopCat.{u}} {Y : Type u}
    [TopologicalSpace Y] [T1Space X] [T1Space Y] {N : Type u} [TopologicalSpace N] {j : N → X}
    (hj : IsOpenEmbedding j) {B : Set Y} {B' : Set X'} {g : X ⟶ TopCat.of Y}
    {g' : X' ⟶ TopCat.of Y} (hg : MapsTo g (range j)ᶜ Bᶜ)
    (hg' : MapsTo g' B' Bᶜ) (hgj : IsOpenEmbedding (g ∘ j)) {r : N} (hr : g (j r) ∈ B)
    (hg'r : ∀ x, g' x ≠ g (j r)) {n : ℕ}
    (μ : ((ofSubset (range j)ᶜ).cubicalChainComplex k).homology n)
    (μ' : ((ofSubset B').cubicalChainComplex k).homology n)
    (hμ : (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self r)) n
        ((TopPair.singularCubicalHomologyIso k (ofSubset (range j)ᶜ) n).inv.hom μ)) = ⊤) :
    (k ∙ localHomologyRestriction (ModuleCat.of k k) (singleton_subset_iff.2 hr) n
      ((TopPair.singularCubicalHomologyIso k (ofSubset (X := TopCat.of Y) Bᶜ) n).inv.hom
        ((homologyMap (cubicalChainComplexMap k (ofSubsetMap g hg)) n).hom μ +
          (homologyMap (cubicalChainComplexMap k (ofSubsetMap g' hg')) n).hom μ'))) = ⊤ := by
  have h : MapsTo g (range j)ᶜ {g (j r)}ᶜ := fun x hx hxy ↦
    hg hx (by rwa [mem_singleton_iff.1 hxy])
  have h' : MapsTo g' B' {g (j r)}ᶜ := fun x _ ↦ hg'r x
  -- The restriction to the local homology at `g (j r)`, read in cubical homology, is induced by
  -- the identity map of pairs, and composing it with `g` and `g'` gives their maps into the
  -- local pair.
  rw [localHomologyRestriction_def, ← ModuleCat.comp_apply,
    ← singularCubicalHomologyIso_inv_naturality, ModuleCat.comp_apply, map_add, map_add]
  -- The goal applies the restriction through the `ConcreteCategory` coercion, at the identity of
  -- `↧(TopCat.of Y)` and with the `MapsTo` proof given as `Bᶜ ⊆ {g (j r)}ᶜ`, while the lemma
  -- applies it through `ModuleCat.Hom.hom` at `𝟙 (TopCat.of Y)`: they agree only up to unfolding.
  erw [homologyMap_cubicalChainComplexMap_ofSubsetMap_apply_of_comp_eq hg _ h (Category.comp_id _),
    homologyMap_cubicalChainComplexMap_ofSubsetMap_apply_of_comp_eq hg' _ h' (Category.comp_id _)]
  rw [singularCubicalHomologyIso_inv_homologyMap_eq_zero hg'r h' μ', add_zero,
    ModuleCat.span_singleton_apply_eq_top_iff]
  exact span_homologyMap_cubicalChainComplexMap_eq_top hj μ g.hom hgj r hμ h

/-- **The fundamental chains of a disjoint union are the sums of those of its parts.** Let
`j₁ : N₁ → X₁` and `j₂ : N₂ → X₂` be open embeddings into `T₁` spaces, and let
`μᵢ ∈ Hₙ(Xᵢ, Xᵢ ∖ jᵢ(Nᵢ); k)` generate the local homology of `Xᵢ` at the image of every point of
`Nᵢ`. Then the sum `μ₁ + μ₂` of their images in the disjoint union
`Hₙ(X₁ ⊔ X₂, X₁ ⊔ X₂ ∖ (j₁(N₁) ⊔ j₂(N₂)); k)` generates its local homology at the image of every
point of `N₁ ⊔ N₂`. -/
theorem span_localHomologyRestriction_sumInlMap_add_sumInrMap_eq_top [T1Space X₁] [T1Space X₂]
    [TopologicalSpace N₁] [TopologicalSpace N₂] (hj₁ : IsOpenEmbedding j₁)
    (hj₂ : IsOpenEmbedding j₂) {n : ℕ}
    {μ₁ : ((ofSubset (range j₁)ᶜ).cubicalChainComplex k).homology n}
    {μ₂ : ((ofSubset (range j₂)ᶜ).cubicalChainComplex k).homology n}
    (hμ₁ : ∀ r : N₁, (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self r)) n
        ((TopPair.singularCubicalHomologyIso k (ofSubset (range j₁)ᶜ) n).inv.hom μ₁)) = ⊤)
    (hμ₂ : ∀ r : N₂, (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self r)) n
        ((TopPair.singularCubicalHomologyIso k (ofSubset (range j₂)ᶜ) n).inv.hom μ₂)) = ⊤)
    (r : N₁ ⊕ N₂) :
    (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self (f := Sum.map j₁ j₂) r)) n
        ((TopPair.singularCubicalHomologyIso k
          (ofSubset (X := TopCat.of (X₁ ⊕ X₂)) (range (Sum.map j₁ j₂))ᶜ) n).inv.hom
          ((homologyMap (cubicalChainComplexMap k (sumInlMap j₁ j₂)) n).hom μ₁ +
            (homologyMap (cubicalChainComplexMap k (sumInrMap j₁ j₂)) n).hom μ₂))) = ⊤ := by
  rcases r with r | r
  · exact span_localHomologyRestriction_add_eq_top hj₁ mapsTo_inl_compl_range_sumMap
      mapsTo_inr_compl_range_sumMap (IsOpenEmbedding.inl.comp hj₁)
      (mem_range_self (f := Sum.map j₁ j₂) (Sum.inl r)) (fun _ ↦ Sum.inr_ne_inl) μ₁ μ₂ (hμ₁ r)
  · rw [add_comm]
    exact span_localHomologyRestriction_add_eq_top hj₂ mapsTo_inr_compl_range_sumMap
      mapsTo_inl_compl_range_sumMap (IsOpenEmbedding.inr.comp hj₂)
      (mem_range_self (f := Sum.map j₁ j₂) (Sum.inr r)) (fun _ ↦ Sum.inl_ne_inr) μ₂ μ₁ (hμ₂ r)

/-- **Fundamental chains of a disjoint union are sums.** If `cᵢ` represents `μᵢ` in
`Hₙ(Xᵢ, Xᵢ ∖ jᵢ(Nᵢ); k)`, then the sum of the images of `c₁` and `c₂` in the disjoint union
represents the sum of the images of `μ₁` and `μ₂`. -/
theorem isCubicalRepresentative_sumInlMap_add_sumInrMap {n : ℕ}
    {c₁ : NormalizedCubicalChain X₁ k n} {c₂ : NormalizedCubicalChain X₂ k n}
    {μ₁ : ((ofSubset (range j₁)ᶜ).cubicalChainComplex k).homology n}
    {μ₂ : ((ofSubset (range j₂)ᶜ).cubicalChainComplex k).homology n}
    (h₁ : (ofSubset (range j₁)ᶜ).IsCubicalRepresentative k c₁ μ₁)
    (h₂ : (ofSubset (range j₂)ᶜ).IsCubicalRepresentative k c₂ μ₂) :
    (ofSubset (X := TopCat.of (X₁ ⊕ X₂)) (range (Sum.map j₁ j₂))ᶜ).IsCubicalRepresentative k
      (NormalizedCubicalChain.map k ⟨Sum.inl, continuous_inl⟩ n c₁ +
        NormalizedCubicalChain.map k ⟨Sum.inr, continuous_inr⟩ n c₂)
      ((homologyMap (cubicalChainComplexMap k (sumInlMap j₁ j₂)) n).hom μ₁ +
        (homologyMap (cubicalChainComplexMap k (sumInrMap j₁ j₂)) n).hom μ₂) := by
  have h₁' := h₁.map (sumInlMap j₁ j₂)
  have h₂' := h₂.map (sumInrMap j₁ j₂)
  rw [sumInlMap_fst] at h₁'
  rw [sumInrMap_fst] at h₂'
  exact h₁'.add h₂'

end TauCeti
