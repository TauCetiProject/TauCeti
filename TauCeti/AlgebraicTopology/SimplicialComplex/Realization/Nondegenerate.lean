/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

/-!
# Non-degenerate simplicial maps

A simplicial map is non-degenerate when it is injective on the vertices of every simplex, so that it
collapses no simplex. This is weaker than injectivity on the vertices of the complex: distinct
simplices may have the same image, as for a fold. The realization of a simplicial map sends each
closed simplex onto the closed simplex on the image vertices, linearly in barycentric coordinates
(`PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp_faceInclusion`,
`AbstractSimplicialComplex.StandardSimplex.map_val`); for a non-degenerate map this is a bijection
of simplices of the same dimension.

## Main definitions

* `PreAbstractSimplicialComplex.SimplicialMap.IsNondegenerate`: injectivity on the vertices of every
  simplex.

## Main results

* `PreAbstractSimplicialComplex.SimplicialMap.IsNondegenerate.comp`,
  `PreAbstractSimplicialComplex.SimplicialMap.isNondegenerate_id`: non-degenerate maps are closed
  under composition and contain the identities.
* `AbstractSimplicialComplex.StandardSimplex.map_surjective`,
  `AbstractSimplicialComplex.StandardSimplex.map_injective`: the affine map of closed simplices
  induced by a vertex map is surjective, and is injective if the vertex map is.
* `PreAbstractSimplicialComplex.SimplicialMap.image_realizationMap_range_faceInclusion`,
  `PreAbstractSimplicialComplex.SimplicialMap.IsNondegenerate.bijOn_realizationMap`: the realization
  maps a closed simplex onto the closed simplex on the image vertices, bijectively if the map is
  non-degenerate.
-/

public section

open Set TauCeti.SetLike

namespace AbstractSimplicialComplex.StandardSimplex

variable {α β : Type*} [DecidableEq β] {σ : Finset α}

/-- The affine map from the closed simplex on `σ` to the closed simplex on its image under a vertex
map is surjective, also when vertices are identified. -/
theorem map_surjective (f : α → β) :
    Function.Surjective fun x : StandardSimplex σ => StandardSimplex.map x f := by
  classical
  intro y
  have hy : y.val ∈ (Finsupp.lmapDomain ℝ ℝ f) ''
      convexHull ℝ (σ.image (fun v => Finsupp.single v (1 : ℝ)) : Set (α →₀ ℝ)) := by
    rw [LinearMap.image_convexHull]
    simpa only [Finset.coe_image, image_image, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single] using y.property
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨⟨x, hx⟩, Subtype.ext ((map_val _ f).trans hxy)⟩

/-- The affine map from the closed simplex on `σ` to the closed simplex on its image is injective if
the vertex map is injective on `σ`. -/
theorem map_injective {f : α → β} (hf : InjOn f σ) :
    Function.Injective fun x : StandardSimplex σ => StandardSimplex.map x f := fun x y hxy =>
  Subtype.ext <| Finsupp.mapDomain_injOn (σ : Set α) hf
    (Finset.coe_subset.2 (support_subset x)) (Finset.coe_subset.2 (support_subset y))
    (by simpa only [map_val] using congrArg Subtype.val hxy)

end AbstractSimplicialComplex.StandardSimplex

namespace PreAbstractSimplicialComplex.SimplicialMap

section Combinatorial

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
  {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
  {P : PreAbstractSimplicialComplex γ}

/-- A simplicial map is **non-degenerate** when it is injective on the vertices of every simplex of
its source. -/
def IsNondegenerate (f : SimplicialMap K L) : Prop :=
  ∀ σ ∈ K, InjOn f (σ : Set α)

/-- Unfold `PreAbstractSimplicialComplex.SimplicialMap.IsNondegenerate`. -/
theorem isNondegenerate_iff {f : SimplicialMap K L} :
    f.IsNondegenerate ↔ ∀ σ ∈ K, InjOn f (σ : Set α) :=
  Iff.rfl

/-- A simplicial map is non-degenerate exactly when it preserves the dimension of every simplex. -/
theorem isNondegenerate_iff_card_image {f : SimplicialMap K L} :
    f.IsNondegenerate ↔ ∀ σ ∈ K, (σ.image f).card = σ.card :=
  forall₂_congr fun _ _ => Finset.card_image_iff.symm

/-- A non-degenerate simplicial map preserves the number of vertices of a simplex. -/
theorem IsNondegenerate.card_image {f : SimplicialMap K L} (hf : f.IsNondegenerate) {σ : Finset α}
    (hσ : σ ∈ K) : (σ.image f).card = σ.card :=
  isNondegenerate_iff_card_image.1 hf σ hσ

/-- A simplicial map which is injective on vertices is non-degenerate. -/
theorem isNondegenerate_of_injective {f : SimplicialMap K L} (hf : Function.Injective f) :
    f.IsNondegenerate :=
  fun _ _ => hf.injOn

/-- The identity simplicial map is non-degenerate. -/
theorem isNondegenerate_id [DecidableEq α] (K : PreAbstractSimplicialComplex α) :
    (id K).IsNondegenerate :=
  isNondegenerate_of_injective <| by simpa using Function.injective_id

/-- A composite of non-degenerate simplicial maps is non-degenerate. -/
theorem IsNondegenerate.comp {g : SimplicialMap L P} {f : SimplicialMap K L}
    (hg : g.IsNondegenerate) (hf : f.IsNondegenerate) : (g.comp f).IsNondegenerate := by
  intro σ hσ
  rw [coe_comp]
  exact (hg _ (f.map_face hσ)).comp (hf σ hσ) fun a ha =>
    Finset.mem_coe.2 (Finset.mem_image_of_mem f ha)

end Combinatorial

section Realization

open AbstractSimplicialComplex

variable {α β : Type*} [DecidableEq β] {K : AbstractSimplicialComplex α}
  {L : AbstractSimplicialComplex β}

/-- The realization of a simplicial map sends the closed simplex on `σ` onto the closed simplex on
the image vertices. -/
theorem image_realizationMap_range_faceInclusion
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (σ : Face K) :
    f.realizationMap '' range (faceInclusion K σ) =
      range (faceInclusion L ⟨σ.val.image f, f.map_face σ.property⟩) := by
  rw [← range_comp, realizationMap_comp_faceInclusion, range_comp,
    (StandardSimplex.map_surjective f).range_eq, image_univ]

/-- **A non-degenerate simplicial map is bijective on closed simplices.** The realization of a
non-degenerate simplicial map restricts to a bijection from the closed simplex on `σ` onto the
closed simplex on the image vertices. -/
theorem IsNondegenerate.bijOn_realizationMap
    {f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hf : f.IsNondegenerate) (σ : Face K) :
    BijOn f.realizationMap (range (faceInclusion K σ))
      (range (faceInclusion L ⟨σ.val.image f, f.map_face σ.property⟩)) := by
  rw [← image_realizationMap_range_faceInclusion]
  refine InjOn.bijOn_image ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  have h := realizationMap_comp_faceInclusion f σ
  have hxy' := (congrFun h x).symm.trans (hxy.trans (congrFun h y))
  exact congrArg _ (StandardSimplex.map_injective (hf _ σ.property)
    ((isClosedEmbedding_faceInclusion L _).injective hxy'))

end Realization

end PreAbstractSimplicialComplex.SimplicialMap
