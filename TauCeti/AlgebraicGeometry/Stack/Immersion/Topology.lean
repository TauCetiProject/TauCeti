/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.PointSet.Topology
import TauCeti.AlgebraicGeometry.Stack.PointSet.FiberProduct
import TauCeti.Topology.Maps.OpenQuotient

/-!
# Immersions of stacks on points

An immersion into an algebraic stack induces an embedding with locally closed range
(Stacks, Lemma 100.9.6). Thus the topology of a locally closed substack is the subspace
topology on its support. A closed immersion induces a closed embedding even without a
smooth atlas, and an immersion is closed exactly when its image on points is closed.

For an immersion into a stack with a smooth atlas, the base change to the atlas is an
immersion of schemes. Its range is saturated for the open quotient map from the atlas.
This lets us descend the embedding by Mathlib's
`isEmbedding_of_isOpenQuotientMap_of_isInducing`. For closed immersions we can instead test
closedness of images on all schemes over the target.

## References

* [Stacks Project, Section 100.9](https://stacks.math.columbia.edu/tag/04YK)
-/

public section

open CategoryTheory Topology
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry StackInGroupoids SchPseudofunctor
open TauCeti.Stack.twoFiberProduct

universe u

section

variable {X Y : SchPseudofunctor.{u}} {T U : Scheme.{u}}
  {a : (ofScheme T).toSchPseudofunctor ⟶ Y} {f : X ⟶ Y}

/-- Closed subsets of the point space can be tested on all schemes over the target. -/
theorem SchPseudofunctor.isClosed_pointSet_iff {W : Set Y.pointSet} :
    IsClosed W ↔ ∀ (T : Scheme.{u}) (a : (ofScheme T).toSchPseudofunctor ⟶ Y),
      IsClosed (pointSetOfHom a ⁻¹' W) := by
  simp only [← isOpen_compl_iff, isOpen_pointSet_iff, Set.preimage_compl]

/-- The base change of a smooth atlas in the first factor gives an open quotient map
on points by the second projection. -/
theorem SmoothAtlas.isOpenQuotientMap_pointSetMap_snd (ha : SmoothAtlas a) (f : X ⟶ Y) :
    IsOpenQuotientMap (pointSetMap (snd.{u + 1, u} a f)) := by
  rw [← pointSetMap_eq_of_iso (swapCompFst.{u + 1, u} a f), pointSetMap_comp,
    ← coe_pointSetHomeomorphOfIsEquivalence (swap.{u + 1, u} a f),
    Homeomorph.isOpenQuotient_comp_iff]
  exact ha.isOpenQuotientMap_pointSetMap_fst f

-- Express the chart map as a composite so that we can use the base change formulas
-- for maps between point sets before passing back to the underlying scheme.
private theorem pointSetOfHom_eq_comp (a : (ofScheme T).toSchPseudofunctor ⟶ Y) :
    pointSetOfHom a = pointSetMap a ∘ schemeHomeomorphPointSet T := by
  ext t
  simp

variable {g : U ⟶ T}
  {φ : (ofScheme U).toSchPseudofunctor ⟶ Stack.twoFiberProduct.{u + 1, u} a f}
  [∀ S, (φ.app S).toFunctor.IsEquivalence]

-- Identify the first projection on points with the map of schemes presenting it.
private theorem exists_homeomorph_fst
    (hφ : φ ≫ fst.{u + 1, u} a f = ofSheafMap (Scheme.fppfTopology.yoneda.map g)) :
    ∃ e : U ≃ₜ pointSet (Stack.twoFiberProduct.{u + 1, u} a f),
      pointSetMap (fst.{u + 1, u} a f) ∘ e = schemeHomeomorphPointSet T ∘ g := by
  refine ⟨(schemeHomeomorphPointSet U).trans (pointSetHomeomorphOfIsEquivalence φ), ?_⟩
  ext x
  simp only [Function.comp_apply, Homeomorph.trans_apply, coe_pointSetHomeomorphOfIsEquivalence,
    coe_schemeHomeomorphPointSet, pointSetMap_schemeEquivPointSet, pointSetMap_pointSetOfHom, hφ]
  exact pointSetOfHom_ofSheafMap_yoneda_map g x

/-- If the pullback of `f` to a scheme `T` is presented by `g : U ⟶ T`, the inverse image
in `T` of the image of `f` is the range of `g`. -/
theorem SchPseudofunctor.preimage_range_pointSetMap_eq
    (hφ : φ ≫ fst.{u + 1, u} a f = ofSheafMap (Scheme.fppfTopology.yoneda.map g)) :
    pointSetOfHom a ⁻¹' Set.range (pointSetMap f) = Set.range g := by
  obtain ⟨e, he⟩ := exists_homeomorph_fst hφ
  have hr := congrArg Set.range he
  rw [e.surjective.range_comp, range_pointSetMap_fst, Set.range_comp] at hr
  rw [pointSetOfHom_eq_comp, Set.preimage_comp, hr,
    Set.preimage_image_eq _ (schemeHomeomorphPointSet T).injective]

end

namespace StackInGroupoids.Hom

variable {X Y : StackInGroupoids.{u}} {f : Hom X Y}

/-- A closed immersion of stacks in groupoids is a closed embedding on points
(Stacks, Lemma 100.9.6). -/
theorem IsClosedImmersion.isClosedEmbedding_pointSetMap (hf : f.IsClosedImmersion) :
    IsClosedEmbedding (pointSetMap f) := by
  refine .of_continuous_injective_isClosedMap (continuous_pointSetMap f)
    hf.isImmersion.pointSetMap_injective fun S hS ↦ isClosed_pointSet_iff.mpr fun T a ↦ ?_
  obtain ⟨U, g, φ, _, hφ, hg⟩ := (isClosedImmersion_iff f).mp hf a
  obtain ⟨e, he⟩ := exists_homeomorph_fst hφ
  have hfst : IsClosedEmbedding (pointSetMap (fst.{u + 1, u} a f)) := by
    rw [← e.isClosedEmbedding_comp_iff, he, Homeomorph.comp_isClosedEmbedding_iff]
    exact g.isClosedEmbedding
  rw [pointSetOfHom_eq_comp, Set.preimage_comp, ← image_pointSetMap_fst_preimage_snd]
  exact (hfst.isClosedMap _ (hS.preimage (continuous_pointSetMap _))).preimage
    (schemeHomeomorphPointSet T).continuous

/-- An immersion is a closed immersion exactly when its image on points is closed. -/
theorem IsImmersion.isClosedImmersion_iff_isClosed_range (hf : f.IsImmersion) :
    f.IsClosedImmersion ↔ IsClosed (Set.range (pointSetMap f)) := by
  refine ⟨fun h ↦ h.isClosedEmbedding_pointSetMap.isClosed_range,
    fun h ↦ (isClosedImmersion_iff f).mpr fun T a ↦ ?_⟩
  obtain ⟨U, g, φ, hE, hφ, hg⟩ := (isImmersion_iff f).mp hf a
  refine ⟨U, g, φ, hE, hφ, _root_.AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion g ?_⟩
  rw [← preimage_range_pointSetMap_eq hφ]
  exact h.preimage (continuous_pointSetOfHom a)

variable {T : Scheme.{u}} {a : (ofScheme T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor}

/-- An immersion into a stack admitting a smooth atlas is a topological embedding on points
(Stacks, Lemma 100.9.6). -/
theorem IsImmersion.isEmbedding_pointSetMap (hf : f.IsImmersion) (ha : SmoothAtlas a) :
    IsEmbedding (pointSetMap f) := by
  obtain ⟨U, g, φ, _, hφ, hg⟩ := (isImmersion_iff f).mp hf a
  obtain ⟨e, he⟩ := exists_homeomorph_fst hφ
  have hfst : IsEmbedding (pointSetMap (fst.{u + 1, u} a f)) := by
    rw [← e.isEmbedding_comp_iff, he, Homeomorph.comp_isEmbedding_iff]
    exact g.isEmbedding
  have hq := ha.isOpenQuotientMap
  rw [pointSetOfHom_eq_comp, Homeomorph.isOpenQuotient_comp_iff] at hq
  refine isEmbedding_of_isOpenQuotientMap_of_isInducing _ _ _ _
    (funext fun r ↦ (pointSetMap_fst_eq_pointSetMap_snd a f r).symm) hfst.isInducing
    (ha.isOpenQuotientMap_pointSetMap_snd f).isQuotientMap hq hf.pointSetMap_injective ?_
  rw [range_pointSetMap_fst, Set.preimage_image_preimage]

/-- The image of an immersion into a stack admitting a smooth atlas is locally closed
(Stacks, Lemma 100.9.6). -/
theorem IsImmersion.isLocallyClosed_range_pointSetMap (hf : f.IsImmersion)
    (ha : SmoothAtlas a) : IsLocallyClosed (Set.range (pointSetMap f)) := by
  obtain ⟨U, g, φ, _, hφ, hg⟩ := (isImmersion_iff f).mp hf a
  rw [← ha.isOpenQuotientMap.isLocallyClosed_preimage_iff, preimage_range_pointSetMap_eq hφ]
  exact g.isLocallyClosed_range

end StackInGroupoids.Hom

end TauCeti.AlgebraicGeometry
