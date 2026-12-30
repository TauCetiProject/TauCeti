/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Proper
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Chart

/-!
# Composition of proper morphisms of adic spaces

For `X ⟶ Y ⟶ Z`, the comparison `X ×_Y X ⟶ X ×_Z X` is a base change of the diagonal
of `Y ⟶ Z`. Its range is closed for separated factors. To transfer closed subsets through
this comparison we assume it is a topological embedding, unless the first map is mono.

## Main results

* `TauCeti.AdicSpace.LocallyOfPlusWeaklyFiniteType.comp` composes two morphisms locally of
  +weakly finite type.
* `TauCeti.AdicSpace.isPullback_mapDesc_diagonal` identifies the comparison as a base change
  when all three self-products exist.
* `TauCeti.AdicSpace.isEmbedding_mapDesc_of_mono` gives the embedding when the second map
  is mono and all three self-products exist.
* `TauCeti.AdicSpace.IsSeparated.isClosed_range_mapDesc` gives closed range for separated
  factors with first and composite self-products.
* `TauCeti.AdicSpace.IsSeparated.comp_of_isEmbedding_or_mono` and
  `TauCeti.AdicSpace.IsProper.comp_of_isEmbedding_or_mono` compose separated and proper
  morphisms respectively, assuming the first and composite self-products exist and either
  the comparison is an embedding or the first map is mono.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces* (1996),
  §1.2, Definition 1.2.1 and §1.3, Definitions 1.3.1 and 1.3.2.
* The Stacks Project Authors, *The Stacks Project*, Tag 01W3, Lemma 29.42.4
  (the corresponding composition result for schemes).
* Tau Ceti, `LocallyOfWeaklyFiniteType.comp` and `IsPullback.range_diagonal_snd_hom_base`
  for the chart argument and the base change of diagonal images.
-/

public section

open CategoryTheory Limits Topology

namespace TauCeti.AdicSpace

open PreAdicSpace CompleteAffinoidOpen

universe u

variable {X Y Z : AdicSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- The composite of two morphisms locally of +weakly finite type is locally of +weakly
finite type. -/
theorem LocallyOfPlusWeaklyFiniteType.comp (hf : LocallyOfPlusWeaklyFiniteType f)
    (hg : LocallyOfPlusWeaklyFiniteType g) : LocallyOfPlusWeaklyFiniteType (f ≫ g) :=
  (locallyOfPlusWeaklyFiniteType_iff_chartLocally _).mpr <| chartLocally_comp
    (fun hα hβ ↦ hβ.comp hα)
    (fun C T s hT ↦ (isTopologicallyFiniteType_toRationalLocalizationHom
      C.pairOfDefinition C.le_plus C.isSheaf C.hom T s hT).isPlusWeaklyFiniteType)
    (fun h ↦ h.of_comp)
    ((locallyOfPlusWeaklyFiniteType_iff_chartLocally f).mp hf)
    ((locallyOfPlusWeaklyFiniteType_iff_chartLocally g).mp hg)

/-- If all three self-products exist, the comparison of the first and composite
self-products is the base change of the second diagonal. -/
theorem isPullback_mapDesc_diagonal (f : X ⟶ Y) (g : Y ⟶ Z)
    [HasPullback f f] [HasPullback g g] [HasPullback (f ≫ g) (f ≫ g)] :
    IsPullback (pullback.fst f f ≫ f) (pullback.mapDesc f f g) (pullback.diagonal g)
      (pullback.map (f ≫ g) (f ≫ g) g g f f (𝟙 Z) (Category.comp_id _) (Category.comp_id _)) :=
  (IsPullback.of_hasPullback f f).diagonal_lift
    (IsPullback.of_hasPullback (f ≫ g) (f ≫ g)) (by simp [pullback.mapDesc, pullback.map])
    (by simp [pullback.mapDesc, pullback.map])

/-- When the second morphism is mono and the three self-products exist, the comparison
between the first and composite self-products is a topological embedding. -/
theorem isEmbedding_mapDesc_of_mono (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g]
    [HasPullback f f] [HasPullback g g] [HasPullback (f ≫ g) (f ≫ g)] :
    IsEmbedding (pullback.mapDesc f f g).hom.base := by
  have hs := isPullback_mapDesc_diagonal f g
  have : IsIso (pullback.mapDesc f f g) := hs.isIso_snd_of_isIso
  exact (isHomeomorph_hom_base_of_isIso (pullback.mapDesc f f g)).isEmbedding

section

variable [HasPullback f f] [HasPullback (f ≫ g) (f ≫ g)]

/-- For separated factors the comparison between the first and composite self-products
has closed range. -/
theorem IsSeparated.isClosed_range_mapDesc (hf : IsSeparated f) (hg : IsSeparated g) :
    IsClosed (Set.range (pullback.mapDesc f f g).hom.base) := by
  have := hg.hasPullback
  have hs := isPullback_mapDesc_diagonal f g
  have hΔ : LocallyOfWeaklyFiniteType (pullback.diagonal g) :=
    LocallyOfWeaklyFiniteType.of_comp (g := pullback.fst g g)
      (by rw [pullback.diagonal_fst]; exact MorphismProperty.id_mem _ Y)
  have hfg := hf.locallyOfWeaklyFiniteType.comp hg.locallyOfWeaklyFiniteType
  have hX := hf.isLocallyStablySheafy
  let r := pullback.map (f ≫ g) (f ≫ g) g g f f (𝟙 Z)
    (Category.comp_id _) (Category.comp_id _)
  have hr : IsAdic r := by
    apply IsAdic.of_comp (g := pullback.fst g g ≫ g)
    dsimp only [r]
    rw [← Category.assoc, pullback.map, pullback.lift_fst, Category.assoc]
    exact ((LocallyOfWeaklyFiniteType.pullback_fst hfg.isAdic hfg hX).comp hfg).isAdic
  rw [hs.range_snd_hom_base hΔ hr
    (isLocallyStablySheafy_pullback_of_locallyOfWeaklyFiniteType_left hfg hfg.isAdic hX)]
  exact hg.isClosed_range_diagonal.preimage r.hom.base.hom.continuous

/-- The composite of separated morphisms is separated if the comparison between the first
and composite self-products is a topological embedding or the first morphism is mono. -/
theorem IsSeparated.comp_of_isEmbedding_or_mono (hf : IsSeparated f) (hg : IsSeparated g)
    (h : IsEmbedding (pullback.mapDesc f f g).hom.base ∨ Mono f) :
    IsSeparated (f ≫ g) := by
  refine (isSeparated_iff _).mpr ⟨hf.locallyOfWeaklyFiniteType.comp hg.locallyOfWeaklyFiniteType,
    hf.isLocallyStablySheafy, ?_⟩
  have hd : pullback.diagonal (f ≫ g) = pullback.diagonal f ≫ pullback.mapDesc f f g := by
    apply pullback.hom_ext <;> simp [pullback.mapDesc, pullback.map]
  rw [hd, comp_hom_base, Set.range_comp]
  have hc := hf.isClosed_range_mapDesc hg
  rcases h with he | hm
  · have he' : IsClosedEmbedding (pullback.mapDesc f f g).hom.base := ⟨he, hc⟩
    exact he'.isClosedMap _ hf.isClosed_range_diagonal
  · rw [(isHomeomorph_hom_base_of_isIso (pullback.diagonal f)).surjective.range_eq,
      Set.image_univ]
    exact hc

/-- The composite of proper morphisms is proper if the comparison between the first
and composite self-products is a topological embedding or the first morphism is mono. -/
theorem IsProper.comp_of_isEmbedding_or_mono (hf : IsProper f) (hg : IsProper g)
    (h : IsEmbedding (pullback.mapDesc f f g).hom.base ∨ Mono f) :
    IsProper (f ≫ g) :=
  (isProper_iff _).mpr ⟨QuasiCompact.isMultiplicative.comp_mem _ _ hf.quasiCompact hg.quasiCompact,
    hf.locallyOfPlusWeaklyFiniteType.comp hg.locallyOfPlusWeaklyFiniteType,
    hf.isSeparated.comp_of_isEmbedding_or_mono hg.isSeparated h,
    hf.universallyClosed.comp hg.universallyClosed⟩

end

end TauCeti.AdicSpace
