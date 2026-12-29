/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Neat.Transversality
import TauCeti.Geometry.Manifold.Immersion.Boundary
import TauCeti.Geometry.Manifold.Immersion.Interior

/-!
# Neat embeddings from injective differentials

Let `S` and `W` be manifolds modelled on the half-spaces `𝓡∂ (k + 1)` and `𝓡∂ (n + 1)`. A neat
embedding `f : S → W` (`TauCeti.IsNeatEmbedding`) is a smooth topological embedding with injective
differential, it meets the boundary of `W` exactly in the boundary of `S`, and it is transverse to
the boundary (`TauCeti.IsNeatEmbedding.mvfderiv_normal_comp_ne_zero`). This file proves the
converse: these conditions characterize neat embeddings
(`TauCeti.isNeatEmbedding_iff_injective_mfderiv`). Transversality cannot be dropped: the arc
`t ↦ (t²(1 - t)², t)` in the half-plane is a smooth topological embedding with injective
derivative meeting the boundary line exactly at its endpoints, but it is tangent to the boundary
line there, so it is not a neat embedding.

At an interior point the immersion normal form comes from the local immersion theorem
(`ContMDiffOn.isImmersionAt_of_injective_mfderiv_of_isInteriorPoint`), and at a boundary point
from its analogue for maps sending boundary points to boundary points and transverse to the
boundary (`ContMDiffOn.isImmersionAt_of_injective_mfderiv_of_mem_boundary`).

## Main results

* `ContMDiff.isNeatEmbedding_of_injective_mfderiv`: a smooth topological embedding with injective
  differential, meeting the boundary exactly in the boundary and transverse to it, is a neat
  embedding.
* `TauCeti.isNeatEmbedding_iff_injective_mfderiv`: the resulting characterization of neat
  embeddings.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 1, §4 (neat submanifolds).
-/

public section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace TauCeti

variable {k n : ℕ} {S W : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace (k + 1)) S]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  {f : S → W}

/-- **Neat embeddings from injective differentials.** A smooth topological embedding of manifolds
modelled on half-spaces, with injective differential at every point, which meets the boundary of
the target exactly in the boundary of the source and is transverse to it at every boundary point,
is a neat embedding. -/
theorem _root_.ContMDiff.isNeatEmbedding_of_injective_mfderiv
    [IsManifold (𝓡∂ (k + 1)) ∞ S] [IsManifold (𝓡∂ (n + 1)) ∞ W]
    (hf : ContMDiff (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) ∞ f) (he : IsEmbedding f)
    (hdf : ∀ x, Injective (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) f x))
    (hb : f ⁻¹' (𝓡∂ (n + 1)).boundary W = (𝓡∂ (k + 1)).boundary S)
    (htr : ∀ x ∈ (𝓡∂ (k + 1)).boundary S, mvfderiv (𝓡∂ (k + 1))
      ((fun z ↦ (chartAt (EuclideanHalfSpace (n + 1)) (f x) z).val 0) ∘ f) x ≠ 0) :
    IsNeatEmbedding k n f := by
  refine ⟨⟨isImmersion_iff_forall_isImmersionAt.2 fun x ↦ ?_, he⟩, hb⟩
  by_cases hx : x ∈ (𝓡∂ (k + 1)).boundary S
  · exact hf.contMDiffOn.isImmersionAt_of_injective_mfderiv_of_mem_boundary isOpen_univ
      (mem_univ x) le_top hx (Eventually.of_forall fun y hy ↦ by rwa [← mem_preimage, hb])
      (hdf x) (htr x hx)
  · have hfx : f x ∉ (𝓡∂ (n + 1)).boundary W := by rwa [← mem_preimage, hb]
    exact hf.contMDiffOn.isImmersionAt_of_injective_mfderiv_of_isInteriorPoint isOpen_univ
      (mem_univ x) (by simp) (((𝓡∂ (k + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).2 hx)
      (((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint (f x)).2 hfx) (hdf x)

/-- **Characterization of neat embeddings.** A map of manifolds modelled on half-spaces is a neat
embedding exactly when it is a smooth topological embedding with injective differential at every
point, meets the boundary of the target exactly in the boundary of the source, and is transverse
to the boundary at every boundary point. -/
theorem isNeatEmbedding_iff_injective_mfderiv
    [IsManifold (𝓡∂ (k + 1)) ∞ S] [IsManifold (𝓡∂ (n + 1)) ∞ W] :
    IsNeatEmbedding k n f ↔ ContMDiff (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) ∞ f ∧ IsEmbedding f ∧
      (∀ x, Injective (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) f x)) ∧
      f ⁻¹' (𝓡∂ (n + 1)).boundary W = (𝓡∂ (k + 1)).boundary S ∧
      ∀ x ∈ (𝓡∂ (k + 1)).boundary S, mvfderiv (𝓡∂ (k + 1))
        ((fun z ↦ (chartAt (EuclideanHalfSpace (n + 1)) (f x) z).val 0) ∘ f) x ≠ 0 :=
  ⟨fun hf ↦ ⟨hf.contMDiff, hf.isEmbedding, hf.isImmersion.mfderiv_injective (by simp),
    hf.preimage_boundary, fun _ hx ↦ hf.mvfderiv_normal_comp_ne_zero hx
      (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)⟩,
    fun ⟨hf, he, hdf, hb, htr⟩ ↦ hf.isNeatEmbedding_of_injective_mfderiv he hdf hb htr⟩

end TauCeti
