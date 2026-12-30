/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Map
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Liouville.Sector.Inclusion
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift

/-!
# Inclusions of cotangent bundles

Let `f : M → N` be a smooth closed embedding with invertible differentials between
finite-dimensional manifolds, possibly with boundary. Then its cotangent map
`T*M → T*N, (x, p) ↦ (f x, p ∘ (df_x)⁻¹)` satisfies `TauCeti.IsLiouvilleSectorInclusion` for the
primitives `-λ` of the canonical symplectic forms, with primitive `0`
(`TauCeti.CotangentBundle.isLiouvilleSectorInclusion_cotangentMap`).

The main case is a codimension-zero inclusion `Q₀ ⊆ Q₁` of compact manifolds with boundary, which
gives the map `T*Q₀ ↪ T*Q₁`. The boundary of `Q₀` may meet the boundary of `Q₁`. The map is proper
because `Q₀` is closed in `Q₁`: the image of `T*Q₀` is the part of `T*Q₁` over `Q₀`
(`TauCeti.CotangentBundle.range_cotangentMap`).

The predicate `TauCeti.IsLiouvilleSectorInclusion` concerns only the map and the one-forms. That the
cotangent bundle of a compact manifold with boundary is itself a Liouville sector
(`TauCeti.IsLiouvilleSector`) is not proved here.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Example 2.7.
-/

public section

open Topology
open scoped Manifold ContDiff

namespace TauCeti.CotangentBundle

variable {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : M → N}

/-- **Codimension-zero inclusions induce inclusions of cotangent bundles.** If `f : M → N` is a
smooth closed embedding with invertible differentials, then its cotangent map `T*M → T*N` satisfies
`TauCeti.IsLiouvilleSectorInclusion` for the primitives `-λ` of the canonical symplectic forms, with
primitive `0`. The statement does not include that `T*M` and `T*N` are Liouville sectors. If `M` is
compact and `N` is Hausdorff, a continuous injective map `f` is a closed embedding by
`Continuous.isClosedEmbedding`. -/
theorem isLiouvilleSectorInclusion_cotangentMap (hf : ContMDiff I J ∞ f)
    (hd : ∀ x, (mfderiv I J f x).IsInvertible) (hc : IsClosedEmbedding f) :
    IsLiouvilleSectorInclusion (-liouvilleForm I M) (-liouvilleForm J N) (cotangentMap I J f) 0 :=
  have := FiniteDimensional.completeSpace ℝ E
  have hs : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ (cotangentMap I J f) :=
    contMDiff_cotangentMap hf hd (by simp)
  have hα : SmoothForm.mpullback (cotangentMap I J f) hs (-liouvilleForm J N) =
      -liouvilleForm I M := by
    rw [map_neg, mpullback_cotangentMap_liouvilleForm hd]
  hα ▸ isLiouvilleSectorInclusion_mpullback hs (isInvertible_mfderiv_cotangentMap hd hs)
    (isClosedEmbedding_cotangentMap (hf.of_le (by simp)) hd hc)

end TauCeti.CotangentBundle
