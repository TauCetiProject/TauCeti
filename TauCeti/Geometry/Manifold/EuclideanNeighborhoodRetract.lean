/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import TauCeti.Topology.EuclideanNeighborhoodRetract

/-!
# Compact manifolds are Euclidean neighbourhood retracts

Let `M` be a Hausdorff smooth manifold without boundary, modelled on a finite-dimensional real
vector space. A compact subset `K ⊆ M` has an open neighbourhood `W` with a smooth embedding into
some `ℝⁿ` and a smooth retraction of an open neighbourhood of its image back onto `W`
(`IsCompact.exists_euclidean_retraction`, from the tubular neighbourhood theorem). So `W` is a
Euclidean neighbourhood retract (`IsCompact.exists_isEuclideanNeighborhoodRetract`), and a compact
manifold is one (`TauCeti.IsEuclideanNeighborhoodRetract.of_isManifold`).

Euclidean neighbourhood retracts are the spaces on which Dold defines the fixed-point index of a
continuous map with compact fixed set (`ContinuousMap.retractFixedPointIndex`), with its
excision, additivity, homotopy invariance and commutativity. This file makes that index available
for continuous self-maps of compact manifolds and of their open subsets, with no differentiability
and no orientation; on a noncompact manifold it applies to maps of an open neighbourhood `W` of a
compact fixed set, as above.

## Main results

* `IsCompact.exists_isEuclideanNeighborhoodRetract`: a compact subset of a Hausdorff boundaryless
  smooth manifold has an open neighbourhood which is a Euclidean neighbourhood retract.
* `TauCeti.IsEuclideanNeighborhoodRetract.of_isManifold`: a compact Hausdorff boundaryless smooth
  manifold is a Euclidean neighbourhood retract.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter IV, §8 (Euclidean
  neighbourhood retracts).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Appendix, Corollaries
  A.8–A.9 (compact manifolds are Euclidean neighbourhood retracts).
* M. Hirsch, *Differential Topology*, Chapter 4, Theorem 6.3 (tubular neighbourhoods).
-/

public section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- **Euclidean neighbourhood retracts around compact sets.** A compact subset `K` of a Hausdorff
boundaryless smooth manifold modelled on a finite-dimensional real vector space has an open
neighbourhood which is a Euclidean neighbourhood retract. -/
theorem IsCompact.exists_isEuclideanNeighborhoodRetract {K : Set M} (hK : IsCompact K)
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M] :
    ∃ W : Opens M, K ⊆ W ∧ IsEuclideanNeighborhoodRetract W := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have : IsEmpty (⊥ : Opens M) := ⟨fun x ↦ x.property⟩
    exact ⟨⊥, empty_subset _, inferInstance⟩
  -- `W` embeds by `Φ` in `ℝⁿ`, and `R` retracts an open neighbourhood `V` of `Φ(W)` onto `W`.
  obtain ⟨W, hWo, hKW, n, Φ, hΦ, V, hVo, hΦV, R, hR, hRW, hRΦ⟩ :=
    hK.exists_euclidean_retraction (I := I) hKne
  refine ⟨⟨W, hWo⟩, hKW, NeighborhoodRetraction.isEuclideanNeighborhoodRetract
    { nhd := ⟨V, hVo⟩
      incl := ⟨fun y ↦ ⟨Φ y, hΦV (mem_image_of_mem Φ y.property)⟩,
        (hΦ.continuous.comp continuous_subtypeVal).subtype_mk _⟩
      retract := ⟨fun z ↦ ⟨R z, hRW z⟩,
        (hR.continuousOn.comp_continuous continuous_subtypeVal Subtype.property).subtype_mk _⟩
      retract_incl := fun y ↦ Subtype.ext (hRΦ y y.property) }⟩

namespace TauCeti.IsEuclideanNeighborhoodRetract

/-- **Compact manifolds are Euclidean neighbourhood retracts.** A compact Hausdorff boundaryless
smooth manifold modelled on a finite-dimensional real vector space embeds in some `ℝⁿ` as a
retract of an open neighbourhood of its image. -/
theorem of_isManifold (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]
    [CompactSpace M] : IsEuclideanNeighborhoodRetract M := by
  obtain ⟨W, hW, hWr⟩ := isCompact_univ.exists_isEuclideanNeighborhoodRetract (M := M) I
  obtain rfl : W = ⊤ := top_unique fun x _ ↦ hW (mem_univ x)
  exact hWr.of_homeomorph (Homeomorph.Set.univ M)

end TauCeti.IsEuclideanNeighborhoodRetract
