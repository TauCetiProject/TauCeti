/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Excision
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Manifold
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Corner
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Rigid

/-!
# The injectivity condition of homotopy uniqueness for the continuation spaces

Let `φ : M → M'` be a Morse–Smale map of class `C¹` between closed manifolds with Morse functions
`f₀` and `f₁` and Morse–Smale pseudo-gradients. The uniqueness up to homotopy of representing
continuation chain systems along `φ` asks that the maps `H_n(N(x, y)) → H_n(N(x, y), ∂N(x, y))`
from the homology of a continuation space to its homology relative to its boundary be injective, for
`n = ind x - ind y`. This holds in every index difference, since the boundary is empty when
`ind x ≤ ind y` and a manifold of dimension `n - 1` otherwise. This is the counterpart for the
continuation spaces of the condition for the trajectory spaces,
`IsMorseSmale.injective_homologyMap_cokernel_π_morseBrokenTrajectorySpaceBoundary`.

The statements are in the namespace `TauCeti.IsAdaptedPseudoGradient`.

## Main results

* `IsMorseSmaleMap.injective_homologyMap_cokernel_π_morseContinuationSpaceBoundary`: the
  injectivity condition of homotopy uniqueness for the continuation spaces.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6.
-/

public section

noncomputable section

open CategoryTheory Limits Set
open scoped ContDiff Manifold

namespace TauCeti

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type v} [Countable ι]

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {c₀ c₁ : ι → ℝ}

/-- **The continuation spaces satisfy the injectivity condition of homotopy uniqueness**, in every
index difference: for `n = ind x - ind y`, the map `H_n(N(x, y)) → H_n(N(x, y), ∂N(x, y))` of
normalized cubical homology is injective, with coefficients in any ring. -/
theorem IsMorseSmaleMap.injective_homologyMap_cokernel_π_morseContinuationSpaceBoundary
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
    (k : Type (max u v)) [Ring k] {x : criticalPoints 𝓘(ℝ, E) f₀} {y : criticalPoints 𝓘(ℝ, E') f₁}
    (hdense₀ : ∀ z : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ z) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ w : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ w) ⊆ closure (range c₁)) :
    Function.Injective (HomologicalComplex.homologyMap
      (cokernel.π ((normalizedCubicalChainComplex k).map
        (TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).map))
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat).hom := by
  -- By the long exact sequence of the pair the kernel comes from `H_n(∂N(x, y))`, which vanishes.
  refine TopPair.injective_homologyMap_cokernel_π_of_isZero k _ _ ?_
  rcases le_or_gt (manifoldMorseIndex 𝓘(ℝ, E) f₀ x) (manifoldMorseIndex 𝓘(ℝ, E') f₁ y)
    with hxy | hxy
  · -- A broken configuration lowers the index.
    have : IsEmpty (TopPair.ofSubset
        (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
        (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).snd :=
      Set.isEmpty_coe_sort.2 (h.morseContinuationSpaceBoundary_eq_empty h₀ h₁ hf₀ hxy)
    exact isZero_normalizedCubicalChainComplex_homology_of_isEmpty (R := k) _ _
  · -- Otherwise the boundary is a manifold of dimension `ind x - ind y - 1`.
    obtain ⟨_⟩ := h.nonempty_chartedSpace_morseContinuationSpaceBoundary h₀ h₁ hf₀ hφ hc₀ hc₁
      hdense₀ hdense₁ (d := manifoldMorseIndex 𝓘(ℝ, E) f₀ x - manifoldMorseIndex 𝓘(ℝ, E') f₁ y - 1)
      fun _ ↦ by omega
    have : IsZero (((normalizedCubicalChainComplex k).obj
        (TopCat.of (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y))).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat) :=
      isZero_normalizedCubicalChainComplex_homology_of_lt k
        (n := manifoldMorseIndex 𝓘(ℝ, E) f₀ x - manifoldMorseIndex 𝓘(ℝ, E') f₁ y - 1)
        finrank_euclideanSpace_fin (by omega)
    -- The subspace of the pair is the boundary itself, with the subspace topology: the `snd` of
    -- `TopPair.ofSubset` is `TopCat.of` of the subset, by unfolding the abbreviation.
    exact this

end IsAdaptedPseudoGradient

end TauCeti
