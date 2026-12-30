/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.CriticalLevel
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Homology

/-!
# Fundamental chains of a Latour cell relative to its lower part

Let `f` be a Morse function on a compact boundaryless manifold `M` with an adapted pseudo-gradient,
and `x` a critical point of index `m` on the level `c₀`, the Latour cell `Ū(x)` being cut along
levels `c` which are not critical values. For small `ε > 0`, the homology of `Ū(x)` relative to the
half-trajectories ending in `{f ≤ c₀ - ε}` is free of rank one, in degree `m`, on the image of a
fundamental class of `Ū(x)` relative to its boundary
(`eventually_isZero_and_bijective_toSpanSingleton_homologyMap` in
`TauCeti.IsAdaptedPseudoGradient`). This file states this on chains: a cubical chain of `Ū(x)` which
represents a fundamental class relative to the boundary also represents a generator of the homology
relative to the lower part. This is the input of the Künneth theorem over the cells of a critical
level, with which the fibration comparisons of the DG Morse complex are computed.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseLatourCellLowerPair`: the Latour cell relative to its part
  ending in `{f ≤ a}`.

## Main results

* `eventually_isZero_homology_and_exists_isCubicalRepresentative_morseLatourCellLowerPair` in
  `TauCeti.IsAdaptedPseudoGradient`: chains representing a fundamental class of a Latour cell
  represent a generator of its homology relative to its lower part.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2.
-/

public section

noncomputable section

open CategoryTheory Filter Limits Set Topology
open scoped ContDiff Manifold

universe u

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type u}
  (hX : IsAdaptedPseudoGradient f X) (c : ι → ℝ)

/-- **The Latour cell of `x` relative to its lower part**, the broken half-trajectories ending in
`{f ≤ a}`. -/
abbrev morseLatourCellLowerPair (x : M) (a : ℝ) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
    {w | f (hX.morseLatourCellEndpoint c x w) ≤ a}

variable {hX c}

/-- **Fundamental chains of a Latour cell generate its homology relative to its lower part.** Let
`x` be a critical point of index `m` on the level `c₀` of a Morse function `f`, and let the levels
`c` avoid the critical values. For all small `ε > 0` and every commutative ring `R`, the homology of
the Latour cell of `x` relative to its part ending in `{f ≤ c₀ - ε}` vanishes outside degree `m`,
and a chain which represents a fundamental class of the cell relative to its boundary represents a
generator of this homology in degree `m`, which is free of rank one. -/
theorem eventually_isZero_homology_and_exists_isCubicalRepresentative_morseLatourCellLowerPair
    (hf : IsMorse 𝓘(ℝ, E) f) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {c₀ : ℝ}
    (x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀})) {m : ℕ}
    (hm : manifoldMorseIndex 𝓘(ℝ, E) f x = m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (R : Type u) [CommRing R],
      (∀ q ≠ m, IsZero (((hX.morseLatourCellLowerPair c x (c₀ - ε)).cubicalChainComplex R
        ).homology q)) ∧
      ∀ {ν : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology m}
        {e : NormalizedCubicalChain (hX.morseLatourCell c x) R m}, IsFundamentalClassRel ν →
        (TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellBoundary c x)).IsCubicalRepresentative R e ν →
        ∃ μ : ((hX.morseLatourCellLowerPair c x (c₀ - ε)).cubicalChainComplex R).homology m,
          Function.Bijective (LinearMap.toSpanSingleton R _ μ) ∧
            (hX.morseLatourCellLowerPair c x (c₀ - ε)).IsCubicalRepresentative R e μ := by
  filter_upwards [eventually_isZero_and_bijective_toSpanSingleton_homologyMap (hX := hX) hf hc
    ⟨x, x.property.1⟩ hm] with ε ⟨hB, hε⟩ R _
  have hxε : f x - ε = c₀ - ε := congrArg (· - ε) x.property.2
  -- The lower part, read in `M`, is the lower part of the end point map.
  have hS : {w | f (hX.morseLatourCellEndpoint c x w) ≤ c₀ - ε} =
      {w : hX.morseLatourCell c x | f w.val.1 ≤ f x - ε} :=
    Set.ext fun w ↦ by rw [mem_ofPred_eq, morseLatourCellEndpoint_apply, mem_ofPred_eq, hxε]
  unfold morseLatourCellLowerPair
  rw [hS]
  refine ⟨(hε R).1, fun {ν e} hν he ↦ ⟨_, (hε R).2 ν hν, ?_⟩⟩
  -- The identity of the cell carries the chain to itself.
  have hid : (TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 _) hB)).hom = .id _ :=
    congrArg TopCat.Hom.hom (TopPair.ofSubsetMap_fst _ hB)
  exact Eq.subst (motive := fun z ↦ TopPair.IsCubicalRepresentative R _ z _)
    ((congrArg (NormalizedCubicalChain.map R · _ e) hid).trans
      (LinearMap.congr_fun (NormalizedCubicalChain.map_id _ _) e))
    (he.map (TopPair.ofSubsetMap (𝟙 _) hB))

end IsAdaptedPseudoGradient

end TauCeti
