/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Representing
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.DimensionZero

/-!
# Continuation along a map out of a zero-dimensional manifold

Let `M` be a compact manifold modelled on a zero-dimensional space `E`, a finite set of points, such
as the point `ℝ⁰`, and let `f₁` be a Morse function on a compact boundaryless manifold `M'`, with a
Morse–Smale pseudo-gradient `X₁` adapted to it. Every function `f₀` on `M` is a Morse function all
of whose critical points have index `0`, and every vector field `X₀` on `M` is a pseudo-gradient
adapted to it, with stable and unstable manifolds the points themselves
(`TauCeti.Geometry.Manifold.Morse.PseudoGradient.DimensionZero`), and Morse–Smale
(`TauCeti.IsAdaptedPseudoGradient.isMorseSmale_of_subsingleton`, in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.DimensionZero`). A map `φ : M → M'` then picks
finitely many points of `M'`, possibly with repetitions. When `φ` is injective it is the inclusion
of these points, and for a single point `b` it is the inclusion `i : {b} → M'` whose shriek map
`i_!` detects the classes living over the fundamental class of `M'`
(Barraud–Damian–Humilière–Oancea).

This file supplies the Morse data along such a map.

* **Transversality.** The tangent spaces of `M` are zero, so `φ` is Morse–Smale for `(X₀, X₁)`
  exactly when the tangent space of the stable manifold `W^s_{X₁}(b)` is all of `T_{φ y} M'` at
  every point `y` of `M` with `φ y ∈ W^s_{X₁}(b)`. That tangent space has dimension `n - ind b`,
  so this says that `φ` sends every point into the stable manifold of a critical point of index
  `0`, the basin of attraction of a minimum
  (`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_iff_of_subsingleton`). In particular a map
  onto critical points of index `0` is Morse–Smale
  (`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_of_subsingleton_of_forall_mem_criticalPoints`),
  and so is the constant map at almost every point
  (`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isMorseSmaleMap_const`). These live with
  the rest of the Morse–Smale map API, in
  `TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold` and
  `TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Generic`.
* **Representing continuation chain systems.** Every critical point of `f₀` has index `0`, so every
  continuation space along `φ` is rigid, and a map out of a discrete space is smooth. So, with
  coefficients in any commutative ring `k`, such as `ℤ` or `ZMod 2`, the continuation spaces along a
  Morse–Smale `φ` have fundamental classes, and between any twisting chain systems on the
  trajectory spaces of `X₀` and of `X₁` some continuation chain system represents them, with any
  prescribed unit coefficients on the rigid configurations, signs over `ℤ`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting_of_subsingleton`).
  These are the data of the continuation cocycle along `φ`, and so of the direct map
  `φ_* : H_*(M; φ^* 𝓕) → H_*(M'; 𝓕)` and the Umkehr map `φ_! : H_*(M'; 𝓕) → H_{* - n}(M; φ^* 𝓕)`
  of DG Morse homology.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting_of_subsingleton`: along a
  Morse–Smale map out of a zero-dimensional manifold, the continuation spaces have fundamental
  classes, represented by a continuation chain system between any two twisting chain systems whose
  `0`-chains have any prescribed unit coefficients.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 10 (the direct and
  Umkehr maps along a map, through its continuation cocycle).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (the shriek map of the inclusion of a
  point and the classes living over the fundamental class).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

section Representing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Subsingleton E] {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {φ : C(M, M')} {c₀ c₁ : ι → ℝ}

/-- **Representing continuation chain systems along a map out of a zero-dimensional manifold.**
Let `M` be modelled on a zero-dimensional space, `X₀` a pseudo-gradient on `M` adapted to `f₀`,
`X₁` a Morse–Smale pseudo-gradient adapted to a Morse function `f₁` on `M'`, and `φ : M → M'` a
Morse–Smale map for `(X₀, X₁)`, such as the inclusion of a point lying in the basin of attraction of
a minimum of `f₁`. Record broken half-trajectories on levels `c₀` and `c₁` avoiding the critical
values. Let `k` be a commutative ring, such as `ℤ` or `ZMod 2`, and prescribe a unit `u x y w` of
`k` at every configuration `w` of every continuation space `N(x, y)` along `φ`.

Then every continuation space `N(x, y)` has a class `ν x y` of
`H_{ind x - ind y}(N(x, y), ∂N(x, y); k)` generating its local homology at every configuration, a
fundamental class, and for any twisting chain systems `S₀` and `S₁` on the trajectory spaces of
`X₀` and of `X₁` some continuation chain system from `S₀` to `S₁` represents these classes, with
`0`-chains giving every configuration `w` the coefficient `u x y w`: every critical point of `f₀`
has index `0`, so every continuation space is rigid. With integral coefficients the units are
signs, the orientations of the rigid configurations. -/
theorem IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting_of_subsingleton
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₁ : hX₁.IsMorseSmale)
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
    [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] (k : Type)
    [CommRing k]
    (u : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y → kˣ)
    (S₀ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseBrokenTrajectorySpace c₀ x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ))
      (hX₀.morseBrokenTrajectorySpaceComp hc₀) k)
    (S₁ : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E') f₁ ↦
        TopCat.of (hX₁.morseBrokenTrajectorySpace c₁ x y))
      (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ))
      (hX₁.morseBrokenTrajectorySpaceComp hc₁) k) :
    ∃ ν : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
        ((TopPair.ofSubset
          (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat,
      (∀ x y, IsFundamentalClassRel (ν x y)) ∧
      ∃ T : ContinuationChainSystem
          (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
            TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
          (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
            hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁,
        T.IsRepresenting
          (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
            TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) ν ∧
        ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁)
          (w : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y),
          NormalizedCubicalChain.zeroEquiv _ k (T.chain x y 0) w = u x y w :=
  have : DiscreteTopology M := ChartedSpace.discreteTopology E M
  h.exists_continuationChainSystem_isRepresenting_of_forall_le (isMorseSmale_of_subsingleton hX₀)
    h₁ isMorse_of_subsingleton contMDiff_of_discreteTopology hc₀ hc₁ k
    (fun x y ↦ by simp) u S₀ S₁

end Representing

end IsAdaptedPseudoGradient

end TauCeti
