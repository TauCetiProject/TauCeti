/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.DimensionZero
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Representing

/-!
# Continuation along a map out of a zero-dimensional manifold

Let `M` be a compact manifold modelled on a zero-dimensional space `E`, a finite set of points, such
as the point `ℝ⁰`, and let `f₁` be a Morse function on a compact boundaryless manifold `M'`, with a
Morse–Smale pseudo-gradient `X₁` adapted to it. Every function `f₀` on `M` is a Morse function all
of whose critical points have index `0`, and every vector field `X₀` on `M` is a Morse–Smale
pseudo-gradient adapted to it, with stable and unstable manifolds the points themselves
(`TauCeti.Geometry.Manifold.Morse.PseudoGradient.DimensionZero`). A map `φ : M → M'` is then the
inclusion of finitely many points, and for a single point `b` it is the inclusion `i : {b} → M'`
whose shriek map `i_!` detects the classes living over the fundamental class of `M'`
(Barraud–Damian–Humilière–Oancea).

This file supplies the Morse data along such a map.

* **Transversality.** The tangent spaces of `M` are zero, so `φ` is Morse–Smale for `(X₀, X₁)`
  exactly when the tangent space of the stable manifold `W^s_{X₁}(b)` is all of `T_{φ y} M'` at
  every point `y` of `M` with `φ y ∈ W^s_{X₁}(b)`. That tangent space has dimension `n - ind b`,
  so this says that `φ` sends every point into the stable manifold of a critical point of index
  `0`, the basin of attraction of a minimum
  (`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_iff_of_subsingleton`). In particular the
  inclusion of a set of critical points of index `0` is Morse–Smale
  (`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_of_subsingleton_of_forall_mem_criticalPoints`),
  and so is the inclusion of almost every point
  (`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isMorseSmaleMap_const`).
* **Representing continuation chain systems.** Every critical point of `f₀` has index `0`, so every
  continuation space along `φ` is rigid, and a map out of a discrete space is smooth. So, with
  coefficients in a commutative ring `k` whose only unit is `1`, such as `ZMod 2`, the continuation
  spaces along a Morse–Smale `φ` have fundamental classes, and between any twisting chain systems on
  the trajectory spaces of `X₀` and of `X₁` some continuation chain system represents them
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting_of_subsingleton`).
  These are the data of the continuation cocycle along `φ`, and so of the direct map
  `φ_* : H_*(M; φ^* 𝓕) → H_*(M'; 𝓕)` and the Umkehr map `φ_! : H_*(M'; 𝓕) → H_{* - n}(M; φ^* 𝓕)`
  of DG Morse homology.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isMorseSmaleMap_iff_of_subsingleton`: a map out of a zero-dimensional manifold is Morse–Smale
  exactly when it sends every point into the stable manifold of a critical point of index `0` only.
* `isMorseSmaleMap_of_subsingleton_of_forall_mem_criticalPoints`: the inclusion of critical points
  of index `0` is Morse–Smale.
* `IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting_of_subsingleton`: along a
  Morse–Smale map out of a zero-dimensional manifold, the continuation spaces have fundamental
  classes, represented by a continuation chain system between any two twisting chain systems.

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

section Transversality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Subsingleton E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {φ : M → M'}

/-- **Morse–Smale maps out of a zero-dimensional manifold.** Let `M` be modelled on a
zero-dimensional space, `X₀` a pseudo-gradient on `M` adapted to `f₀` and `X₁` one on `M'` adapted
to `f₁`. A map `φ : M → M'` is Morse–Smale for `(X₀, X₁)` exactly when every critical point `b` of
`f₁` whose stable manifold contains a point `φ y` has index `0`: since the tangent spaces of `M`
are zero, transversality asks the tangent space of `W^s_{X₁}(b)`, of dimension `n - ind b`, to be
all of the tangent space of `M'`. -/
theorem isMorseSmaleMap_iff_of_subsingleton (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) :
    IsMorseSmaleMap hX₀ hX₁ φ ↔
      ∀ (y : M) (b : M'), φ y ∈ hX₁.flow.stableSet b → manifoldMorseIndex 𝓘(ℝ, E') f₁ b = 0 := by
  -- The tangent space of `W^s_{X₁}(b)` at `φ y` is everything exactly when `ind b = 0`.
  have hspan {y : M} {b : M'} (hy : φ y ∈ hX₁.flow.stableSet b) :
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (φ y)) = ⊤ ↔
        manifoldMorseIndex 𝓘(ℝ, E') f₁ b = 0 := by
    have hn := hX₁.finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex hy
    refine ⟨fun h ↦ ?_, fun h ↦ Submodule.eq_top_of_finrank_eq (by omega)⟩
    rw [h, finrank_top] at hn
    -- The tangent space of `M'` at `φ y` is the model space `E'`.
    change Module.finrank ℝ E' + _ = Module.finrank ℝ E' at hn
    omega
  rw [isMorseSmaleMap_iff]
  refine ⟨fun h y b hy ↦ (hspan hy).1 (top_unique ?_), fun h a b y hy ↦ ?_⟩
  · rw [← h ⟨(hX₀.unstableSet_flow_of_subsingleton y).symm ▸ mem_singleton y, hy⟩]
    refine sup_le (fun z hz ↦ ?_) le_rfl
    -- The image of the zero tangent space of `M` is zero.
    obtain ⟨v, -, rfl⟩ := Submodule.mem_map.1 hz
    rw [show v = 0 from Subsingleton.elim (α := E) v 0]
    exact (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y).map_zero ▸ zero_mem _
  · rw [(hspan hy.2).2 (h y b hy.2), sup_top_eq]

/-- **The inclusion of minima is Morse–Smale.** Let `M` be modelled on a zero-dimensional space. A
map `φ : M → M'` sending every point to a critical point of index `0` of `f₁`, such as the
inclusion of a minimum of `f₁`, is Morse–Smale for every pseudo-gradient `X₀` on `M` and every
pseudo-gradient `X₁` adapted to `f₁`: a critical point lies only on its own stable manifold. -/
theorem isMorseSmaleMap_of_subsingleton_of_forall_mem_criticalPoints
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hφ : ∀ y, φ y ∈ criticalPoints 𝓘(ℝ, E') f₁)
    (hind : ∀ y, manifoldMorseIndex 𝓘(ℝ, E') f₁ (φ y) = 0) : IsMorseSmaleMap hX₀ hX₁ φ :=
  (isMorseSmaleMap_iff_of_subsingleton hX₀ hX₁).2 fun y _ hy ↦
    hX₁.eq_of_mem_stableSet_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 (hφ y)) hy ▸ hind y

end Transversality

section Representing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Subsingleton E] {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type} [Countable ι]
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {φ : C(M, M')} {c₀ c₁ : ι → ℝ}

/-- **Representing continuation chain systems along a map out of a zero-dimensional manifold.**
Let `M` be modelled on a zero-dimensional space, `X₀` a pseudo-gradient on `M` adapted to `f₀`,
`X₁` a Morse–Smale pseudo-gradient adapted to a Morse function `f₁` on `M'`, and `φ : M → M'` a
Morse–Smale map for `(X₀, X₁)`, such as the inclusion of a point lying in the basin of attraction of
a minimum of `f₁`. Record broken half-trajectories on countably many levels `c₀` and `c₁` avoiding
the critical values. Let `k` be a commutative ring whose only unit is `1`, such as `ZMod 2`.

Then every continuation space `N(x, y)` along `φ` has a class `ν x y` of
`H_{ind x - ind y}(N(x, y), ∂N(x, y); k)` generating its local homology at every configuration, its
fundamental class, and for any twisting chain systems `S₀` and `S₁` on the trajectory spaces of
`X₀` and of `X₁` some continuation chain system from `S₀` to `S₁` represents these classes: every
critical point of `f₀` has index `0`, so every continuation space is rigid. -/
theorem IsMorseSmaleMap.exists_continuationChainSystem_isRepresenting_of_subsingleton
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₁ : hX₁.IsMorseSmale)
    (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
    (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
    [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] (k : Type)
    [CommRing k] [Subsingleton kˣ]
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
          (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) ν :=
  have : DiscreteTopology M := ChartedSpace.discreteTopology E M
  h.exists_continuationChainSystem_isRepresenting_of_forall_le (isMorseSmale_of_subsingleton hX₀)
    h₁ isMorse_of_subsingleton contMDiff_of_discreteTopology hc₀ hc₁ k
    (fun x y ↦ by simp) S₀ S₁

end Representing

end IsAdaptedPseudoGradient

end TauCeti
