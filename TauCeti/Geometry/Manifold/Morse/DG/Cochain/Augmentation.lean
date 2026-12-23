/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Cochain
import TauCeti.Geometry.Manifold.Morse.DG.Continuation.Augmentation

/-!
# The augmentation of the cochain continuation cocycle

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds carrying Morse
functions `f₀` and `f₁` with Morse–Smale adapted pseudo-gradients, and let `T` be a continuation
chain system on the continuation spaces `N(x, z)` along `φ`. The cochain continuation cocycle
`νᵀ` along `φ` (`TauCeti.IsAdaptedPseudoGradient.morseDirectCochainCocycle`) has as entry from `z`
to `x` the reversal of the entry from `x` to `z` of the continuation cocycle of the direct map,
up to the sign `(-1) ^ ((ind x - ind z) choose 2)`. This file computes its augmentation.

Reversing loops keeps the augmentation
(`TauCeti.loopChainAugmentation_unop_loopChainReversal`), and the direct map counts in degree
zero what the continuation map along `φ` counts, whose entries have the augmentation of the
`0`-chains of `T` (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`loopChainAugmentation_morseContinuationCocycle_ν`).
The sign is `+1` on the entries of degree zero, and off degree zero the chain of `T` has no
`0`-dimensional part, so the augmentation of `νᵀ z x` is that of the `0`-chain of `T` from `x` to
`z`, with no sign.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `loopChainAugmentation_morseDirectCochainCocycle_ν`: the augmentation of an entry of the cochain
  continuation cocycle is that of the `0`-chain of `T`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3 and
  Proposition 2.5).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 9 and 10.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type u} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type u} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- **The augmentations of the entries of the cochain continuation cocycle.** The entry `νᵀ z x`
of the cochain continuation cocycle (`morseDirectCochainCocycle`) has the augmentation of the
`0`-chain of `T` on the continuation space from `x` to `z`: reversing loops keeps the
augmentation, the direct map counts in degree zero what the continuation map along `φ` counts, and
the sign `(-1) ^ ((ind x - ind z) choose 2)` is `+1` on the entries of degree zero, the only ones
with nonzero augmentation. -/
theorem loopChainAugmentation_morseDirectCochainCocycle_ν (z : criticalPoints 𝓘(ℝ, E') f₁)
    (x : criticalPoints 𝓘(ℝ, E) f₀) :
    loopChainAugmentation Y y₀ R
        ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
          H Tm T).ν z x) =
      NormalizedCubicalChain.augment _ R (T.chain x z 0) := by
  rw [morseDirectCochainCocycle_ν, map_zsmul_unit, loopChainAugmentation_unop_loopChainReversal,
    loopChainAugmentation_morseDirectCocycle_ν]
  refine (congrArg _ (loopChainAugmentation_morseContinuationCocycle_ν (T := T) ..)).trans ?_
  by_cases hi : (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) = manifoldMorseIndex 𝓘(ℝ, E') f₁ z
  · rw [hi, sub_self, InternalGrading.quadraticExponent_zero, Int.negOnePow_zero, one_smul]
  · -- Off degree zero the chain of `T` has no `0`-dimensional part.
    have h0 : T.chain x z 0 = 0 := by
      rcases (mem_cubicalChainGrading_iff _ _).1 (T.mem_graded x z) with h | ⟨n, y, hny, h⟩
      · rw [h, DirectSum.zero_apply]
      · rw [← h]
        exact DirectSum.of_eq_of_ne _ _ _ (by rintro rfl; omega)
    rw [h0, map_zero, smul_zero]

end IsAdaptedPseudoGradient

end TauCeti
