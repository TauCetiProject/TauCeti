/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.SignedChainMap

/-!
# The integral continuation map is a chain map

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀` and `X₁` adapted to them, and orientation data `𝔬₀` and `𝔬₁` orienting their
unstable manifolds. The integral continuation map along a diffeomorphism `Φ` of `M`
(`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap`) is the signed pair map of `(X₀, Φ^* X₁)`
followed by the bijection of critical points `Φ⁻¹ q ↦ q`. When `(X₀, Φ^* X₁)` is a Morse–Smale pair,
it commutes with the integral Morse boundaries, over every ring
(`IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`): the criterion
`IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap_eq_iff` asks for the signed counts
of the configurations of `(X₀, Φ^* X₁)` broken at the source and at the target to agree, which is
`IsMorseSmalePair.finsum_mem_targetBrokenPairSign_eq_finsum_mem_sourceBrokenPairSign`.

For a transverse continuation along a smooth field, the pair `(X₀, Φ^* X₁)` is Morse–Smale along
the transition diffeomorphisms `Φ` from `a` to `b` once `a` is very negative and `b` very positive
(`TauCeti.isTransverseContinuation_iff_eventually_isMorseSmalePair`), so the integral continuation
map along them is a chain map
(`TauCeti.IsTransverseContinuation.eventually_signedMorseBoundary_comp_signedContinuationMap`). It
is the integral counterpart of
`TauCeti.IsTransverseContinuation.morseBoundary_comp_morseContinuationMap`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap`:
  the integral continuation map along `Φ` is a chain map when `(X₀, Φ^* X₁)` is a Morse–Smale pair.
* `TauCeti.IsTransverseContinuation.eventually_signedMorseBoundary_comp_signedContinuationMap`:
  the integral continuation map of a transverse continuation is a chain map along the transition
  diffeomorphisms from all sufficiently negative to all sufficiently positive times.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (the continuation map over `ℤ` is a chain map).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
-/

public section

open Filter
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-- **The integral continuation map is a chain map.** Let `X₀` and `X₁` be Morse–Smale
pseudo-gradients adapted to Morse functions on a compact boundaryless manifold, and `Φ` a
diffeomorphism such that `(X₀, Φ^* X₁)` is a Morse–Smale pair. For any orientation data, the
integral continuation map along `Φ` with coefficients in any ring `R` commutes with the integral
Morse boundaries: `∂₁ ∘ Φ = Φ ∘ ∂₀`. -/
theorem IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    {Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} (h : IsMorseSmalePair hX₀ (hX₁.mpullback Φ))
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
    {R : Type*} [Ring R] :
    hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R := by
  have hΦ := Φ.mfderiv_apply_mpullback (by simp) X₁
  exact (h.signedMorseBoundary_comp_signedContinuationMap_eq_iff hf₁ h₀ h₁ hf₀).2 fun p r ↦
    congrArg _ (h.finsum_mem_targetBrokenPairSign_eq_finsum_mem_sourceBrokenPairSign h₀
      (h₁.pullback hΦ) hf₀ (hf₁.comp_isLocalDiffeomorph Φ.isLocalDiffeomorph) 𝔬₀
      (𝔬₁.pullback (σ := Φ) rfl hΦ) p r)

end IsAdaptedPseudoGradient

namespace IsTransverseContinuation

variable {C : ℝ} {V : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-- **The integral continuation map of a transverse continuation is a chain map.** For a transverse
continuation along a smooth field between Morse–Smale pseudo-gradients adapted to Morse functions,
and any orientation data, the integral continuation map along the transition diffeomorphism from `a`
to `b`, with coefficients in any ring `R`, commutes with the integral Morse boundaries for all
sufficiently negative `a` and sufficiently positive `b`. -/
theorem eventually_signedMorseBoundary_comp_signedContinuationMap
    (hT : IsTransverseContinuation C V hX₀ hX₁)
    (hVs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent ∞
      fun z ↦ (⟨z, V z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
    (R : Type*) [Ring R] :
    ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ
          hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C hVs a b) hf₁ R =
        hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ (continuationTransition C hVs a b) hf₁ R ∘ₗ
          hX₀.signedMorseBoundary 𝔬₀ hf₀ R := by
  filter_upwards [(isTransverseContinuation_iff_eventually_isMorseSmalePair hVs).1 hT] with a ha
  filter_upwards [ha] with b hb
  exact hb.signedMorseBoundary_comp_signedContinuationMap h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁

end IsTransverseContinuation

end TauCeti
