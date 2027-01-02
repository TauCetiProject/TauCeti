/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.DegreeZero
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex
public import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral

/-!
# The Witten integration map in degree zero

Helffer and Sjöstrand compare Witten's deformation `d_t = e^{-t f} d e^{t f}` of the de Rham complex
with the Morse cochain complex through the integration map `I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω`. In
degree zero it sends a function `g` to the integral Morse cochain `q ↦ η_q e^{t f(q)} g(q)` on the
critical points of index `0`, where `η_q = ±1` is the augmentation sign
(`TauCeti.MorseOrientation.wittenIntegralZero`). On every manifold, under the Morse–Smale condition,
it sends the kernel of `d_t` to Morse cocycles
(`TauCeti.IsAdaptedPseudoGradient.wittenIntegralZero_comp_signedMorseBoundaryAt_eq_zero`), and on a
connected manifold, or on a compact one, it is injective on that kernel
(`TauCeti.MorseOrientation.eq_zero_of_wittenExtDerivₗ_eq_zero_of_wittenIntegralZero_eq_zero` and
`TauCeti.MorseOrientation.eq_zero_of_wittenExtDerivₗ_eq_zero_of_wittenIntegralZero_eq_zero_of_compactSpace`).

This file proves that on a compact connected manifold it is also onto the Morse cocycles of degree
zero, for every Morse function `f`, every Morse–Smale adapted pseudo-gradient, all orientation data
and every `t`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_wittenExtDerivₗ_eq_zero_and_wittenIntegralZero_eq`).
So in degree zero `I_t` is a bijection from the kernel of `d_t`, the constant multiples of
`e^{-t f}`, onto the Morse cohomology of degree zero. The input is that a Morse cocycle of degree
zero is a multiple of the augmentation
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.eq_smul_signedMorseAugmentation`), which is
the integral of `e^{-t f}`
(`TauCeti.MorseOrientation.wittenIntegralZero_expSMulEquiv_neg_ofFunction_one_single`).

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the
  comparison of the Witten complex with the Morse complex by integration over the unstable
  manifolds).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX : IsAdaptedPseudoGradient (⇑f) X} {𝔬 : MorseOrientation (⇑f) X}

/-- **Comparison in degree zero: surjectivity.** On a compact connected manifold, for a
Morse–Smale pseudo-gradient, every Morse cocycle `a` of degree zero is the Witten integral of a
function `g` with `d_t g = 0`, a constant multiple of `e^{-t f}`. -/
theorem IsMorseSmale.exists_wittenExtDerivₗ_eq_zero_and_wittenIntegralZero_eq
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (t : ℝ)
    {a : ({q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0} →₀ ℤ) →ₗ[ℤ] ℝ}
    (ha : a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 = 0) :
    ∃ g, wittenExtDerivₗ f t 0 g = 0 ∧ 𝔬.wittenIntegralZero t g = a := by
  by_cases hq : ∃ q₀ : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f q₀ = 0
  swap
  · -- Without critical points of index `0` every cochain of degree zero vanishes.
    have : IsEmpty {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0} :=
      ⟨fun q ↦ hq ⟨q, q.property⟩⟩
    exact ⟨0, map_zero _, Finsupp.lhom_ext fun q ↦ isEmptyElim q⟩
  obtain ⟨q₀, hq₀⟩ := hq
  -- The extension of the cocycle `a` is a multiple `c • ε` of the augmentation.
  obtain ⟨c, hc⟩ : ∃ c : ℝ, signedMorseCochainExtension _ ℝ 0 a = c • 𝔬.signedMorseAugmentation ℝ :=
    ⟨_, h.eq_smul_signedMorseAugmentation hf 𝔬
      (fun p hp ↦ signedMorseCochainExtension_single_of_ne _ _ hp _)
      ((signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff a).2 ha) hq₀⟩
  have hη := congrArg (signedMorseCochainRestriction _ ℝ 0) hc
  rw [signedMorseCochainRestriction_signedMorseCochainExtension] at hη
  refine ⟨c • expSMulEquiv 0 f (-t) (SmoothForm.ofFunction (ContMDiffMap.const 1)), by
      rw [map_smul, wittenExtDerivₗ_expSMulEquiv_neg_ofFunction_one, smul_zero],
    Finsupp.lhom_ext fun q n ↦ ?_⟩
  rw [map_smul, LinearMap.smul_apply,
    MorseOrientation.wittenIntegralZero_expSMulEquiv_neg_ofFunction_one_single, hη,
    signedMorseCochainRestriction_single, LinearMap.smul_apply,
    MorseOrientation.signedMorseAugmentation_single, smul_eq_mul, smul_eq_mul, zsmul_eq_mul]
  ring

end IsAdaptedPseudoGradient

end TauCeti
