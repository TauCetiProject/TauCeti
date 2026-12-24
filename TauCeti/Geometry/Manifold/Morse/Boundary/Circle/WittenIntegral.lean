/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Witten
public import TauCeti.Geometry.Manifold.Morse.Boundary.Circle
public import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral
import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.DegreeZero

/-!
# The degree-zero Witten comparison for `δ cos (2 (θ - r))` on the circle

Helffer and Sjöstrand compare Witten's deformation `d_t = e^{-t f} d e^{t f}` of the de Rham complex
with the Morse cochain complex through the integration map `I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω`,
which integrates a form of degree `ind p` against the weight `e^{t f}` over the unstable manifold of
the critical point `p`. In degrees zero and one it is defined on every compact manifold
(`TauCeti.MorseOrientation.wittenIntegralZero`,
`TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne`), with values in the integral Morse cochains
`Hom_ℤ(CM_k(f; ℤ), ℝ)` of index `k`, the terms of
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex`, whose coboundary is
`δa = a ∘ ∂`. This file proves the degree-zero comparison on the circle `S¹ = ℝ ⧸ 2πℤ` with the
Morse function `f = δ cos (2 (θ - r))` (`TauCeti.circleCosTwo`), every adapted pseudo-gradient and
all orientation data: for every `t`, `I_t` is injective on the kernel of `d_t` on functions and
maps it onto the Morse cocycles of degree zero. The degree-one comparison is not restated here; it
is given by general theorems: the one-dimensional exactness criterion and surjectivity in every
dimension.

* **Degree one (pointer).** For the bundled `TauCeti.circleCosTwoSmooth δ r`, whose coercion is
  `TauCeti.circleCosTwo δ r`, a `1`-form `α` is `d_t g` for some `g` exactly when `I_t α` is a
  coboundary, and every cochain of degree one is `I_t α` for some `α`. These are general theorems,
  in the namespace `TauCeti.IsAdaptedPseudoGradient`: the one-dimensional
  `exists_wittenExtDerivₗ_eq_iff_exists_wittenIntegralOne_eq_comp_of_finrank_eq_one` of
  `TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.DegreeOne`, applied to
  `finrank_self ℝ`, where instance search supplies the connectedness and orientability of the
  circle, and `wittenIntegralOne_surjective` of
  `TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.Surjective`, since every adapted
  pseudo-gradient on the circle is Morse–Smale.
* **Degree zero.** The integral of a function `g` with `d_t g = 0` is a cocycle, by the general
  `TauCeti.IsAdaptedPseudoGradient.wittenIntegralZero_comp_signedMorseBoundaryAt_eq_zero`, since
  every adapted pseudo-gradient on the circle is Morse–Smale
  (`TauCeti.IsAdaptedPseudoGradient.isMorseSmale_of_finrank_eq_one`); it vanishes only for
  `g = 0` (`eq_zero_of_wittenExtDerivₗ_eq_zero_of_wittenIntegralZero_eq_zero_circleCosTwo`); and
  every cocycle is the integral of such a `g`
  (`exists_wittenExtDerivₗ_eq_zero_and_wittenIntegralZero_eq_circleCosTwo`, the case of the circle
  of the general statement
  `IsMorseSmale.exists_wittenExtDerivₗ_eq_zero_and_wittenIntegralZero_eq`). The kernel of
  `d_t` on functions is spanned by `e^{-t f}`
  (`TauCeti.wittenExtDerivₗ_apply_eq_zero_iff_exists_eq_smul`), which `I_t` sends to the cochain
  `q ↦ η_q`
  (`TauCeti.MorseOrientation.wittenIntegralZero_expSMulEquiv_neg_ofFunction_one_single`), so the
  injectivity is the general
  `TauCeti.MorseOrientation.eq_zero_of_wittenExtDerivₗ_eq_zero_of_wittenIntegralZero_eq_zero`.

So for every `t`, `I_t` is injective on the kernel of `d_t` and onto the cocycles in degree zero,
and in degree one it detects `d_t`-exactness and is surjective. The cohomology of the Witten
complex is de Rham cohomology (`TauCeti.wittenCohomologyIso`), but the map that `I_t` induces on
cohomology is not constructed here. The degree-zero surjectivity theorem is in the namespace
`TauCeti.IsAdaptedPseudoGradient`; the degree-zero injectivity theorem only involves the
orientation data and is in the namespace `TauCeti.MorseOrientation`.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the
  comparison of the Witten complex with the Morse complex by integration over the unstable
  manifolds).
-/

public section

noncomputable section

open Function Module Set
open scoped Manifold ContDiff Real

namespace TauCeti

local instance circleWittenIntegralTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable {δ r : ℝ} {X : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}

/-! ### Comparison in degree zero -/

namespace MorseOrientation

/-- **Comparison in degree zero: injectivity.** A function `g` with `d_t g = 0` whose Witten
integral vanishes is zero. -/
theorem eq_zero_of_wittenExtDerivₗ_eq_zero_of_wittenIntegralZero_eq_zero_circleCosTwo
    (𝔬 : MorseOrientation (circleCosTwo δ r) X) (hδ : 0 < δ) (t : ℝ)
    {g : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 0}
    (hg : wittenExtDerivₗ (circleCosTwoSmooth δ r) t 0 g = 0)
    (hI : 𝔬.wittenIntegralZero t g = 0) : g = 0 := by
  have h := eq_zero_of_wittenExtDerivₗ_eq_zero_of_wittenIntegralZero_eq_zero
    (f := circleCosTwoSmooth δ r) (X := X)
  rw [coe_circleCosTwoSmooth] at h
  exact h 𝔬 (circleCosTwoMinEquiv hδ r 0) hg hI

end MorseOrientation

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X}
  {𝔬 : MorseOrientation (circleCosTwo δ r) X}

/-- **Comparison in degree zero: surjectivity.** Every Morse cocycle `a` of degree zero is the
Witten integral of a function `g` with `d_t g = 0`, a constant multiple of `e^{-t f}`. -/
theorem exists_wittenExtDerivₗ_eq_zero_and_wittenIntegralZero_eq_circleCosTwo
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (t : ℝ)
    {a : ({q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q = 0} →₀ ℤ) →ₗ[ℤ] ℝ}
    (ha : a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 = 0) :
    ∃ g, wittenExtDerivₗ (circleCosTwoSmooth δ r) t 0 g = 0 ∧ 𝔬.wittenIntegralZero t g = a := by
  -- Read the statement for the bundled smooth function `circleCosTwoSmooth δ r`.
  revert hX 𝔬 hf a
  rw [← coe_circleCosTwoSmooth]
  intro hX 𝔬 hf a ha
  exact (hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
    ).exists_wittenExtDerivₗ_eq_zero_and_wittenIntegralZero_eq hf t ha

end IsAdaptedPseudoGradient

end TauCeti
