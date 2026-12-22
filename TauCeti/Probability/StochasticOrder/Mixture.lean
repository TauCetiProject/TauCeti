/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Mixture.Basic
public import TauCeti.Probability.StochasticOrder.Integral

/-!
# Mixtures in the usual stochastic order

The usual stochastic order of real probability laws, written as the reversed pointwise comparison
`∀ x, cdf ν x ≤ cdf μ x` of distribution functions, is closed under mixing. The cdf of a mixture
`rho.bind K` is the `rho`-average of the cdfs of its components (`MeasureTheory.Measure.cdf_bind`),
so mixing two families that are ordered componentwise against one law gives ordered mixtures.
Mixing one stochastically increasing family against two ordered mixing laws also gives ordered
mixtures, since the cdf of a component is then a nonincreasing function of the parameter and the
usual order of the mixing laws compares the expectations of monotone functions.

A Markov kernel `κ` is a measurable family of probability laws, and `κ ∘ₘ rho` is
`rho.bind κ`, so both results apply verbatim to mixtures of kernels.

## Main results

* `MeasureTheory.Measure.cdf_bind_le_cdf_bind_of_ae`: mixtures of componentwise ordered families
  against a common law are ordered.
* `MeasureTheory.Measure.cdf_bind_le_cdf_bind_of_antitone`: a stochastically increasing family
  mixed against two ordered laws gives ordered mixtures.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 1.A.3(d) and
  Theorem 1.A.6.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory.Measure

/-- Mixing two families of real probability laws against a common probability law preserves the
usual stochastic order: if the cdf of `L a` lies below that of `K a` at `x` for `rho`-almost every
`a`, then the same holds for the mixtures `rho.bind L` and `rho.bind K`. -/
theorem cdf_bind_le_cdf_bind_of_ae {A : Type*} [MeasurableSpace A] (rho : Measure A)
    [IsProbabilityMeasure rho] {K L : A → Measure ℝ} (hK : AEMeasurable K rho)
    (hL : AEMeasurable L rho) (hKprob : ∀ᵐ a ∂rho, IsProbabilityMeasure (K a))
    (hLprob : ∀ᵐ a ∂rho, IsProbabilityMeasure (L a)) {x : ℝ}
    (h : ∀ᵐ a ∂rho, cdf (L a) x ≤ cdf (K a) x) :
    cdf (rho.bind L) x ≤ cdf (rho.bind K) x := by
  rw [cdf_bind rho K hK hKprob, cdf_bind rho L hL hLprob]
  exact integral_mono_ae (integrable_cdf_of_aemeasurable hL hLprob x)
    (integrable_cdf_of_aemeasurable hK hKprob x) h

/-- Mixing a stochastically increasing family of real probability laws against two mixing laws
in the usual stochastic order gives mixtures in the same order. The family `K` is stochastically
increasing when each cdf `θ ↦ cdf (K θ) x` is nonincreasing; it is then automatically measurable
in the parameter. -/
theorem cdf_bind_le_cdf_bind_of_antitone {K : ℝ → Measure ℝ} [∀ θ, IsProbabilityMeasure (K θ)]
    (hK : ∀ x, Antitone fun θ ↦ cdf (K θ) x) {ρ₁ ρ₂ : Measure ℝ} [IsProbabilityMeasure ρ₁]
    [IsProbabilityMeasure ρ₂] (hρ : ∀ x, cdf ρ₂ x ≤ cdf ρ₁ x) (x : ℝ) :
    cdf (ρ₂.bind K) x ≤ cdf (ρ₁.bind K) x := by
  have hmeas : Measurable K := measurable_of_measurable_cdf K fun x ↦ (hK x).measurable
  have hint (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Integrable (fun θ ↦ -cdf (K θ) x) ρ :=
    (integrable_cdf_of_aemeasurable hmeas.aemeasurable (ae_of_all _ inferInstance) x).neg
  rw [cdf_bind ρ₁ K hmeas.aemeasurable (ae_of_all _ inferInstance),
    cdf_bind ρ₂ K hmeas.aemeasurable (ae_of_all _ inferInstance)]
  simpa [integral_neg] using
    cdf_le_iff_integral_le_of_monotone.1 hρ _ (hK x).neg (hint ρ₁) (hint ρ₂)

end MeasureTheory.Measure
