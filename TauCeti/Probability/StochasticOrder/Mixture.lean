/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Mixture.Basic
public import TauCeti.Probability.StochasticOrder.Convex
public import TauCeti.Probability.StochasticOrder.Integral

/-!
# Mixtures in the usual stochastic order and convex order

The usual stochastic order of real probability laws, written as the reversed pointwise comparison
`∀ x, cdf ν x ≤ cdf μ x` of distribution functions, is closed under mixing. The cdf of a mixture
`rho.bind K` is the `rho`-average of the cdfs of its components (`MeasureTheory.Measure.cdf_bind`),
so mixing two families that are ordered componentwise against one law gives ordered mixtures.
Mixing one stochastically increasing family against two ordered mixing laws also gives ordered
mixtures, since the cdf of a component is then a nonincreasing function of the parameter and the
usual order of the mixing laws compares the expectations of monotone functions.

For the convex order, pointwise comparison also passes to the mixture. Testing with the
norm shows that a finite first moment of the upper mixture suffices for both mixtures.

A Markov kernel `κ` is a measurable family of probability laws, and `κ ∘ₘ rho` is
`rho.bind κ`, so the cdf comparisons also apply to mixtures of kernels.

## Main results

* `MeasureTheory.Measure.cdf_bind_le_cdf_bind_of_ae`: mixtures of componentwise ordered families
  against a common law are ordered.
* `MeasureTheory.Measure.cdf_bind_le_cdf_bind_of_antitone`: a stochastically increasing family
  mixed against two ordered laws gives ordered mixtures.
* `TauCeti.ConvexOrderLE.bind`: mixing two families of measures in convex order against the
  same measure preserves convex order when the upper mixture has finite first moment.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorems 1.A.3(d),
  1.A.6 and 3.A.12(b).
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

namespace TauCeti

open MeasureTheory.Measure

/-- Convex order is preserved by mixing against a common measure. The upper mixture's
finite first moment bounds that of the lower mixture by testing with the norm. -/
theorem ConvexOrderLE.bind {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    (κ η : Kernel α ℝ) (h : ∀ᵐ a ∂ρ, ConvexOrderLE (κ a) (η a))
    (hη : Integrable id (η ∘ₘ ρ)) : ConvexOrderLE (κ ∘ₘ ρ) (η ∘ₘ ρ) := by
  have hK : AEMeasurable κ ρ := κ.aemeasurable
  have hL : AEMeasurable η ρ := η.aemeasurable
  refine convexOrderLE_def.mpr ⟨?_, hη, fun φ hφ h₁ h₂ ↦ ?_⟩
  · refine (Measure.integrable_comp_iff (κ := κ) continuous_id.aestronglyMeasurable).mpr
      ⟨h.mono fun _ ha ↦ ha.integrable_left, ?_⟩
    have hn := integrable_integral_norm_of_integrable_comp hη
    refine hn.mono_nonneg (aestronglyMeasurable_integral_bind hK
      continuous_norm.aestronglyMeasurable) (ae_of_all _ fun _ ↦ integral_nonneg fun x ↦
        norm_nonneg _) ?_
    exact h.mono fun _ ha ↦ ha.integral_le (convexOn_norm convex_univ)
      ha.integrable_left.norm ha.integrable_right.norm
  · rw [integral_bind hK h₁, integral_bind hL h₂]
    refine integral_mono_ae (integrable_integral_bind hK h₁) (integrable_integral_bind hL h₂) ?_
    filter_upwards [h, ae_integrable_of_integrable_comp h₁,
      ae_integrable_of_integrable_comp h₂] with a ha hκ hη'
    exact ha.integral_le hφ hκ hη'

end TauCeti
