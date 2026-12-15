/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Probability.Distributions.Gaussian.Complexification.Conjugation
import TauCeti.Analysis.Fourier.Multiplier.Conjugation

/-!
# Real Fourier multipliers and Gaussian complexification

A conjugate-symmetric scalar Fourier multiplier on the Gaussian complexification of a real
Banach space restricts to a unique real operator, with exactly the same operator norm.
The realization is specified on the full inverse Fourier image of integrable frequency data;
no smoothness, reflexivity or separability assumption is needed.

`FourierMultiplierBound.exists_extension_and_real_restriction` constructs the complex
realization and its real restriction from a core estimate. The real restriction is characterized
on every real `Lᵖ` input by the isometric inclusion into the Gaussian complexification. Thus
quantitative multiplier estimates pass to real targets without changing constants.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open TauCeti.GaussianComplexification renaming ofRealLI → gaussianReal
open scoped ENNReal NNReal FourierTransform

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)] {m : V → ℂ}

namespace ContinuousLinearMap

/-- A conjugate-symmetric scalar Fourier multiplier on Gaussian-valued `Lᵖ` has a unique
real restriction, with the same operator norm. -/
theorem existsUnique_real_restriction_of_fourier
    (T : Lp (GaussianComplexification p X) p (volume : Measure V) →L[ℂ]
      Lp (GaussianComplexification p X) p (volume : Measure V))
    (hT : ∀ (a : V → GaussianComplexification p X) (_ha : Integrable a)
      (hap : MemLp (𝓕⁻ a) p volume),
      (T (hap.toLp (𝓕⁻ a)) : V → GaussianComplexification p X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ m ξ • a ξ))
    (hm : ∀ᵐ ξ ∂volume, m (-ξ) = star (m ξ)) :
    ∃! A : Lp X p (volume : Measure V) →L[ℝ] Lp X p (volume : Measure V),
      (∀ f, (gaussianReal (p := p)).compLpₗᵢ p volume (A f) =
        T ((gaussianReal (p := p)).compLpₗᵢ p volume f)) ∧ ‖A‖ = ‖T‖ := by
  apply T.existsUnique_real_restriction_of_map_star
  apply T.apply_star_of_fourier (Fact.out : p ≠ ∞)
    (m := fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (GaussianComplexification p X)) hT
  filter_upwards [hm] with ξ hξ x
  simp [hξ, star_smul]

end ContinuousLinearMap

namespace TauCeti

/-- A multiplier core estimate for a conjugate-symmetric scalar symbol gives bounded complex
and real realizations with identical operator norms. The complex realization acts on the full
inverse Fourier core, and its restriction determines the real realization on every input. -/
theorem FourierMultiplierBound.exists_extension_and_real_restriction {C : ℝ≥0}
    (h : FourierMultiplierBound p
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (GaussianComplexification p X)) C)
    (hm : ∀ᵐ ξ ∂volume, m (-ξ) = star (m ξ)) :
    ∃ (T : Lp (GaussianComplexification p X) p (volume : Measure V) →L[ℂ]
        Lp (GaussianComplexification p X) p (volume : Measure V))
      (A : Lp X p (volume : Measure V) →L[ℝ] Lp X p (volume : Measure V)),
      ‖T‖ ≤ C ∧ ‖A‖ = ‖T‖ ∧
      (∀ (a : V → GaussianComplexification p X) (_ha : Integrable a)
        (hap : MemLp (𝓕⁻ a) p volume),
        (T (hap.toLp (𝓕⁻ a)) : V → GaussianComplexification p X) =ᵐ[volume]
          𝓕⁻ (fun ξ ↦ m ξ • a ξ)) ∧
      ∀ f, (gaussianReal (p := p)).compLpₗᵢ p volume (A f) =
        T ((gaussianReal (p := p)).compLpₗᵢ p volume f) := by
  obtain ⟨T, hnorm, hT, _⟩ := exists_fourierMultiplier_extension (Fact.out : p ≠ ∞)
    (fun _ ha _ ↦ h.isFourierSymbol.integrable_apply ha)
    (fun _ ha hap ↦ (h.memLp_and_eLpNorm_le ha hap).2)
  obtain ⟨A, ⟨hA, hnormA⟩, _⟩ := T.existsUnique_real_restriction_of_fourier hT hm
  exact ⟨T, A, hnorm, hnormA, hT, hA⟩

end TauCeti
