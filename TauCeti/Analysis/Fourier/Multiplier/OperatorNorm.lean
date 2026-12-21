/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Norm
public import TauCeti.Analysis.Fourier.Multiplier.Extension

/-!
# Operator norms of Fourier multiplier realizations

For a finite exponent, the extended Fourier multiplier norm is exactly the operator norm
of any bounded realization on the full inverse Fourier core. Consequently optimal symbol
bounds compute the norms of concrete operators, including real restrictions obtained by
Gaussian complexification. The symbol may be operator-valued and need only be strongly
measurable on each vector.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace ContinuousLinearMap

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : V → X →L[ℂ] Y}

/-- A bounded realization on the full inverse Fourier core supplies a multiplier bound
with its own operator norm. The exponent may be infinite. -/
theorem fourierMultiplierBound_of_fourier
    (T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V))
    (hm : TauCeti.IsFourierSymbol volume m)
    (hT : ∀ (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (T (hap.toLp (𝓕⁻ a)) : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ (a ξ))) :
    TauCeti.FourierMultiplierBound p m ‖T‖₊ := by
  refine ⟨hm, fun {a} ha hap ↦ ?_⟩
  have heq := hT a ha hap
  refine ⟨(memLp_congr_ae heq).mp (Lp.memLp _), ?_⟩
  have hle := T.le_opENorm (hap.toLp (𝓕⁻ a))
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae heq,
    eLpNorm_congr_ae hap.coeFn_toLp] at hle
  simpa only [eNorm_eq_nnNorm] using hle

/-- For a finite exponent, the norm of any full-core realization equals the optimal
Fourier multiplier norm. No reflexivity or operator-norm measurability is required. -/
theorem opENorm_eq_fourierMultiplierNorm
    (T : Lp X p (volume : Measure V) →L[ℂ] Lp Y p (volume : Measure V))
    (hp : p ≠ ∞) (hm : TauCeti.IsFourierSymbol volume m)
    (hT : ∀ (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (T (hap.toLp (𝓕⁻ a)) : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ (a ξ))) :
    ‖T‖ₑ = TauCeti.fourierMultiplierNorm p m := by
  refine le_antisymm ?_ (T.fourierMultiplierBound_of_fourier hm hT).norm_le
  apply TauCeti.le_fourierMultiplierNorm_iff.mpr
  intro C hC
  obtain ⟨S, hnorm, _, huniq⟩ := TauCeti.exists_fourierMultiplier_extension hp
    (fun _ ha _ ↦ hm.integrable_apply ha)
    (fun _ ha hap ↦ (hC.memLp_and_eLpNorm_le ha hap).2)
  have heq : T = S := huniq T hT
  rw [heq, eNorm_eq_nnNorm]
  exact_mod_cast hnorm

end ContinuousLinearMap
