/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Lp
public import TauCeti.Analysis.Fourier.Multiplier.Complexification
public import TauCeti.Analysis.Fourier.Multiplier.OperatorNorm

/-!
# Riesz transforms on real Banach-valued Lp

A bounded Hilbert multiplier on the Gaussian complexification of a real Banach space
gives real regularized Riesz transforms in every unit direction. Their operator norms
are exactly the norm of the real Hilbert transform, independently of dimension and
the nonnegative regularization parameter.

The real operators are specified by intertwining the isometric real inclusions on all
of `Lᵖ`. Their complex companions act on the full inverse Fourier core. The theorem
applies to arbitrary real Banach fibres and finite exponents, without assuming UMD,
reflexivity or separability. Boundedness of the complex Hilbert realization is an
explicit input.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 2.1 and 5.5.
-/

public noncomputable section

open MeasureTheory TauCeti
open TauCeti.GaussianComplexification renaming ofRealLI → gaussianReal
open scoped ENNReal NNReal FourierTransform

namespace ContinuousLinearMap

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]

/-- Every real restriction of a bounded Gaussian-valued Hilbert multiplier gives
real regularized Riesz transforms with exactly its operator norm in each unit direction.
The complex Riesz realization is specified on all integrable frequency data whose
inverse transform belongs to `Lᵖ`; the real restriction is specified on every input. -/
theorem exists_real_regularizedRiesz_norm_eq
    (H : Lp X p (volume : Measure ℝ) →L[ℝ] Lp X p (volume : Measure ℝ))
    (T : Lp (GaussianComplexification p X) p (volume : Measure ℝ) →L[ℂ]
      Lp (GaussianComplexification p X) p (volume : Measure ℝ))
    (hT : ∀ (b : ℝ → GaussianComplexification p X) (_hb : Integrable b)
      (hbp : MemLp (𝓕⁻ b) p volume),
      (T (hbp.toLp (𝓕⁻ b)) : ℝ → GaussianComplexification p X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • b ξ))
    (hH : ∀ f, T ((gaussianReal (p := p)).compLpₗᵢ p volume f) =
      (gaussianReal (p := p)).compLpₗᵢ p volume (H f))
    (a : ℝ≥0) {v : V} (hv : ‖v‖ = 1) :
    ∃ (R : Lp (GaussianComplexification p X) p (volume : Measure V) →L[ℂ]
        Lp (GaussianComplexification p X) p (volume : Measure V))
      (A : Lp X p (volume : Measure V) →L[ℝ] Lp X p (volume : Measure V)),
      ‖A‖ = ‖H‖ ∧
      (∀ (b : V → GaussianComplexification p X) (_hb : Integrable b)
        (hbp : MemLp (𝓕⁻ b) p volume),
        (R (hbp.toLp (𝓕⁻ b)) : V → GaussianComplexification p X) =ᵐ[volume]
          𝓕⁻ (fun ξ ↦ a.regularizedRieszSymbol v ξ • b ξ)) ∧
      (∀ f, R ((gaussianReal (p := p)).compLpₗᵢ p volume f) =
        (gaussianReal (p := p)).compLpₗᵢ p volume (A f)) ∧
      ∀ (φ : SchwartzMap V ℝ) (u : X),
        (A ((φ.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ u)).toLp p volume) : V → X)
          =ᵐ[volume] fun x ↦
            (𝓕⁻ (fun ξ ↦ a.regularizedRieszSymbol v ξ *
              𝓕 (fun y : V ↦ (φ y : ℂ)) ξ) x).re • u := by
  have hm : IsFourierSymbol volume
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ •
        ContinuousLinearMap.id ℂ (GaussianComplexification p X)) := by
    refine isFourierSymbol_iff.mpr ⟨⟨1, .of_forall fun ξ ↦ ?_⟩, fun x ↦ ?_⟩
    · calc
        _ ≤ ‖rieszSymbol (1 : ℝ) ξ‖ * 1 := by
          rw [norm_smul]
          gcongr
          exact ContinuousLinearMap.norm_id_le
        _ ≤ 1 := by simpa using norm_rieszSymbol_le (1 : ℝ) ξ
    · simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] using
        (measurable_rieszSymbol (1 : ℝ)).aestronglyMeasurable.smul_const x
  have hbound := T.fourierMultiplierBound_of_fourier hm hT
  have hR := hbound.regularizedRiesz_of_hilbert (Fact.out : 1 ≤ p) a v
  have hv' : ‖v‖₊ = 1 := NNReal.coe_injective hv
  rw [hv', one_mul] at hR
  obtain ⟨R, A, _, hnormA, hcore, hA⟩ := hR.exists_extension_and_real_restriction
    (.of_forall fun ξ ↦ by simp)
  have hnorm : ‖R‖ₑ = ‖T‖ₑ := by
    rw [R.opENorm_eq_fourierMultiplierNorm (Fact.out : p ≠ ∞) hR.isFourierSymbol hcore,
      fourierMultiplierNorm_regularizedRiesz_eq_hilbert (Fact.out : 1 ≤ p) a hv,
      T.opENorm_eq_fourierMultiplierNorm (Fact.out : p ≠ ∞) hm hT]
  have hreal : ‖T‖ = ‖H‖ := T.norm_eq_of_ofRealLI_compLpₗᵢ_comm H hH
  refine ⟨R, A, ?_, hcore, (fun f ↦ (hA f).symm), ?_⟩
  · rw [hnormA, ← hreal]
    simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using
      congrArg ENNReal.toReal hnorm
  · exact A.apply_real_schwartz_smul_of_fourier R hcore (fun f ↦ (hA f).symm)
      (memLp_top_of_bound (a.measurable_regularizedRieszSymbol v).aestronglyMeasurable
        ‖v‖ (.of_forall (a.norm_regularizedRieszSymbol_le v)))

end ContinuousLinearMap
