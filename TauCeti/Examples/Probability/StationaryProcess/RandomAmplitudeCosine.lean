/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.StationaryProcess.Periodogram
public import TauCeti.Probability.StationaryProcess.ExpectedPeriodogram

/-!
# A cosine with random amplitudes

Let `A` and `B` be centred, uncorrelated random variables of variance `1`. The process
`Z t = A cos (2πνt) + B sin (2πνt)` has covariance `cos (2πντ)`, the autocovariance of the family
`(cos (2πνt), sin (2πνt))` in `ℂ²` (`TauCeti.Examples.randomPhaseCosine`). So the two have the same
spectral measure, half a unit of mass at each of `ν` and `-ν`, although one is a random process and
the other a deterministic curve. The expected periodogram of `Z` is that of the curve.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace TauCeti.Examples

open HigherPoleTauberian

variable {Ω : Type*} {A B : Ω → ℝ}

variable (A B) in
/-- The cosine of frequency `ν` with random amplitudes `A` and `B` in its two quadratures. -/
def randomAmplitudeCosine (ν t : ℝ) (ω : Ω) : ℝ :=
  A ω * Real.cos (2 * π * ν * t) + B ω * Real.sin (2 * π * ν * t)

theorem randomAmplitudeCosine_apply (ν t : ℝ) (ω : Ω) :
    randomAmplitudeCosine A B ν t ω =
      A ω * Real.cos (2 * π * ν * t) + B ω * Real.sin (2 * π * ν * t) :=
  (rfl)

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- With almost everywhere strongly measurable amplitudes the process is jointly measurable. -/
theorem aestronglyMeasurable_uncurry_randomAmplitudeCosine
    (hA : AEStronglyMeasurable A P) (hB : AEStronglyMeasurable B P) (ν : ℝ) :
    AEStronglyMeasurable (Function.uncurry (randomAmplitudeCosine A B ν)) (volume.prod P) := by
  have hcos : Continuous fun t : ℝ ↦ Real.cos (2 * π * ν * t) := by fun_prop
  have hsin : Continuous fun t : ℝ ↦ Real.sin (2 * π * ν * t) := by fun_prop
  exact (hA.comp_snd.mul hcos.aestronglyMeasurable.comp_fst).add
    (hB.comp_snd.mul hsin.aestronglyMeasurable.comp_fst)

/-- The process of random amplitudes in `L²` is a second-order field. -/
theorem isSecondOrderField_randomAmplitudeCosine (hA : MemLp A 2 P) (hB : MemLp B 2 P) (ν : ℝ) :
    IsSecondOrderField (randomAmplitudeCosine A B ν) P :=
  isSecondOrderField_iff.2 fun _ ↦ (hA.mul_const _).add (hB.mul_const _)

variable [IsFiniteMeasure P]

/-- For uncorrelated amplitudes of variance `1` the covariance is a cosine of the lag. -/
theorem covariance_randomAmplitudeCosine (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hvA : Var[A; P] = 1) (hvB : Var[B; P] = 1) (hAB : cov[A, B; P] = 0) (ν s t : ℝ) :
    cov[randomAmplitudeCosine A B ν s, randomAmplitudeCosine A B ν t; P] =
      Real.cos (2 * π * ν * (s - t)) := by
  have hBA : cov[B, A; P] = 0 := by rw [covariance_comm, hAB]
  have hadd (r : ℝ) : randomAmplitudeCosine A B ν r =
      (fun ω ↦ A ω * Real.cos (2 * π * ν * r)) + fun ω ↦ B ω * Real.sin (2 * π * ν * r) :=
    funext (randomAmplitudeCosine_apply ν r)
  rw [hadd, hadd, covariance_add_left (hA.mul_const _) (hB.mul_const _)
      ((hA.mul_const _).add (hB.mul_const _)),
    covariance_add_right (hA.mul_const _) (hA.mul_const _) (hB.mul_const _),
    covariance_add_right (hB.mul_const _) (hA.mul_const _) (hB.mul_const _)]
  simp only [covariance_mul_const_left, covariance_mul_const_right, hAB, hBA,
    covariance_self hA.aestronglyMeasurable.aemeasurable,
    covariance_self hB.aestronglyMeasurable.aemeasurable, hvA, hvB, mul_sub, Real.cos_sub]
  ring

/-- With centred amplitudes the process is centred. -/
theorem integral_randomAmplitudeCosine (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hmA : P[A] = 0) (hmB : P[B] = 0) (ν t : ℝ) : P[randomAmplitudeCosine A B ν t] = 0 := by
  simp only [randomAmplitudeCosine_apply]
  rw [integral_add ((hA.integrable one_le_two).mul_const _)
    ((hB.integrable one_le_two).mul_const _), integral_mul_const, integral_mul_const, hmA, hmB]
  simp

/-- Centred, uncorrelated amplitudes of variance `1` give a second-order stationary process. -/
theorem isSecondOrderStationary_randomAmplitudeCosine (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hmA : P[A] = 0) (hmB : P[B] = 0) (hvA : Var[A; P] = 1) (hvB : Var[B; P] = 1)
    (hAB : cov[A, B; P] = 0) (ν : ℝ) :
    IsSecondOrderStationary (randomAmplitudeCosine A B ν) P := by
  have hmean := integral_randomAmplitudeCosine hA hB hmA hmB ν
  refine isSecondOrderStationary_iff.2 ⟨isSecondOrderField_randomAmplitudeCosine hA hB ν,
    fun s t ↦ by rw [hmean, hmean], fun s t h ↦ ?_⟩
  simp only [covariance_randomAmplitudeCosine hA hB hvA hvB hAB, add_sub_add_right_eq_sub]

/-- The stationary covariance is `cos (2πντ)`. -/
theorem stationaryCov_randomAmplitudeCosine (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hvA : Var[A; P] = 1) (hvB : Var[B; P] = 1) (hAB : cov[A, B; P] = 0) (ν τ : ℝ) :
    stationaryCov (randomAmplitudeCosine A B ν) P τ = Real.cos (2 * π * ν * τ) := by
  rw [stationaryCov_def, covariance_randomAmplitudeCosine hA hB hvA hvB hAB, sub_zero]

/-- The spectral measure has two atoms of mass `1 / 2`, at `ν` and `-ν`, coincident when
`ν = 0`. -/
theorem spectralMeasure_randomAmplitudeCosine (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hvA : Var[A; P] = 1) (hvB : Var[B; P] = 1) (hAB : cov[A, B; P] = 0) (ν : ℝ) :
    spectralMeasure (isSecondOrderField_randomAmplitudeCosine hA hB ν).centeredLp =
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac ν + Measure.dirac (-ν)) := by
  rw [← spectralMeasure_randomPhaseCosine, spectralMeasure_def, spectralMeasure_def]
  congr 1 with τ
  rw [autocov_def, autocov_def, IsSecondOrderField.inner_centeredLp,
    covariance_randomAmplitudeCosine hA hB hvA hvB hAB, inner_randomPhaseCosine, sub_neg_eq_add,
    zero_add, sub_zero, mul_neg, Real.cos_neg]

/-- The expected periodogram of the process is the mean of the Fejér kernels centred at the two
spectral lines. -/
theorem integral_periodogram_randomAmplitudeCosine (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hmA : P[A] = 0) (hmB : P[B] = 0) (hvA : Var[A; P] = 1) (hvB : Var[B; P] = 1)
    (hAB : cov[A, B; P] = 0) (ν T ξ : ℝ) :
    ∫ ω, periodogram (fun t ↦ (randomAmplitudeCosine A B ν t ω : ℂ)) T ξ ∂P =
      (squaredSinc (π * T) (ν - ξ) + squaredSinc (π * T) (-ν - ξ)) / 2 := by
  have hZ := isSecondOrderStationary_randomAmplitudeCosine hA hB hmA hmB hvA hvB hAB ν
  have hc : IsMeanSquareContinuous (randomAmplitudeCosine A B ν) P := by
    rw [hZ.isMeanSquareContinuous_iff_continuousAt,
      funext (stationaryCov_randomAmplitudeCosine hA hB hvA hvB hAB ν)]
    exact Continuous.continuousAt (by fun_prop)
  have h := hZ.periodogram_centeredLp hc (aestronglyMeasurable_uncurry_randomAmplitudeCosine
    hA.aestronglyMeasurable hB.aestronglyMeasurable ν) T ξ
  simp only [integral_randomAmplitudeCosine hA hB hmA hmB, sub_zero] at h
  rw [← h, ← periodogram_randomPhaseCosine,
    hZ.isInnerStationary_centeredLp.periodogram_eq_integral_squaredSinc
      (hZ.continuousAt_centeredLp_zero_iff.2 hc),
    (isInnerStationary_randomPhaseCosine ν).periodogram_eq_integral_squaredSinc
      (continuous_randomPhaseCosine ν).continuousAt,
    spectralMeasure_randomAmplitudeCosine hA hB hvA hvB hAB, spectralMeasure_randomPhaseCosine]

-- Independent standard Gaussian amplitudes satisfy the hypotheses.
example (ν T ξ : ℝ) :
    ∫ ω, periodogram (fun t ↦ (randomAmplitudeCosine Prod.fst Prod.snd ν t ω : ℂ)) T ξ
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (squaredSinc (π * T) (ν - ξ) + squaredSinc (π * T) (-ν - ξ)) / 2 := by
  have h2 : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hA : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    h2.comp_measurePreserving measurePreserving_fst
  have hB : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    h2.comp_measurePreserving measurePreserving_snd
  refine integral_periodogram_randomAmplitudeCosine hA hB ?_ ?_ ?_ ?_ ?_ ν T ξ
  · simp [integral_fun_fst (fun x : ℝ ↦ x)]
  · simp [integral_fun_snd (fun x : ℝ ↦ x)]
  · simpa using measurePreserving_fst.variance_fun_comp
      (μ := (gaussianReal 0 1).prod (gaussianReal 0 1)) (ν := gaussianReal 0 1) aemeasurable_id
  · simpa using measurePreserving_snd.variance_fun_comp
      (μ := (gaussianReal 0 1).prod (gaussianReal 0 1)) (ν := gaussianReal 0 1) aemeasurable_id
  · exact (indepFun_prod (mX := measurable_id) (mY := measurable_id)).covariance_eq_zero hA hB

end TauCeti.Examples
