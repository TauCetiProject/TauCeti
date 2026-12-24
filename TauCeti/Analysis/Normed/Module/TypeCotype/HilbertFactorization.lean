/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.HilbertFactorization
public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.GaussianSum.Comparison
import TauCeti.Analysis.Normed.Module.GaussianSum.ComplexCovariance
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Data.ENNReal.Mul

/-!
# Maurey's Hilbert factorization theorem

Every bounded operator from a space of Gaussian type two into a Banach space of Gaussian
cotype two factors through a Hilbert space. Its factorization cost is at most the product of
the two optimal Gaussian constants and the operator norm. We prove this over both the real
and complex fields, using real standard Gaussians and normalized circular Gaussians respectively.
The domain need not be complete. Zero spaces and the zero operator are included.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.3.2 and Proposition 7.3.4, pp. 89–94.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open TauCeti TauCeti.TypeCotype
open scoped ENNReal NNReal

namespace ContinuousLinearMap

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν]

private theorem norm_toLp_le_of_lawNorm_le (T : X →L[𝕜] Y) (hν : MemLp id 2 ν)
    {A B : ℝ≥0} (hA : tau X ν 2 2 ≤ A) (hB : cot Y ν 2 2 ≤ B)
    {k l : ℕ} (x : Fin k → X) (y : Fin l → X) (hxy : lawNorm ν 2 y ≤ lawNorm ν 2 x) :
    ‖WithLp.toLp 2 (fun j ↦ T (y j))‖ ≤ (A * B * ‖T‖₊ : ℝ≥0) * ‖WithLp.toLp 2 x‖ := by
  apply (ENNReal.ofReal_le_coe_mul_ofReal_iff (norm_nonneg _)).mp
  calc
    _ ≤ (B : ℝ≥0∞) * lawNorm ν 2 (fun j ↦ T (y j)) :=
      (hν.ofReal_norm_toLp_le_cot_mul (ne_top_of_le_ne_top ENNReal.coe_ne_top hB) _).trans
        (mul_le_mul' hB le_rfl)
    _ ≤ B * (‖T‖ₑ * lawNorm ν 2 y) := by
      gcongr
      simpa only [ofReal_norm, ContinuousLinearMap.coe_coe] using
        T.toLinearMap.lawNorm_comp_le (ν := ν) (s := 2) (fun z ↦ T.le_opNorm z) y
    _ ≤ B * (‖T‖ₑ * lawNorm ν 2 x) := by gcongr
    _ ≤ B * (‖T‖ₑ * ((A : ℝ≥0∞) * ENNReal.ofReal ‖WithLp.toLp 2 x‖)) := by
      gcongr
      exact (lawNorm_le_tau_mul x).trans (mul_le_mul' hA le_rfl)
    _ = _ := by simp only [ENNReal.coe_mul, eNorm_eq_nnNorm]; ring

variable [CompleteSpace Y]

private theorem factorsThroughHilbert_of_covariance (T : X →L[𝕜] Y) (hν : MemLp id 2 ν)
    (hcomp : ∀ (k l : ℕ) (x : Fin k → X) (y : Fin l → X),
      (∀ f : StrongDual 𝕜 X, ∑ j, ‖f (y j)‖ ^ 2 ≤ ∑ i, ‖f (x i)‖ ^ 2) →
        lawNorm ν 2 y ≤ lawNorm ν 2 x)
    (hA : tau X ν 2 2 ≠ ∞) (hB : cot Y ν 2 2 ≠ ∞) :
    T.FactorsThroughHilbert (tau X ν 2 2 * cot Y ν 2 2 * ‖T‖ₑ) := by
  let A := (tau X ν 2 2).toNNReal
  let B := (cot Y ν 2 2).toNNReal
  have hA' : (A : ℝ≥0∞) = tau X ν 2 2 := ENNReal.coe_toNNReal hA
  have hB' : (B : ℝ≥0∞) = cot Y ν 2 2 := ENNReal.coe_toNNReal hB
  suffices T.FactorsThroughHilbert (A * B * ‖T‖₊ : ℝ≥0) by
    simpa only [ENNReal.coe_mul, hA', hB', eNorm_eq_nnNorm] using this
  refine (factorsThroughHilbert_iff T (A * B * ‖T‖₊)).2 fun k l x y hxy ↦ ?_
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_toLp_le_of_lawNorm_le T hν hA'.ge hB'.ge x y (hcomp k l x y hxy)) 2
  simpa only [mul_pow, PiLp.norm_sq_eq_of_L2, WithLp.ofLp_toLp] using h

/-- **Maurey's factorization theorem over the reals.** For a standard real Gaussian law `g`, an
operator from a real normed space of Gaussian type two to a real Banach space of Gaussian
cotype two factors through a Hilbert space with cost at most the product of the optimal Gaussian
constants and its operator norm. -/
theorem factorsThroughHilbert_of_gaussian_type_two_of_cotype_two
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (T : X →L[ℝ] Y)
    {g : Measure ℝ} (hg : IsStandardGaussianLaw g)
    (hX : tau X g 2 2 ≠ ∞) (hY : cot Y g 2 2 ≠ ∞) :
    T.FactorsThroughHilbert (tau X g 2 2 * cot Y g 2 2 * ‖T‖ₑ) := by
  obtain rfl := isStandardGaussianLaw_iff_eq_gaussianReal.mp hg
  refine factorsThroughHilbert_of_covariance T
    (memLp_id_gaussianReal' 2 (by simp)) (fun k l x y hxy ↦ ?_) hX hY
  rw [lawNorm_gaussianReal_two, lawNorm_gaussianReal_two]
  exact ENNReal.ofReal_le_ofReal (gaussianSecondMoment_le_of_weakTwo_le y x
    (by simpa only [← Real.norm_eq_abs] using hxy))

/-- **Maurey's factorization theorem over the complexes.** For a standard complex Gaussian law
`g`, that is, normalized circular Gaussian coefficients, an operator from a complex space of
Gaussian type two to a complex Banach space of Gaussian cotype two factors through a complex
Hilbert space with the same product bound. -/
theorem factorsThroughHilbert_of_complexGaussian_type_two_of_cotype_two
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (T : X →L[ℂ] Y)
    {g : Measure ℂ} (hg : IsStandardGaussianLaw g)
    (hX : tau X g 2 2 ≠ ∞) (hY : cot Y g 2 2 ≠ ∞) :
    T.FactorsThroughHilbert (tau X g 2 2 * cot Y g 2 2 * ‖T‖ₑ) := by
  obtain rfl := isStandardGaussianLaw_iff_eq_properComplexGaussianScalar.mp hg
  refine factorsThroughHilbert_of_covariance T (hg.memLp_id (by simp))
    (fun k l x y hxy ↦ ?_) hX hY
  simpa only [lawNorm_def] using
    eLpNorm_complexGaussianSum_le_of_weakTwo_le y x hxy (p := 2) (by simp)

end ContinuousLinearMap
