/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy

import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Analysis.PositiveDefinite.Kernel.NormRpow

/-!
# The distance-induced kernel and the energy distance

The distance-induced kernel `k₀(x, y) = (‖x‖ + ‖y‖ - ‖x - y‖) / 2` of a real inner product space
is positive semidefinite: it is the kernel obtained by centring the conditionally negative
semidefinite kernel `‖x - y‖` at the origin. The energy distance
`2 E‖X - Y‖ - E‖X - X'‖ - E‖Y - Y'‖` of two probability measures with finite first moments, and
more generally of two finite measures of equal total mass, is twice the squared maximum mean
discrepancy of this kernel, the first moments cancelling; in particular it is nonnegative. The
measure-theoretic statements assume `AEStronglyMeasurable id μ`, which holds for every measure
on a second-countable space with its Borel `σ`-algebra (`aestronglyMeasurable_id`).

## Main definitions

* `TauCeti.distanceKernel x y`: the distance-induced kernel `(‖x‖ + ‖y‖ - ‖x - y‖) / 2`.
* `TauCeti.energyDist μ ν`: the energy distance of two measures, as iterated integrals.

## Main results

* `TauCeti.posSemidef_distanceKernel`: the distance-induced kernel of a real inner product space
  is positive semidefinite.
* `TauCeti.integrable_kolmogorovFeature_distanceKernel`: the canonical feature map of the
  distance-induced kernel is integrable for a finite measure with a finite first moment.
* `TauCeti.energyDist_eq_two_mul_mmd_sq`: for finite measures of equal total mass, in particular
  probability measures, with finite first moments, the energy distance is twice the squared
  maximum mean discrepancy of the distance-induced kernel.
* `TauCeti.energyDist_nonneg`, `TauCeti.energyDist_eq_zero_iff_kernelMeanEmbedding_eq`: the
  energy distance is then nonnegative, and it vanishes exactly when the two kernel mean
  embeddings agree.

## References

* G. J. Székely, M. L. Rizzo, *Energy statistics: a class of statistics based on distances*,
  J. Statist. Plann. Inference 143 (2013), 1249–1272.
* D. Sejdinovic, B. Sriperumbudur, A. Gretton, K. Fukumizu, *Equivalence of distance-based and
  RKHS-based statistics in hypothesis testing*, Ann. Statist. 41 (2013), 2263–2291.
* C. Berg, J. P. R. Christensen, P. Ressel, *Harmonic Analysis on Semigroups*, Springer GTM 100,
  1984, Chapter 3, §2 (kernels centred at a point).
* The definitions, the bounds on the kernel and the cancellation of the first moments are adapted
  from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), files
  `CKSD/Geometry/Kernels/Distance.lean` and `CKSD/Geometry/Kernels/EnergyDistance.lean`.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti

section Kernel

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The **distance-induced kernel** `k₀(x, y) = (‖x‖ + ‖y‖ - ‖x - y‖) / 2`. -/
def distanceKernel (x y : E) : ℝ := (‖x‖ + ‖y‖ - ‖x - y‖) / 2

/-- The defining formula of the distance-induced kernel. -/
theorem distanceKernel_def (x y : E) : distanceKernel x y = (‖x‖ + ‖y‖ - ‖x - y‖) / 2 := (rfl)

/-- The distance-induced kernel is symmetric. -/
theorem distanceKernel_comm (x y : E) : distanceKernel x y = distanceKernel y x := by
  rw [distanceKernel_def, distanceKernel_def, norm_sub_rev, add_comm]

/-- On the diagonal the distance-induced kernel is the norm. -/
@[simp]
theorem distanceKernel_self (x : E) : distanceKernel x x = ‖x‖ := by
  simp [distanceKernel_def]

/-- The distance-induced kernel vanishes when its first argument is the origin. -/
@[simp]
theorem distanceKernel_zero_left (y : E) : distanceKernel 0 y = 0 := by
  simp [distanceKernel_def]

/-- The distance-induced kernel vanishes when its second argument is the origin. -/
@[simp]
theorem distanceKernel_zero_right (x : E) : distanceKernel x 0 = 0 := by
  simp [distanceKernel_def]

/-- The distance-induced kernel is nonnegative, by the triangle inequality. -/
theorem distanceKernel_nonneg (x y : E) : 0 ≤ distanceKernel x y := by
  rw [distanceKernel_def]
  linarith [norm_sub_le x y]

/-- The distance-induced kernel is at most the norm of its first argument. -/
theorem distanceKernel_le_left (x y : E) : distanceKernel x y ≤ ‖x‖ := by
  rw [distanceKernel_def]
  linarith [norm_sub_norm_le y x, norm_sub_rev x y]

/-- The distance-induced kernel is at most the norm of its second argument. -/
theorem distanceKernel_le_right (x y : E) : distanceKernel x y ≤ ‖y‖ := by
  rw [distanceKernel_comm]
  exact distanceKernel_le_left y x

/-- The distance-induced kernel is jointly continuous. -/
theorem continuous_distanceKernel :
    Continuous (Function.uncurry (distanceKernel : E → E → ℝ)) := by
  simp only [Function.uncurry_def, distanceKernel_def]
  fun_prop

/-- The **distance-induced kernel** of a real inner product space is positive semidefinite: it is
half of the kernel obtained by centring the conditionally negative semidefinite kernel `‖x - y‖`
at the origin. -/
theorem posSemidef_distanceKernel [InnerProductSpace ℝ E] :
    Matrix.PosSemidef (distanceKernel : E → E → ℝ) := by
  have hcnd := Matrix.condNegSemidef_norm_sub_rpow (SeparationQuotient.mk : E → _)
    (α := 1) zero_le_one one_le_two
  have hpsd := ((hcnd.isHermitian.condNegSemidef_iff_posSemidef_centered 0).1 hcnd).smul
    (a := (2⁻¹ : ℝ)) (by norm_num)
  have hn (a : E) : ‖SeparationQuotient.mk a‖ = ‖a‖ := SeparationQuotient.norm_mk a
  refine (congrArg Matrix.PosSemidef ?_).mpr hpsd
  ext x y
  simp only [Matrix.smul_apply, Matrix.of_apply, Real.rpow_one,
    ← SeparationQuotient.mk_sub, hn, sub_zero, zero_sub, norm_neg, sub_self, norm_zero,
    smul_eq_mul, distanceKernel_def]
  ring

end Kernel

section EnergyDist

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]

/-- The **energy distance** `2 E‖X - Y‖ - E‖X - X'‖ - E‖Y - Y'‖` of two measures, for independent
`X, X'` with law `μ` and `Y, Y'` with law `ν`, written with iterated integrals. It is meaningful
for probability measures with finite first moments. -/
def energyDist (μ ν : Measure E) : ℝ :=
  2 * ∫ x, ∫ y, ‖x - y‖ ∂ν ∂μ - ∫ x, ∫ x', ‖x - x'‖ ∂μ ∂μ - ∫ y, ∫ y', ‖y - y'‖ ∂ν ∂ν

/-- The defining formula of the energy distance. -/
theorem energyDist_def (μ ν : Measure E) :
    energyDist μ ν =
      2 * ∫ x, ∫ y, ‖x - y‖ ∂ν ∂μ - ∫ x, ∫ x', ‖x - x'‖ ∂μ ∂μ - ∫ y, ∫ y', ‖y - y'‖ ∂ν ∂ν :=
  (rfl)

/-- The energy distance of a measure to itself is `0`. -/
@[simp]
theorem energyDist_self (μ : Measure E) : energyDist μ μ = 0 := by
  rw [energyDist_def]
  ring

end EnergyDist

section MeanDistance

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] {μ ν : Measure E}
  [IsFiniteMeasure μ]

/-- The distance to a point `y` is integrable for a finite measure with a finite first moment, and
its integral is at most `E‖X‖ + μ(E) ‖y‖`. -/
private theorem integrable_norm_sub_and_integral_le (hμ : Integrable (fun x ↦ ‖x‖) μ)
    (hμm : AEStronglyMeasurable id μ) (y : E) :
    Integrable (fun x ↦ ‖y - x‖) μ ∧
      ∫ x, ‖y - x‖ ∂μ ≤ ∫ x, ‖x‖ ∂μ + μ.real Set.univ * ‖y‖ := by
  have hadd : Integrable (fun x ↦ ‖x‖ + ‖y‖) μ := hμ.add (integrable_const _)
  have hle (x : E) : ‖y - x‖ ≤ ‖x‖ + ‖y‖ := (norm_sub_le y x).trans_eq (add_comm _ _)
  have hint : Integrable (fun x ↦ ‖y - x‖) μ :=
    hadd.mono' ((by fun_prop : Continuous fun x : E ↦ ‖y - x‖).comp_aestronglyMeasurable hμm)
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hle x)
  refine ⟨hint, (integral_mono hint hadd hle).trans_eq ?_⟩
  rw [integral_add hμ (integrable_const _), integral_const, smul_eq_mul]

/-- The mean distance `y ↦ ∫ ‖y - x‖ ∂μ` to a finite measure with a finite first moment is
continuous: it is Lipschitz with constant `μ(E)`. -/
private theorem continuous_integral_norm_sub (hμ : Integrable (fun x ↦ ‖x‖) μ)
    (hμm : AEStronglyMeasurable id μ) : Continuous fun y ↦ ∫ x, ‖y - x‖ ∂μ := by
  refine (LipschitzWith.of_dist_le_mul (K := (μ.real Set.univ).toNNReal) fun y y' ↦ ?_).continuous
  rw [Real.coe_toNNReal _ measureReal_nonneg, Real.dist_eq]
  calc |∫ x, ‖y - x‖ ∂μ - ∫ x, ‖y' - x‖ ∂μ|
      = |∫ x, (‖y - x‖ - ‖y' - x‖) ∂μ| := by
        rw [integral_sub (integrable_norm_sub_and_integral_le hμ hμm y).1
          (integrable_norm_sub_and_integral_le hμ hμm y').1]
    _ ≤ ∫ x, |‖y - x‖ - ‖y' - x‖| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _, dist y y' ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
          (ae_of_all _ fun x ↦ (abs_norm_sub_norm_le _ _).trans_eq (by
            rw [sub_sub_sub_cancel_right, dist_eq_norm]))
    _ = μ.real Set.univ * dist y y' := by rw [integral_const, smul_eq_mul]

/-- For finite measures `μ` and `ν` with finite first moments, the iterated integral of the
distance-induced kernel is `(ν(E) E_μ‖X‖ + μ(E) E_ν‖Y‖ - ∫∫ ‖y - x‖ dμ dν) / 2`. -/
private theorem integral_integral_distanceKernel [IsFiniteMeasure ν]
    (hμ : Integrable (fun x ↦ ‖x‖) μ) (hμm : AEStronglyMeasurable id μ)
    (hν : Integrable (fun x ↦ ‖x‖) ν) (hνm : AEStronglyMeasurable id ν) :
    ∫ y, ∫ x, distanceKernel x y ∂μ ∂ν =
      (ν.real Set.univ * ∫ x, ‖x‖ ∂μ + μ.real Set.univ * ∫ y, ‖y‖ ∂ν -
        ∫ y, ∫ x, ‖y - x‖ ∂μ ∂ν) / 2 := by
  have hinner (y : E) : ∫ x, distanceKernel x y ∂μ =
      (∫ x, ‖x‖ ∂μ + μ.real Set.univ * ‖y‖ - ∫ x, ‖y - x‖ ∂μ) / 2 := by
    have hadd : Integrable (fun x ↦ ‖x‖ + ‖y‖) μ := hμ.add (integrable_const _)
    simp only [distanceKernel_def, norm_sub_rev _ y]
    rw [integral_div, integral_sub hadd (integrable_norm_sub_and_integral_le hμ hμm y).1,
      integral_add hμ (integrable_const _), integral_const, smul_eq_mul]
  have hadd : Integrable (fun y ↦ ∫ x, ‖x‖ ∂μ + μ.real Set.univ * ‖y‖) ν :=
    (integrable_const _).add (hν.const_mul _)
  have hmean : Integrable (fun y ↦ ∫ x, ‖y - x‖ ∂μ) ν :=
    hadd.mono' ((continuous_integral_norm_sub hμ hμm).comp_aestronglyMeasurable hνm)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact (integrable_norm_sub_and_integral_le hμ hμm y).2)
  simp only [hinner]
  rw [integral_div, integral_sub hadd hmean,
    integral_add (integrable_const _) (hν.const_mul _), integral_const,
    integral_const_mul, smul_eq_mul]

end MeanDistance

section MMD

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The canonical feature map `Φ` of the distance-induced kernel is integrable for a finite
measure `μ` with a finite first moment for which the identity is almost everywhere strongly
measurable (as it is on a second-countable space with its Borel `σ`-algebra): `Φ` is continuous
and `‖Φ x‖ = √‖x‖ ≤ 1 + ‖x‖`. -/
theorem integrable_kolmogorovFeature_distanceKernel (hμ : Integrable (fun x ↦ ‖x‖) μ)
    (hμm : AEStronglyMeasurable id μ) :
    Integrable (posSemidef_distanceKernel (E := E)).kolmogorovFeature μ := by
  rw [Matrix.PosSemidef.integrable_kolmogorovFeature_iff _
    (((posSemidef_distanceKernel (E := E)).continuous_kolmogorovFeature
      continuous_distanceKernel).comp_aestronglyMeasurable hμm)]
  simp only [RCLike.re_to_real, distanceKernel_self]
  refine ((integrable_const (1 : ℝ)).add hμ).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hμ.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply, Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [norm_nonneg x]⟩

/-- For finite measures of equal total mass with finite first moments, in particular for
probability measures with finite first moments, the **energy distance** is twice the squared
maximum mean discrepancy of the distance-induced kernel: the first moments cancel. The identity
is assumed almost everywhere strongly measurable for both measures, as it is on a
second-countable space with its Borel `σ`-algebra. -/
theorem energyDist_eq_two_mul_mmd_sq (h : μ Set.univ = ν Set.univ)
    (hμ : Integrable (fun x ↦ ‖x‖) μ) (hμm : AEStronglyMeasurable id μ)
    (hν : Integrable (fun x ↦ ‖x‖) ν) (hνm : AEStronglyMeasurable id ν) :
    energyDist μ ν = 2 * (posSemidef_distanceKernel (E := E)).mmd μ ν ^ 2 := by
  have hreal : μ.real Set.univ = ν.real Set.univ := congrArg ENNReal.toReal h
  rw [Matrix.PosSemidef.mmd_def, norm_sub_rev,
    Matrix.PosSemidef.norm_kernelMeanEmbedding_sub_sq _
      (integrable_kolmogorovFeature_distanceKernel hν hνm)
      (integrable_kolmogorovFeature_distanceKernel hμ hμm),
    integral_integral_distanceKernel hν hνm hν hνm,
    integral_integral_distanceKernel hν hνm hμ hμm,
    integral_integral_distanceKernel hμ hμm hμ hμm, energyDist_def, hreal]
  ring

/-- The energy distance of finite measures of equal total mass with finite first moments is
nonnegative. -/
theorem energyDist_nonneg (h : μ Set.univ = ν Set.univ)
    (hμ : Integrable (fun x ↦ ‖x‖) μ) (hμm : AEStronglyMeasurable id μ)
    (hν : Integrable (fun x ↦ ‖x‖) ν) (hνm : AEStronglyMeasurable id ν) :
    0 ≤ energyDist μ ν := by
  rw [energyDist_eq_two_mul_mmd_sq h hμ hμm hν hνm]
  positivity

/-- The energy distance of finite measures of equal total mass with finite first moments
vanishes exactly when their kernel mean embeddings for the distance-induced kernel agree. -/
theorem energyDist_eq_zero_iff_kernelMeanEmbedding_eq (h : μ Set.univ = ν Set.univ)
    (hμ : Integrable (fun x ↦ ‖x‖) μ) (hμm : AEStronglyMeasurable id μ)
    (hν : Integrable (fun x ↦ ‖x‖) ν) (hνm : AEStronglyMeasurable id ν) :
    energyDist μ ν = 0 ↔
      (posSemidef_distanceKernel (E := E)).kernelMeanEmbedding μ =
        (posSemidef_distanceKernel (E := E)).kernelMeanEmbedding ν := by
  rw [energyDist_eq_two_mul_mmd_sq h hμ hμm hν hνm, ← Matrix.PosSemidef.mmd_eq_zero_iff]
  simp

end MMD

end TauCeti
