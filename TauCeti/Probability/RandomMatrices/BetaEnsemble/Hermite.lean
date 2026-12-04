/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.BetaGas.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The Hermite beta ensemble

For a real parameter `β > 0` and a size `n`, the Hermite (Gaussian) beta ensemble is the
probability measure on `Fin n → ℝ` whose density with respect to Lebesgue measure is proportional
to the weight
`exp (-(β n / 4) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ| ^ β`.
This is the normalization of Anderson–Guionnet–Zeitouni, Theorem 2.5.2, rescaled by `√n`: for
`β = 1, 2` that theorem identifies it with the unordered eigenvalue law of the GOE and GUE whose
off-diagonal entries have variance `1 / n`. Its logarithmic gradient is `β n` times the drift
`n⁻¹ ∑_{j ≠ i} (xᵢ - xⱼ)⁻¹ - xᵢ / 2` of the Ornstein–Uhlenbeck version of Dyson Brownian motion
with parameter `β`, which is why it is the candidate invariant law of that system. Neither
identification is proved in this file; the gradient identity and the resulting symmetry of the
Ornstein–Uhlenbeck Dyson generator are in
`TauCeti.Probability.DysonBrownianMotion.GeneratorSymmetry`.

The ensemble is defined as the beta gas `TauCeti.Probability.betaGas` of the quadratic potential
`x² / 2`, and so are its weight, partition function and density; the general beta gas API applies
to them directly (`TauCeti.Probability.betaGasWeight_sq_div_two`,
`TauCeti.Probability.betaGas_sq_div_two`). In particular the weight is the Gaussian factor times
the `β`-th power of the absolute Vandermonde determinant, and the ensemble is invariant under
permutations of the coordinates. The quadratic potential grows faster than every multiple of
`log |x|`, so for every `β > 0` and every `n` the weight is integrable, its integral, the partition
function, is positive, and the ensemble is a probability measure, without the explicit value of
the partition function (the Gaussian Selberg integral). For `n = 1` the ensemble is the centred
Gaussian of variance `2 / β`.

## Main definitions

* `TauCeti.Probability.hermiteBetaWeight`: the unnormalized weight.
* `TauCeti.Probability.hermiteBetaPartition`: its integral, the partition function.
* `TauCeti.Probability.hermiteBetaPDFReal`, `TauCeti.Probability.hermiteBetaPDF`: the normalized
  density, real- and `ℝ≥0∞`-valued.
* `TauCeti.Probability.hermiteBetaEnsemble`: the measure with that density.

## Main results

* `TauCeti.Probability.betaGas_sq_div_two`: the ensemble is the beta gas of the quadratic
  potential `x² / 2`.
* `TauCeti.Probability.hermiteBetaWeight_def`: the weight in the Hermite normalization.
* `TauCeti.Probability.integrable_hermiteBetaWeight` and
  `TauCeti.Probability.hermiteBetaPartition_pos`: the partition function is finite and positive.
* `TauCeti.Probability.isProbabilityMeasure_hermiteBetaEnsemble`.
* `TauCeti.Probability.hermiteBetaEnsemble_zero_left`: for `β = 0` and `n ≠ 0` the ensemble is
  the zero measure.
* `TauCeti.Probability.hermiteBetaEnsemble_one_map_eval_zero`: for `n = 1` the ensemble is
  `gaussianReal 0 (2 / β)`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §2.5 and §4.5.1.
* I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830–5847.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {β : ℝ} {n : ℕ}

/-! ### The weight -/

/-- The **unnormalized Hermite beta weight** `exp (-(β n / 4) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ| ^ β` on
`Fin n → ℝ`: the beta gas weight of the quadratic potential `x² / 2`. -/
def hermiteBetaWeight (β : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  betaGasWeight (fun y ↦ y ^ 2 / 2) β n x

/-- The beta gas weight of the quadratic potential `x² / 2` is the Hermite beta weight. -/
theorem betaGasWeight_sq_div_two (β : ℝ) (n : ℕ) :
    betaGasWeight (fun x ↦ x ^ 2 / 2) β n = hermiteBetaWeight β n := (rfl)

/-- Defining formula for `TauCeti.Probability.hermiteBetaWeight`, in the Hermite
normalization. -/
theorem hermiteBetaWeight_def (β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    hermiteBetaWeight β n x =
      rexp (-(β * n / 4) * ∑ i, x i ^ 2) * ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β := by
  rw [← betaGasWeight_sq_div_two, betaGasWeight_def, ← Finset.sum_div]
  ring_nf

/-- For `β > 0` the Hermite beta weight is integrable: the quadratic potential satisfies the
logarithmic growth condition of `TauCeti.Probability.integrable_betaGasWeight`. -/
theorem integrable_hermiteBetaWeight (hβ : 0 < β) (n : ℕ) :
    Integrable (hermiteBetaWeight β n) := by
  have hc : 2 < β * max 2 (2 / β + 1) := by
    calc 2 < β * (2 / β + 1) := by rw [mul_add, mul_div_cancel₀ _ hβ.ne']; linarith
      _ ≤ β * max 2 (2 / β + 1) := by gcongr; exact le_max_right _ _
  have hV : Continuous fun x : ℝ ↦ x ^ 2 / 2 := by fun_prop
  exact integrable_betaGasWeight hV.lowerSemicontinuous (le_max_left _ _) hc
    (tendsto_sq_div_two_div_log_abs.eventually_ge_atTop _) n

/-! ### The partition function and the normalized density -/

/-- The **partition function** of the Hermite beta ensemble, the integral of
`TauCeti.Probability.hermiteBetaWeight` over `Fin n → ℝ`. -/
def hermiteBetaPartition (β : ℝ) (n : ℕ) : ℝ :=
  betaGasPartition (fun x ↦ x ^ 2 / 2) β n

/-- The partition function of the quadratic potential `x² / 2` is the Hermite one. -/
theorem betaGasPartition_sq_div_two (β : ℝ) (n : ℕ) :
    betaGasPartition (fun x ↦ x ^ 2 / 2) β n = hermiteBetaPartition β n := (rfl)

/-- Defining formula for `TauCeti.Probability.hermiteBetaPartition`. -/
theorem hermiteBetaPartition_def (β : ℝ) (n : ℕ) :
    hermiteBetaPartition β n = ∫ x, hermiteBetaWeight β n x := by
  rw [← betaGasPartition_sq_div_two, betaGasPartition_def, betaGasWeight_sq_div_two]

/-- For `β > 0` the partition function of the Hermite beta ensemble is positive. -/
theorem hermiteBetaPartition_pos (hβ : 0 < β) (n : ℕ) : 0 < hermiteBetaPartition β n :=
  betaGasPartition_pos (integrable_hermiteBetaWeight hβ n)

/-- The one-point Hermite beta weight is the Gaussian factor `exp (-β x² / 4)`. -/
@[simp]
theorem hermiteBetaWeight_one (β : ℝ) (x : Fin 1 → ℝ) :
    hermiteBetaWeight β 1 x = rexp (-(β / 4) * x 0 ^ 2) := by
  rw [← betaGasWeight_sq_div_two, betaGasWeight_one]
  ring_nf

/-- The partition function of the one-point Hermite beta ensemble is `√(4π / β)`. -/
@[simp]
theorem hermiteBetaPartition_one (β : ℝ) : hermiteBetaPartition β 1 = √(4 * π / β) := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (g := fun y ↦ rexp (-(β / 4) * y ^ 2))
  rw [integral_gaussian, div_div_eq_mul_div, mul_comm π 4] at h
  rw [hermiteBetaPartition_def, funext (hermiteBetaWeight_one β)]
  exact h

/-- The **normalized Hermite beta density**, the weight divided by the partition function. -/
def hermiteBetaPDFReal (β : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  betaGasPDFReal (fun y ↦ y ^ 2 / 2) β n x

/-- The normalized density of the quadratic potential `x² / 2` is the Hermite one. -/
theorem betaGasPDFReal_sq_div_two (β : ℝ) (n : ℕ) :
    betaGasPDFReal (fun x ↦ x ^ 2 / 2) β n = hermiteBetaPDFReal β n := (rfl)

/-- Defining formula for `TauCeti.Probability.hermiteBetaPDFReal`. -/
theorem hermiteBetaPDFReal_def (β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    hermiteBetaPDFReal β n x = (hermiteBetaPartition β n)⁻¹ * hermiteBetaWeight β n x := by
  rw [← betaGasPDFReal_sq_div_two, betaGasPDFReal_def, betaGasPartition_sq_div_two,
    betaGasWeight_sq_div_two]

/-- The `ℝ≥0∞`-valued normalized Hermite beta density. -/
def hermiteBetaPDF (β : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  betaGasPDF (fun y ↦ y ^ 2 / 2) β n x

/-- The `ℝ≥0∞`-valued density of the quadratic potential `x² / 2` is the Hermite one. -/
theorem betaGasPDF_sq_div_two (β : ℝ) (n : ℕ) :
    betaGasPDF (fun x ↦ x ^ 2 / 2) β n = hermiteBetaPDF β n := (rfl)

/-- Defining formula for `TauCeti.Probability.hermiteBetaPDF`. -/
theorem hermiteBetaPDF_def (β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    hermiteBetaPDF β n x = ENNReal.ofReal (hermiteBetaPDFReal β n x) := by
  rw [← betaGasPDF_sq_div_two, betaGasPDF_def, betaGasPDFReal_sq_div_two]

/-! ### The ensemble -/

/-- The **Hermite beta ensemble** of size `n` and parameter `β`: the measure on `Fin n → ℝ` with
density `TauCeti.Probability.hermiteBetaPDF β n` with respect to Lebesgue measure, the beta gas
of the quadratic potential `x² / 2`. It is a probability measure for `β > 0`
(`TauCeti.Probability.isProbabilityMeasure_hermiteBetaEnsemble`). -/
def hermiteBetaEnsemble (β : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  betaGas (fun x ↦ x ^ 2 / 2) β n

/-- **The Hermite beta ensemble is the beta gas of the quadratic potential** `x² / 2`. -/
theorem betaGas_sq_div_two (β : ℝ) (n : ℕ) :
    betaGas (fun x ↦ x ^ 2 / 2) β n = hermiteBetaEnsemble β n := (rfl)

/-- Defining formula for `TauCeti.Probability.hermiteBetaEnsemble`. -/
theorem hermiteBetaEnsemble_def (β : ℝ) (n : ℕ) :
    hermiteBetaEnsemble β n = volume.withDensity (hermiteBetaPDF β n) := by
  rw [← betaGas_sq_div_two, betaGas_def, betaGasPDF_sq_div_two]

/-- For `β > 0` the Hermite beta ensemble is a probability measure. -/
theorem isProbabilityMeasure_hermiteBetaEnsemble (hβ : 0 < β) (n : ℕ) :
    IsProbabilityMeasure (hermiteBetaEnsemble β n) :=
  isProbabilityMeasure_betaGas (integrable_hermiteBetaWeight hβ n)

/-- For `β = 0` and `n ≠ 0` the weight is the constant `1`, which is not integrable, so the
partition function takes the value `0` and the Hermite beta ensemble is the zero measure. -/
theorem hermiteBetaEnsemble_zero_left (hn : n ≠ 0) : hermiteBetaEnsemble 0 n = 0 := by
  have hZ : hermiteBetaPartition 0 n = 0 := by
    simp [hermiteBetaPartition_def, hermiteBetaWeight_def, Measure.real, volume_pi,
      Measure.pi_univ, hn]
  have hp : hermiteBetaPDF 0 n = 0 := funext fun x ↦ by
    simp [hermiteBetaPDF_def, hermiteBetaPDFReal_def, hZ]
  rw [hermiteBetaEnsemble_def, hp, withDensity_zero]

/-- **The one-point Hermite beta ensemble is Gaussian**: for `β > 0` and `n = 1` the ensemble is
the centred Gaussian of variance `2 / β`, whose density is proportional to `exp (-β x² / 4)`. -/
theorem hermiteBetaEnsemble_one_map_eval_zero (hβ : 0 < β) :
    (hermiteBetaEnsemble β 1).map (fun x ↦ x 0) = gaussianReal 0 (2 / β).toNNReal := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : ⇑e = fun x ↦ x 0 := by
    rw [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
  have hvol : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hv : (2 / β).toNNReal ≠ 0 := by simpa using hβ
  have hpdf : hermiteBetaPDF β 1 = gaussianPDF 0 (2 / β).toNNReal ∘ e := by
    funext x
    simp only [Function.comp_apply, hermiteBetaPDF_def, gaussianPDF_def, gaussianPDFReal_def,
      hermiteBetaPDFReal_def, hermiteBetaPartition_one, hermiteBetaWeight_one, he,
      Real.coe_toNNReal _ (by positivity : 0 ≤ 2 / β)]
    congr 1
    field_simp
    ring_nf
  rw [← he, hermiteBetaEnsemble_def, hpdf, e.measurableEmbedding.map_withDensity_comp,
    hvol.map_eq, gaussianReal_of_var_ne_zero 0 hv]

end TauCeti.Probability
