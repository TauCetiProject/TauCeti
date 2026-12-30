/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.BetaGas.Normalizability
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.OneBody
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.Order.FiniteFamily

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

The general beta-gas logarithmic-growth criterion proves the weight's integrability, and it is
continuous and positive off the collision hyperplanes, so its
integral, the partition function, is positive. Dividing by it
gives a probability density for every `β > 0` and every `n`, without the explicit value of the
partition function (the Gaussian Selberg integral), which is
`TauCeti.Probability.hermiteBetaPartition_eq_hermiteBetaSelbergConst`. The weight is the Gaussian
factor times the `β`-th power of the absolute Vandermonde determinant, so it vanishes exactly on
collisions when `β ≠ 0` and the ensemble is invariant under permutations of the coordinates. For
`n = 1` the ensemble is the centred Gaussian of variance `2 / β`.

## Main definitions

* `TauCeti.Probability.hermiteBetaWeight`: the unnormalized weight.
* `TauCeti.Probability.hermiteBetaPartition`: its integral, the partition function.
* `TauCeti.Probability.hermiteBetaPDFReal`, `TauCeti.Probability.hermiteBetaPDF`: the normalized
  density, real- and `ℝ≥0∞`-valued.
* `TauCeti.Probability.hermiteBetaEnsemble`: the measure with that density.

## Main results

* `TauCeti.Probability.hermiteBetaWeight_eq`: the weight in terms of the Vandermonde determinant.
* `TauCeti.Probability.integrable_hermiteBetaWeight` and
  `TauCeti.Probability.hermiteBetaPartition_pos`: the partition function is finite and positive.
* `TauCeti.Probability.isProbabilityMeasure_hermiteBetaEnsemble`.
* `TauCeti.Probability.hermiteBetaEnsemble_eq_oneBodyBetaEnsemble`: the ensemble as a beta ensemble
  with a Gaussian one-particle weight.
* `TauCeti.Probability.hermiteBetaEnsemble_zero_left`: for `β = 0` and `n ≠ 0` the ensemble is
  the zero measure.
* `TauCeti.Probability.integral_hermiteBetaEnsemble_eq_integral_smul`: integrals against the
  ensemble are integrals against its real density.
* `TauCeti.Probability.measurePreserving_comp_perm_hermiteBetaEnsemble`: permutation invariance.
* `TauCeti.Probability.hermiteBetaEnsemble_setOf_strictAnti`,
  `TauCeti.Probability.map_smul_restrict_setOf_strictAnti_hermiteBetaEnsemble`: the strictly
  decreasing chamber has mass `1 / n!`, and `n!` times the ensemble on it gives every
  permutation-invariant statistic the same law as the whole ensemble.
* `TauCeti.Probability.smul_restrict_setOf_strictAnti_hermiteBetaEnsemble_eq_withDensity`: the
  density of that multiple of the restriction.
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

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {β : ℝ} {n : ℕ}

/-! ### The weight -/

/-- The **unnormalized Hermite beta weight** `exp (-(β n / 4) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ| ^ β` on
`Fin n → ℝ`. -/
def hermiteBetaWeight (β : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  betaGasWeight n β (fun t => t ^ 2 / 2) x

/-- The quadratic beta-gas weight agrees with the Hermite beta-ensemble weight. -/
theorem betaGasWeight_quadratic_eq_hermite (n : ℕ) (β : ℝ) (x : Fin n → ℝ) :
    betaGasWeight n β (fun t => t ^ 2 / 2) x = hermiteBetaWeight β n x := by
  rw [hermiteBetaWeight]

/-- Defining formula for `TauCeti.Probability.hermiteBetaWeight`. -/
theorem hermiteBetaWeight_def (β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    hermiteBetaWeight β n x =
      rexp (-(β * n / 4) * ∑ i, x i ^ 2) * ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β :=
  betaGasWeight_quadratic_eq_exp_mul_prod n β x

/-- The Hermite beta weight is the Gaussian factor times the `β`-th power of the absolute
Vandermonde determinant. -/
theorem hermiteBetaWeight_eq (β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    hermiteBetaWeight β n x =
      rexp (-(β * n / 4) * ∑ i, x i ^ 2) * |(Matrix.vandermonde x).det| ^ β := by
  have h := betaGasWeight_eq n β (fun t => t ^ 2 / 2) x
  rw [← Finset.sum_div] at h
  have hcoef : -(β * (n : ℝ) / 2) * ((∑ i, x i ^ 2) / 2) =
      -(β * n / 4) * ∑ i, x i ^ 2 := by ring
  rw [hcoef] at h
  exact h

/-- The Hermite beta weight is nonnegative. -/
theorem hermiteBetaWeight_nonneg (β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ hermiteBetaWeight β n x :=
  betaGasWeight_nonneg n β _ x

/-- The Hermite beta weight is positive at configurations without collisions. -/
theorem hermiteBetaWeight_pos {x : Fin n → ℝ} (hx : Function.Injective x) :
    0 < hermiteBetaWeight β n x :=
  betaGasWeight_pos n β _ hx

/-- For `β ≠ 0` the Hermite beta weight vanishes exactly at the configurations with a
collision. -/
theorem hermiteBetaWeight_eq_zero_iff (hβ : β ≠ 0) {x : Fin n → ℝ} :
    hermiteBetaWeight β n x = 0 ↔ ¬Function.Injective x :=
  betaGasWeight_eq_zero_iff n hβ _

/-- The Hermite beta weight is invariant under permutations of the coordinates. -/
@[simp]
theorem hermiteBetaWeight_comp_perm (β : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) : hermiteBetaWeight β n (x ∘ σ) = hermiteBetaWeight β n x :=
  betaGasWeight_comp_perm n β _ σ x

/-- The Hermite beta weight is measurable. -/
theorem measurable_hermiteBetaWeight (β : ℝ) (n : ℕ) : Measurable (hermiteBetaWeight β n) :=
  measurable_betaGasWeight n β (by fun_prop)

/-- For `β ≥ 0` the Hermite beta weight is continuous. -/
theorem continuous_hermiteBetaWeight (hβ : 0 ≤ β) (n : ℕ) :
    Continuous (hermiteBetaWeight β n) :=
  continuous_betaGasWeight n hβ (by fun_prop)

/-- For `β > 0` the Hermite beta weight is integrable. -/
theorem integrable_hermiteBetaWeight (hβ : 0 < β) (n : ℕ) :
    Integrable (hermiteBetaWeight β n) :=
  integrable_betaGasWeight_quadratic n hβ

/-! ### The partition function and the normalized density -/

/-- The **partition function** of the Hermite beta ensemble, the integral of
`TauCeti.Probability.hermiteBetaWeight` over `Fin n → ℝ`. -/
def hermiteBetaPartition (β : ℝ) (n : ℕ) : ℝ :=
  betaGasPartitionFunction n β (fun t => t ^ 2 / 2)

/-- The quadratic beta-gas and Hermite beta-ensemble partition functions agree. -/
theorem betaGasPartitionFunction_quadratic_eq_hermite (n : ℕ) (β : ℝ) :
    betaGasPartitionFunction n β (fun t => t ^ 2 / 2) = hermiteBetaPartition β n := by
  rw [hermiteBetaPartition]

/-- Defining formula for `TauCeti.Probability.hermiteBetaPartition`. -/
theorem hermiteBetaPartition_def (β : ℝ) (n : ℕ) :
    hermiteBetaPartition β n = ∫ x, hermiteBetaWeight β n x := by
  rw [hermiteBetaPartition, betaGasPartitionFunction_def]
  rfl

/-- For `β > 0` the partition function of the Hermite beta ensemble is positive. -/
theorem hermiteBetaPartition_pos (hβ : 0 < β) (n : ℕ) : 0 < hermiteBetaPartition β n := by
  exact betaGasPartitionFunction_pos_of_integrable n β _ (integrable_hermiteBetaWeight hβ n)

/-- The one-point Hermite beta weight is the Gaussian factor `exp (-β x² / 4)`. -/
@[simp]
theorem hermiteBetaWeight_one (β : ℝ) (x : Fin 1 → ℝ) :
    hermiteBetaWeight β 1 x = rexp (-(β / 4) * x 0 ^ 2) := by
  rw [← betaGasWeight_quadratic_eq_hermite, betaGasWeight_one_size]
  ring_nf

/-- The partition function of the one-point Hermite beta ensemble is `√(4π / β)`. -/
@[simp]
theorem hermiteBetaPartition_one (β : ℝ) : hermiteBetaPartition β 1 = √(4 * π / β) := by
  have h (y : ℝ) : rexp (-(β / 2) * (y ^ 2 / 2)) = rexp (-(β / 4) * y ^ 2) := by ring_nf
  rw [← betaGasPartitionFunction_quadratic_eq_hermite, betaGasPartitionFunction_one_size, funext h,
    integral_gaussian, div_div_eq_mul_div, mul_comm π 4]

/-- The **normalized Hermite beta density**, the weight divided by the partition function. -/
def hermiteBetaPDFReal (β : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  betaGasPDFReal n β (fun t => t ^ 2 / 2) x

/-- The quadratic beta-gas density is the Hermite beta-ensemble density. -/
theorem betaGasPDFReal_quadratic_eq_hermite (n : ℕ) (β : ℝ) (x : Fin n → ℝ) :
    betaGasPDFReal n β (fun t => t ^ 2 / 2) x = hermiteBetaPDFReal β n x := by
  rw [hermiteBetaPDFReal]

/-- Defining formula for `TauCeti.Probability.hermiteBetaPDFReal`. -/
theorem hermiteBetaPDFReal_def (β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    hermiteBetaPDFReal β n x = (hermiteBetaPartition β n)⁻¹ * hermiteBetaWeight β n x := by
  simp [hermiteBetaPDFReal, betaGasPDFReal_def, hermiteBetaPartition, hermiteBetaWeight,
    div_eq_mul_inv, mul_comm]

/-- The `ℝ≥0∞`-valued normalized Hermite beta density. -/
def hermiteBetaPDF (β : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (hermiteBetaPDFReal β n x)

/-- Defining formula for `TauCeti.Probability.hermiteBetaPDF`. -/
theorem hermiteBetaPDF_def (β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    hermiteBetaPDF β n x = ENNReal.ofReal (hermiteBetaPDFReal β n x) := (rfl)

/-- The normalized Hermite beta density is nonnegative. -/
theorem hermiteBetaPDFReal_nonneg (β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ hermiteBetaPDFReal β n x :=
  betaGasPDFReal_nonneg n β _ x

/-- The normalized Hermite beta density is measurable. -/
theorem measurable_hermiteBetaPDFReal (β : ℝ) (n : ℕ) : Measurable (hermiteBetaPDFReal β n) :=
  measurable_betaGasPDFReal n β (by fun_prop)

/-- The `ℝ≥0∞`-valued normalized Hermite beta density is measurable. -/
theorem measurable_hermiteBetaPDF (β : ℝ) (n : ℕ) : Measurable (hermiteBetaPDF β n) :=
  (measurable_hermiteBetaPDFReal β n).ennreal_ofReal

/-- The real normalized Hermite beta density is invariant under permutations of the
coordinates. -/
@[simp]
theorem hermiteBetaPDFReal_comp_perm (β : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) : hermiteBetaPDFReal β n (x ∘ σ) = hermiteBetaPDFReal β n x :=
  betaGasPDFReal_comp_perm n β _ σ x

/-- The normalized Hermite beta density is invariant under permutations of the coordinates. -/
@[simp]
theorem hermiteBetaPDF_comp_perm (β : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    hermiteBetaPDF β n (x ∘ σ) = hermiteBetaPDF β n x := by
  rw [hermiteBetaPDF_def, hermiteBetaPDFReal_comp_perm, hermiteBetaPDF_def]

/-- The Hermite beta density is integrable for every inverse temperature. -/
theorem integrable_hermiteBetaPDFReal (β : ℝ) (n : ℕ) :
    Integrable (hermiteBetaPDFReal β n) :=
  integrable_betaGasPDFReal n β _

/-- For `β > 0` the normalized Hermite beta density integrates to `1`. -/
theorem integral_hermiteBetaPDFReal (hβ : 0 < β) (n : ℕ) :
    ∫ x, hermiteBetaPDFReal β n x = 1 :=
  integral_betaGasPDFReal_eq_one n β _ (hermiteBetaPartition_pos hβ n)

/-- For `β > 0` the `ℝ≥0∞`-valued Hermite beta density has total mass `1`. -/
theorem lintegral_hermiteBetaPDF (hβ : 0 < β) (n : ℕ) : ∫⁻ x, hermiteBetaPDF β n x = 1 := by
  simp_rw [hermiteBetaPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_hermiteBetaPDFReal β n)
      (Filter.Eventually.of_forall (hermiteBetaPDFReal_nonneg β n)),
    integral_hermiteBetaPDFReal hβ n, ENNReal.ofReal_one]

/-! ### The ensemble -/

/-- The **Hermite beta ensemble** of size `n` and parameter `β`: the measure on `Fin n → ℝ` with
density `TauCeti.Probability.hermiteBetaPDF β n` with respect to Lebesgue measure. It is a
probability measure for `β > 0`
(`TauCeti.Probability.isProbabilityMeasure_hermiteBetaEnsemble`). -/
def hermiteBetaEnsemble (β : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  betaGasMeasure n β (fun t => t ^ 2 / 2)

/-- The quadratic beta-gas measure is the Hermite beta ensemble. -/
theorem betaGasMeasure_quadratic_eq_hermite (n : ℕ) (β : ℝ) :
    betaGasMeasure n β (fun t => t ^ 2 / 2) = hermiteBetaEnsemble β n := by
  rw [hermiteBetaEnsemble]

/-- The beta weight with the Gaussian one-particle weight `exp (-(r / 2) t²)` is
`exp (-(r / 2) ∑ᵢ xᵢ²)` times the `β`-th power of the absolute Vandermonde determinant. -/
theorem oneBodyBetaWeight_gaussian (β r : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    oneBodyBetaWeight β (fun t ↦ rexp (-(r / 2) * t ^ 2)) n x =
      rexp (-(r / 2) * ∑ i, x i ^ 2) * |(Matrix.vandermonde x).det| ^ β := by
  rw [oneBodyBetaWeight_def, ← Real.exp_sum, Finset.mul_sum]

/-- The Hermite beta ensemble is the beta ensemble with the Gaussian one-particle weight
`exp (-(r / 2) t²)` for `r = β n / 2`. -/
theorem hermiteBetaEnsemble_eq_oneBodyBetaEnsemble (β : ℝ) (n : ℕ) :
    hermiteBetaEnsemble β n =
      oneBodyBetaEnsemble β (fun t ↦ rexp (-(β * n / 2 / 2) * t ^ 2)) n := by
  rw [← betaGasMeasure_quadratic_eq_hermite, betaGasMeasure_eq_oneBodyBetaEnsemble]
  ring_nf

/-- Defining formula for `TauCeti.Probability.hermiteBetaEnsemble`. -/
theorem hermiteBetaEnsemble_def (β : ℝ) (n : ℕ) :
    hermiteBetaEnsemble β n = volume.withDensity (hermiteBetaPDF β n) := by
  rw [hermiteBetaEnsemble, betaGasMeasure_def]
  rfl

/-- For `β > 0` the Hermite beta ensemble is a probability measure. -/
theorem isProbabilityMeasure_hermiteBetaEnsemble (hβ : 0 < β) (n : ℕ) :
    IsProbabilityMeasure (hermiteBetaEnsemble β n) :=
  isProbabilityMeasure_betaGasMeasure n β _ (integrable_hermiteBetaWeight hβ n)

/-- For `β = 0` and `n ≠ 0` the weight is the constant `1`, which is not integrable, so the
partition function takes the value `0` and the Hermite beta ensemble is the zero measure. -/
theorem hermiteBetaEnsemble_zero_left (hn : n ≠ 0) : hermiteBetaEnsemble 0 n = 0 := by
  rw [← betaGasMeasure_quadratic_eq_hermite, betaGasMeasure_zero_beta hn]

/-- Integrating against the Hermite beta ensemble is integrating against its real density with
respect to Lebesgue measure. -/
theorem integral_hermiteBetaEnsemble_eq_integral_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (β : ℝ) (n : ℕ) (f : (Fin n → ℝ) → E) :
    ∫ x, f x ∂hermiteBetaEnsemble β n = ∫ x, hermiteBetaPDFReal β n x • f x :=
  integral_betaGasMeasure_eq_integral_smul n β _ f

/-- The Hermite beta ensemble is invariant under permutations of the coordinates. -/
theorem measurePreserving_comp_perm_hermiteBetaEnsemble (β : ℝ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ σ) (hermiteBetaEnsemble β n)
      (hermiteBetaEnsemble β n) :=
  measurePreserving_comp_perm_betaGasMeasure n β _ σ

/-- The Hermite beta ensemble gives mass `1 / n!` to the strictly decreasing chamber. -/
theorem hermiteBetaEnsemble_setOf_strictAnti (hβ : 0 < β) (n : ℕ) :
    hermiteBetaEnsemble β n {x | StrictAnti x} = (n.factorial : ℝ≥0∞)⁻¹ := by
  have := isProbabilityMeasure_hermiteBetaEnsemble hβ n
  have h := betaGasMeasure_univ_eq_factorial_mul_setOf_strictAnti n β (fun t ↦ t ^ 2 / 2)
  rw [betaGasMeasure_quadratic_eq_hermite, measure_univ] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h.symm)

/-- A permutation-invariant statistic has the same law under the Hermite beta ensemble as under
`n!` times its restriction to the strictly decreasing chamber. -/
theorem map_smul_restrict_setOf_strictAnti_hermiteBetaEnsemble (β : ℝ) {X : Type*}
    [MeasurableSpace X] {F : (Fin n → ℝ) → X} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x) :
    ((n.factorial : ℝ≥0∞) • (hermiteBetaEnsemble β n).restrict {x | StrictAnti x}).map F =
      (hermiteBetaEnsemble β n).map F := by
  rw [← betaGasMeasure_quadratic_eq_hermite]
  exact map_smul_restrict_setOf_strictAnti_betaGasMeasure n β _ hF hFσ

/-- **The ordered Hermite beta density.** The measure `n!` times the Hermite beta ensemble on the
strictly decreasing chamber, the law of the decreasing rearrangement of its particles for `β > 0`,
has the density `n! Z⁻¹ exp (-(β n / 4) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ| ^ β` there and zero elsewhere,
where `Z = TauCeti.Probability.hermiteBetaPartition β n`. -/
theorem smul_restrict_setOf_strictAnti_hermiteBetaEnsemble_eq_withDensity (β : ℝ) (n : ℕ) :
    (n.factorial : ℝ≥0∞) • (hermiteBetaEnsemble β n).restrict {x | StrictAnti x} =
      volume.withDensity ({x : Fin n → ℝ | StrictAnti x}.indicator fun x ↦
        ENNReal.ofReal (n.factorial / hermiteBetaPartition β n *
          rexp (-(β * n / 4) * ∑ i, x i ^ 2) * ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β)) := by
  rw [hermiteBetaEnsemble_def, restrict_withDensity isOpen_setOf_strictAnti.measurableSet,
    ← withDensity_indicator isOpen_setOf_strictAnti.measurableSet,
    ← withDensity_smul' _ _ (ENNReal.natCast_ne_top _)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ {x : Fin n → ℝ | StrictAnti x}
  · rw [Pi.smul_apply, Set.indicator_of_mem hx, Set.indicator_of_mem hx, hermiteBetaPDF_def,
      hermiteBetaPDFReal_def, hermiteBetaWeight_def, smul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  · rw [Pi.smul_apply, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]

/-- **The one-point Hermite beta ensemble is Gaussian**: for `β > 0` and `n = 1` the ensemble is
the centred Gaussian of variance `2 / β`, whose density is proportional to `exp (-β x² / 4)`. -/
theorem hermiteBetaEnsemble_one_map_eval_zero (hβ : 0 < β) :
    (hermiteBetaEnsemble β 1).map (fun x ↦ x 0) = gaussianReal 0 (2 / β).toNNReal := by
  have hv : (2 / β).toNNReal ≠ 0 := by simpa using hβ
  rw [← betaGasMeasure_quadratic_eq_hermite, betaGasMeasure_one_size_map_eval_zero,
    ← betaGasPartitionFunction_one_size, betaGasPartitionFunction_quadratic_eq_hermite,
    hermiteBetaPartition_one, gaussianReal_of_var_ne_zero 0 hv]
  congr 1
  funext y
  simp only [gaussianPDF_def, gaussianPDFReal_def, Real.coe_toNNReal _ (by positivity : 0 ≤ 2 / β)]
  congr 1
  field_simp
  ring_nf

end TauCeti.Probability
