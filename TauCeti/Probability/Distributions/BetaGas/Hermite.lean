/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.Basic
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite

/-!
# Quadratic beta gas and the Hermite ensemble

The quadratic potential specializes the beta-gas weight, partition function, density, and
measure to their Hermite beta-ensemble counterparts for every size and inverse temperature.
-/

public section
noncomputable section

open MeasureTheory

namespace TauCeti.Probability

/-- The quadratic beta-gas weight agrees with the Hermite beta-ensemble weight. -/
theorem betaGasWeight_quadratic_eq_hermite (n : ℕ) (β : ℝ) (x : Fin n → ℝ) :
    betaGasWeight n β (fun t => t ^ 2 / 2) x = hermiteBetaWeight β n x := by
  rw [betaGasWeight_quadratic_eq_exp_mul_prod, hermiteBetaWeight_def]

/-- The quadratic beta-gas and Hermite beta-ensemble partition functions agree. -/
theorem betaGasPartitionFunction_quadratic_eq_hermite (n : ℕ) (β : ℝ) :
    betaGasPartitionFunction n β (fun t => t ^ 2 / 2) = hermiteBetaPartition β n := by
  rw [betaGasPartitionFunction_def, hermiteBetaPartition_def]
  exact integral_congr_ae (Filter.Eventually.of_forall (betaGasWeight_quadratic_eq_hermite n β))

/-- The quadratic beta-gas density is the Hermite beta-ensemble density. -/
theorem betaGasPDFReal_quadratic_eq_hermite (n : ℕ) (β : ℝ) (x : Fin n → ℝ) :
    betaGasPDFReal n β (fun t => t ^ 2 / 2) x = hermiteBetaPDFReal β n x := by
  rw [betaGasPDFReal_def, betaGasWeight_quadratic_eq_hermite,
    betaGasPartitionFunction_quadratic_eq_hermite, hermiteBetaPDFReal_def]
  ring

/-- The quadratic beta-gas measure is the Hermite beta ensemble. -/
theorem betaGasMeasure_quadratic_eq_hermite (n : ℕ) (β : ℝ) :
    betaGasMeasure n β (fun t => t ^ 2 / 2) = hermiteBetaEnsemble β n := by
  rw [betaGasMeasure_def, hermiteBetaEnsemble_def]
  congr 1
  funext x
  rw [betaGasPDFReal_quadratic_eq_hermite, hermiteBetaPDF_def]

end TauCeti.Probability
