/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Diagonal
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues

/-!
# The diagonal operator `diag(1 / (n + 1))` in the Schatten scale

On `ℓ²(ℕ, 𝕜)` the diagonal operator with coefficients `1 / (n + 1)`, that is
`lp.diagonalCLM (lp.ofAntitone 𝕜 TauCeti.antitone_one_div_add_one)`, has finite extended
Schatten `p`-gauge exactly when `1 < p`
(`TauCeti.schattenGauge_diagonalCLM_one_div_add_one_lt_top_iff`), by the `p`-series test.

It is therefore an operator in `S₂ ∩ S_∞` but not in `S₁`: its `2`-gauge has square
`Σ (n + 1)^(−2) = π² / 6` (`TauCeti.sq_schattenGauge_two_diagonalCLM_one_div_add_one`), it is
compact with `‖·‖_∞ = 1` (`TauCeti.schattenGauge_top_diagonalCLM_one_div_add_one`), and
`‖·‖₁ = Σ 1 / (n + 1) = ∞` (`TauCeti.schattenGauge_one_diagonalCLM_one_div_add_one`).
-/

public section

open scoped ENNReal NNReal lp Real

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `diag(1 / (n + 1))` has extended Schatten `∞`-gauge `1`: it is compact with operator norm
`1`. -/
theorem schattenGauge_top_diagonalCLM_one_div_add_one :
    schattenGauge ∞ (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 antitone_one_div_add_one)) = 1 := by
  rw [schattenGauge_top_diagonalCLM_ofAntitone_of_tendsto _
    tendsto_one_div_add_atTop_nhds_zero_nat]
  simp

/-- `diag(1 / (n + 1))` has finite extended Schatten `p`-gauge exactly when `1 < p`. -/
theorem schattenGauge_diagonalCLM_one_div_add_one_lt_top_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    schattenGauge p (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 antitone_one_div_add_one)) < ∞ ↔
      1 < p := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · rw [schattenGauge_top_diagonalCLM_one_div_add_one]
  have hp : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp'
  rw [← ENNReal.rpow_lt_top_iff_of_pos hp,
    rpow_schattenGauge_diagonalCLM_ofAntitone_of_ne_top p _ hp', lt_top_iff_ne_top]
  simp_rw [← ENNReal.coe_rpow_of_nonneg _ hp.le]
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe,
    ← ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp', ENNReal.toReal_one,
    ← Real.summable_one_div_nat_add_rpow 1]
  refine summable_congr fun n ↦ ?_
  rw [NNReal.coe_rpow, abs_of_pos (by positivity)]
  push_cast
  rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]

/-- `diag(1 / (n + 1))` has extended Schatten `2`-gauge with square
`Σ (n + 1)^(−2) = π² / 6`. -/
theorem sq_schattenGauge_two_diagonalCLM_one_div_add_one :
    schattenGauge 2 (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 antitone_one_div_add_one)) ^ 2 =
      ENNReal.ofReal (π ^ 2 / 6) := by
  have hsum : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have h := rpow_schattenGauge_diagonalCLM_ofAntitone_of_ne_top 2 (𝕜 := 𝕜)
    antitone_one_div_add_one ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
  rw [h, ← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable]
  refine tsum_congr fun n ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow NNReal.zero_le_coe]
  push_cast
  rw [one_div_pow]

/-- `diag(1 / (n + 1))` has infinite extended Schatten `1`-gauge: the harmonic series
diverges. -/
theorem schattenGauge_one_diagonalCLM_one_div_add_one :
    schattenGauge 1 (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 antitone_one_div_add_one)) = ∞ :=
  not_lt_top_iff.1 fun h ↦
    lt_irrefl _ ((schattenGauge_diagonalCLM_one_div_add_one_lt_top_iff 1).1 h)

end TauCeti
