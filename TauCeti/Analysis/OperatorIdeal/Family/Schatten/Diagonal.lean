/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# Extended Schatten gauges of diagonal operators

On `ℓ²(ℕ)` the diagonal operator with decreasing nonnegative coefficients `c` has approximation
numbers `aₙ = cₙ` (`lp.singularValue_diagonalCLM_ofAntitone`), so its extended Schatten gauge is
`(Σ cₙ^p)^(1/p)` for `p < ∞` (`TauCeti.schattenGauge_diagonalCLM_ofAntitone_of_ne_top`), with
`p`-th power `Σ cₙ^p` (`TauCeti.rpow_schattenGauge_diagonalCLM_ofAntitone_of_ne_top`); at
`p = ∞` it is `c₀` when `cₙ → 0`, the operator being compact
(`TauCeti.schattenGauge_top_diagonalCLM_ofAntitone_of_tendsto`), and `∞` otherwise
(`TauCeti.schattenGauge_top_diagonalCLM_ofAntitone_of_not_tendsto`).
-/

public section

noncomputable section

open Filter
open scoped ENNReal NNReal Topology lp

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] {c : ℕ → ℝ≥0}

/-- For `p < ∞`, the extended Schatten `p`-gauge of the diagonal operator on `ℓ²(ℕ)` with
decreasing coefficients `c` is `(Σ' cₙ^p)^(1/p)`. -/
theorem schattenGauge_diagonalCLM_ofAntitone_of_ne_top (hc : Antitone c) (hp' : p ≠ ∞) :
    schattenGauge p (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)) =
      (∑' n, (c n : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) := by
  simp only [schattenGauge_eq_tsum_of_ne_top p hp', lp.singularValue_diagonalCLM_ofAntitone]

/-- For `p < ∞`, the `p`-th power of the extended Schatten `p`-gauge of the diagonal operator on
`ℓ²(ℕ)` with decreasing coefficients `c` is `Σ' cₙ^p`. -/
theorem rpow_schattenGauge_diagonalCLM_ofAntitone_of_ne_top (hc : Antitone c) (hp' : p ≠ ∞) :
    schattenGauge p (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)) ^ p.toReal =
      ∑' n, (c n : ℝ≥0∞) ^ p.toReal := by
  have hp : p.toReal ≠ 0 := (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp').ne'
  rw [schattenGauge_diagonalCLM_ofAntitone_of_ne_top p hc hp', ← ENNReal.rpow_mul,
    one_div_mul_cancel hp, ENNReal.rpow_one]

/-- If decreasing coefficients `c` tend to zero, the extended Schatten `∞`-gauge of the diagonal
operator on `ℓ²(ℕ)` with coefficients `c` is `c₀`, its operator norm. -/
theorem schattenGauge_top_diagonalCLM_ofAntitone_of_tendsto (hc : Antitone c)
    (h : Tendsto c atTop (𝓝 0)) :
    schattenGauge ∞ (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)) = c 0 := by
  have hd : Tendsto (fun n ↦ ‖lp.ofAntitone 𝕜 hc n‖) cofinite (𝓝 0) := by
    simpa [lp.norm_ofAntitone_apply, Nat.cofinite_eq_atTop] using NNReal.tendsto_coe.2 h
  rw [schattenGauge_top_of_isCompactOperator (lp.isCompactOperator_diagonalCLM _ hd),
    eNorm_eq_nnNorm, ← ContinuousLinearMap.singularValue_zero,
    lp.singularValue_diagonalCLM_ofAntitone]

/-- If decreasing coefficients `c` do not tend to zero, the diagonal operator on `ℓ²(ℕ)` with
coefficients `c` is not compact, so its extended Schatten `∞`-gauge is `∞`. -/
theorem schattenGauge_top_diagonalCLM_ofAntitone_of_not_tendsto (hc : Antitone c)
    (h : ¬Tendsto c atTop (𝓝 0)) :
    schattenGauge ∞ (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)) = ∞ := by
  have hs : (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)).singularValue = c :=
    funext (lp.singularValue_diagonalCLM_ofAntitone hc)
  exact schattenGauge_top_of_not_isCompactOperator fun hK ↦ h (hs ▸ hK.tendsto_singularValue)

end TauCeti
