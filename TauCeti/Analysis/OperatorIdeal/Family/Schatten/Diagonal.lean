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
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues

/-!
# Extended Schatten gauges of diagonal operators

On `ℓ²(ℕ)` the diagonal operator with decreasing nonnegative coefficients `c` has approximation
numbers `aₙ = cₙ` (`lp.singularValue_diagonalCLM_ofAntitone`), so its extended Schatten gauge is
`(Σ cₙ^p)^(1/p)` for `p < ∞` (`TauCeti.schattenGauge_diagonalCLM_ofAntitone_of_ne_top`); at
`p = ∞` it is `c₀` when `cₙ → 0`, the operator being compact
(`TauCeti.schattenGauge_top_diagonalCLM_ofAntitone_of_tendsto`), and `∞` otherwise
(`TauCeti.schattenGauge_top_diagonalCLM_ofAntitone_of_not_tendsto`).

For the harmonic coefficients `cₙ = 1/(n+1)` (`TauCeti.harmonicDiagonal`) this gives the example
of an operator in `S₂ ∩ S_∞` but not in `S₁`: `‖·‖₂² = Σ (n+1)^(−2) = π²/6`
(`TauCeti.schattenGauge_two_harmonicDiagonal_sq`), the operator is compact with `‖·‖_∞ = 1`
(`TauCeti.schattenGauge_top_harmonicDiagonal`), and `‖·‖₁ = Σ 1/(n+1) = ∞`
(`TauCeti.schattenGauge_one_harmonicDiagonal`).
-/

public section

noncomputable section

open Filter
open scoped ENNReal NNReal Topology lp Real

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] {c : ℕ → ℝ≥0}

/-- For `p < ∞`, the extended Schatten `p`-gauge of the diagonal operator on `ℓ²(ℕ)` with
decreasing coefficients `c` is `(Σ' cₙ^p)^(1/p)`. -/
theorem schattenGauge_diagonalCLM_ofAntitone_of_ne_top (hc : Antitone c) (hp' : p ≠ ∞) :
    schattenGauge p (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)) =
      (∑' n, (c n : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) := by
  simp only [schattenGauge_eq_tsum_of_ne_top p hp', lp.singularValue_diagonalCLM_ofAntitone]

/-- The diagonal operator on `ℓ²(ℕ)` with decreasing coefficients `c` is compact exactly when
`cₙ → 0`. -/
theorem isCompactOperator_diagonalCLM_ofAntitone_iff (hc : Antitone c) :
    IsCompactOperator (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)) ↔
      Tendsto c atTop (𝓝 0) := by
  have hs : (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)).singularValue = c :=
    funext (lp.singularValue_diagonalCLM_ofAntitone hc)
  refine ⟨fun h ↦ hs ▸ h.tendsto_singularValue, fun h ↦
    ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue (by rwa [hs])⟩

/-- If decreasing coefficients `c` tend to zero, the extended Schatten `∞`-gauge of the diagonal
operator on `ℓ²(ℕ)` with coefficients `c` is `c₀`, its operator norm. -/
theorem schattenGauge_top_diagonalCLM_ofAntitone_of_tendsto (hc : Antitone c)
    (h : Tendsto c atTop (𝓝 0)) :
    schattenGauge ∞ (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)) = c 0 := by
  rw [schattenGauge_top_of_isCompactOperator
    ((isCompactOperator_diagonalCLM_ofAntitone_iff hc).2 h), eNorm_eq_nnNorm,
    ← ContinuousLinearMap.singularValue_zero, lp.singularValue_diagonalCLM_ofAntitone]

/-- If decreasing coefficients `c` do not tend to zero, the diagonal operator on `ℓ²(ℕ)` with
coefficients `c` is not compact, so its extended Schatten `∞`-gauge is `∞`. -/
theorem schattenGauge_top_diagonalCLM_ofAntitone_of_not_tendsto (hc : Antitone c)
    (h : ¬Tendsto c atTop (𝓝 0)) :
    schattenGauge ∞ (lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hc)) = ∞ :=
  schattenGauge_top_of_not_isCompactOperator
    (mt (isCompactOperator_diagonalCLM_ofAntitone_iff hc).1 h)

/-- The harmonic coefficients `1/(n+1)` are decreasing. -/
theorem antitone_inv_natCast_add_one : Antitone fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹ := by
  intro m n hmn
  dsimp only
  gcongr

variable (𝕜) in
/-- The diagonal operator `diag(1/(n+1))` on `ℓ²(ℕ)`. -/
def harmonicDiagonal : ℓ^2(ℕ, 𝕜) →L[𝕜] ℓ^2(ℕ, 𝕜) :=
  lp.diagonalCLM (lp.ofAntitone 𝕜 antitone_inv_natCast_add_one)

/-- The approximation numbers of `diag(1/(n+1))` are `1/(n+1)`. -/
@[simp]
theorem singularValue_harmonicDiagonal (n : ℕ) :
    (harmonicDiagonal 𝕜).singularValue n = ((n : ℝ≥0) + 1)⁻¹ :=
  lp.singularValue_diagonalCLM_ofAntitone antitone_inv_natCast_add_one n

/-- The coefficients `1/(n+1)` tend to zero. -/
theorem tendsto_inv_natCast_add_one_nnreal :
    Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe, NNReal.coe_zero]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [one_div]

/-- `diag(1/(n+1))` is a compact operator. -/
theorem isCompactOperator_harmonicDiagonal : IsCompactOperator (harmonicDiagonal 𝕜) :=
  (isCompactOperator_diagonalCLM_ofAntitone_iff _).2 tendsto_inv_natCast_add_one_nnreal

/-- `diag(1/(n+1))` has extended Schatten `∞`-gauge `1`: it is compact with operator norm `1`. -/
theorem schattenGauge_top_harmonicDiagonal : schattenGauge ∞ (harmonicDiagonal 𝕜) = 1 := by
  rw [harmonicDiagonal, schattenGauge_top_diagonalCLM_ofAntitone_of_tendsto _
    tendsto_inv_natCast_add_one_nnreal]
  simp

/-- `diag(1/(n+1))` has extended Schatten `2`-gauge with square `Σ (n+1)^(−2) = π²/6`. -/
theorem schattenGauge_two_harmonicDiagonal_sq :
    schattenGauge 2 (harmonicDiagonal 𝕜) ^ 2 = ENNReal.ofReal (π ^ 2 / 6) := by
  have hsum : HasSum (fun n : ℕ ↦ (((n : ℝ≥0) + 1)⁻¹ ^ 2 : ℝ≥0)) (π ^ 2 / 6).toNNReal := by
    rw [← NNReal.hasSum_coe, Real.coe_toNNReal _ (by positivity)]
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add,
      Nat.cast_one] at h
    convert h using 1
    funext n
    simp [one_div]
  rw [harmonicDiagonal, schattenGauge_diagonalCLM_ofAntitone_of_ne_top 2 _ ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  rw [ENNReal.ofReal, ← (ENNReal.hasSum_coe.2 hsum).tsum_eq]
  congr 1
  funext n
  rw [← ENNReal.rpow_natCast, ENNReal.coe_pow]
  norm_num

/-- `diag(1/(n+1))` has infinite extended Schatten `1`-gauge: the harmonic series diverges. -/
theorem schattenGauge_one_harmonicDiagonal : schattenGauge 1 (harmonicDiagonal 𝕜) = ∞ := by
  rw [harmonicDiagonal, schattenGauge_diagonalCLM_ofAntitone_of_ne_top 1 _ ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]
  rw [← not_ne_iff, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  intro h
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
  simpa [one_div] using h

end TauCeti
