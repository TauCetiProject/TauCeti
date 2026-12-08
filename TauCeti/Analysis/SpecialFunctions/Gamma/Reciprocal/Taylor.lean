/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.Analytic.TaylorSeries
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Taylor.Series

/-!
# The Maclaurin series of the reciprocal Gamma function

The reciprocal Gamma function `1 / Γ` is entire, so it is the sum of its Maclaurin series on all
of `ℂ`: `1 / Γ(z) = ∑ c_k z ^ k` with `c_k = (1 / Γ)^(k)(0) / k!` (`Complex.invGammaCoeff`). The
first coefficients are `c₀ = 0`, `c₁ = 1` and `c₂ = γ`, Euler's constant, and the coefficients
satisfy the recurrence

`(k - 1) c_k = γ c_{k-1} - ζ(2) c_{k-2} + ζ(3) c_{k-3} - ⋯ + (-1) ^ k ζ(k - 1) c₁`.

The recurrence is the comparison of Taylor coefficients at `0` in the identity
`z (1 / Γ)'(z) = (1 - z ψ(1 + z)) / Γ(z)`, valid when `z` is not a negative integer, in which
`1 - z ψ(1 + z) = 1 + γ z - ∑_{j ≥ 2} (-1) ^ j ζ(j) z ^ j` by the Maclaurin series of `ψ(1 + z)`.

## Main definitions

* `Complex.invGammaCoeff k`: the `k`-th Maclaurin coefficient of `1 / Γ`.

## Main results

* `Complex.hasSum_invGammaCoeff`: `1 / Γ(z) = ∑ c_k z ^ k` for every complex `z`.
* `Complex.coeff_taylorSeries_inv_Gamma`: the `c_k` are the coefficients of the formal Taylor
  series of `1 / Γ` at `0`.
* `Complex.invGammaCoeff_zero`, `Complex.invGammaCoeff_one`, `Complex.invGammaCoeff_two`:
  `c₀ = 0`, `c₁ = 1`, `c₂ = γ`.
* `Complex.mul_deriv_inv_Gamma`: `z (1 / Γ)'(z) = (1 - z ψ(1 + z)) / Γ(z)` when `z` is not a
  negative integer.
* `Complex.invGammaCoeff_recurrence`: the recurrence for the coefficients.

## References

* [NIST Digital Library of Mathematical Functions, equations 5.7.1 and
  5.7.2](https://dlmf.nist.gov/5.7).

The statements are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
file `DLMF/Gamma/SeriesExpansions.lean` (`recipGammaCoeff`, `hasSum_recipGammaCoeff`,
`mul_deriv_recipGamma`, `recipGammaCoeff_recurrence`).
-/

public section

open Finset Topology

namespace Complex

/-- The Maclaurin coefficients `c_k = (1 / Γ)^(k)(0) / k!` of the reciprocal Gamma function. -/
noncomputable def invGammaCoeff (k : ℕ) : ℂ :=
  iteratedDeriv k (fun z => (Gamma z)⁻¹) 0 / (k.factorial : ℂ)

/-- The `k`-th Maclaurin coefficient of `1 / Γ` is its `k`-th derivative at `0` divided by
`k!`. -/
theorem invGammaCoeff_def (k : ℕ) :
    invGammaCoeff k = iteratedDeriv k (fun z => (Gamma z)⁻¹) 0 / (k.factorial : ℂ) :=
  (rfl)

/-- The coefficients of the formal Taylor series of `1 / Γ` at `0` are the `invGammaCoeff k`. -/
theorem coeff_taylorSeries_inv_Gamma (k : ℕ) :
    PowerSeries.coeff k (TauCeti.taylorSeries (fun z : ℂ => (Gamma z)⁻¹) 0) =
      invGammaCoeff k := by
  have hdiff : Differentiable ℂ fun z : ℂ => (Gamma z)⁻¹ := by
    simpa only [one_div] using differentiable_one_div_Gamma
  rw [invGammaCoeff_def]
  exact (hdiff.analyticAt 0).coeff_taylorSeries_eq_iteratedDeriv_div k

/-- **The Maclaurin series of the reciprocal Gamma function** (DLMF 5.7.1): for every complex
`z`, `1 / Γ(z) = ∑ c_k z ^ k`. -/
theorem hasSum_invGammaCoeff (z : ℂ) :
    HasSum (fun k : ℕ => invGammaCoeff k * z ^ k) (Gamma z)⁻¹ := by
  have hdiff : Differentiable ℂ fun z : ℂ => (Gamma z)⁻¹ := by
    simpa only [one_div] using differentiable_one_div_Gamma
  have h := hasSum_taylorSeries_of_entire hdiff 0 z
  have hterm : (fun k : ℕ => invGammaCoeff k * z ^ k) = fun n : ℕ =>
      (n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n (fun z : ℂ => (Gamma z)⁻¹) 0 := by
    funext k
    rw [invGammaCoeff_def, sub_zero, smul_eq_mul, smul_eq_mul]
    ring
  rw [hterm]
  exact h

/-- The constant Maclaurin coefficient of `1 / Γ` is `0`: the reciprocal Gamma function vanishes
at `0`. -/
@[simp]
theorem invGammaCoeff_zero : invGammaCoeff 0 = 0 := by
  rw [invGammaCoeff_def, iteratedDeriv_zero, Gamma_zero, inv_zero, zero_div]

/-- The linear Maclaurin coefficient of `1 / Γ` is `1`. -/
@[simp]
theorem invGammaCoeff_one : invGammaCoeff 1 = 1 := by
  have h := (hasDerivAt_inv_Gamma_neg_nat 0).deriv
  rw [Nat.cast_zero, neg_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at h
  rw [invGammaCoeff_def, iteratedDeriv_one, h, Nat.factorial_one, Nat.cast_one, div_one]

/-- The Maclaurin coefficients of `z ↦ 1 - z * digamma (1 + z)`: they are `1`, Euler's constant
`γ`, and `(-1) ^ (j + 1) * ζ(j)` for `j ≥ 2`. -/
private noncomputable def oneSubMulDigammaCoeff (j : ℕ) : ℂ :=
  if j = 0 then 1 else if j = 1 then (Real.eulerMascheroniConstant : ℂ)
  else (-1) ^ (j + 1) * riemannZeta j

/-- On the unit disc, `1 - z ψ(1 + z) = 1 + γ z - ∑_{j ≥ 2} (-1) ^ j ζ(j) z ^ j`. -/
private theorem hasSum_oneSubMulDigammaCoeff {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ => oneSubMulDigammaCoeff j * z ^ j) (1 - z * digamma (1 + z)) := by
  have h := (hasSum_digamma_one_add_add_eulerMascheroniConstant hz).mul_left (-z)
  refine (hasSum_nat_add_iff' 2).mp ?_
  convert h using 1
  · funext k
    simp only [oneSubMulDigammaCoeff, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte, Nat.reduceEqDiff]
    push_cast
    ring
  · simp only [sum_range_succ, range_zero, sum_empty, oneSubMulDigammaCoeff, ↓reduceIte,
      one_ne_zero, pow_zero, pow_one]
    ring

/-- The function `z ↦ 1 - z ψ(1 + z)` has the power series with coefficients
`oneSubMulDigammaCoeff` at `0`. -/
private theorem hasFPowerSeriesAt_one_sub_mul_digamma_one_add :
    HasFPowerSeriesAt (fun z : ℂ => 1 - z * digamma (1 + z))
      (FormalMultilinearSeries.ofScalars ℂ oneSubMulDigammaCoeff) 0 := by
  refine ⟨1, ?_, one_pos, fun {y} hy => ?_⟩
  · exact FormalMultilinearSeries.le_radius_ofScalars_of_summable _ fun z _ hz =>
      (hasSum_oneSubMulDigammaCoeff
        (TauCeti.eNorm_lt_ofReal_iff.1 (by rwa [ENNReal.ofReal_one]))).summable
  · have hy' : ‖y‖ < 1 :=
      TauCeti.eNorm_lt_ofReal_iff.1 (by rw [ENNReal.ofReal_one]; exact mem_eball_zero_iff.mp hy)
    simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      hasSum_oneSubMulDigammaCoeff hy'

/-- **The logarithmic derivative of the reciprocal Gamma function**, cleared of its poles: if `z`
is not a negative integer, then `z (1 / Γ)'(z) = (1 - z ψ(1 + z)) / Γ(z)`. At `z = 0` both sides
vanish. -/
theorem mul_deriv_inv_Gamma {z : ℂ} (hz : ∀ m : ℕ, z ≠ -((m : ℂ) + 1)) :
    z * deriv (fun w : ℂ => (Gamma w)⁻¹) z = (1 - z * digamma (1 + z)) * (Gamma z)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [zero_mul, Gamma_zero, inv_zero, mul_zero]
  have hs : ∀ m : ℕ, z ≠ -m := by
    rintro (_ | m)
    · rwa [Nat.cast_zero, neg_zero]
    · rw [Nat.cast_succ]
      exact hz m
  have hG : Gamma z ≠ 0 := Gamma_ne_zero hs
  have hd : HasDerivAt (fun w : ℂ => (Gamma w)⁻¹) (-deriv Gamma z / Gamma z ^ 2) z :=
    (differentiableAt_Gamma z hs).hasDerivAt.inv hG
  rw [hd.deriv, add_comm 1 z, digamma_apply_add_one z hs, digamma_def, logDeriv_apply]
  field_simp
  ring

/-- The convolution form of the recurrence: `k c_k = ∑_{j ≤ k} b_j c_{k-j}`, where the `b_j` are
the Maclaurin coefficients of `1 - z ψ(1 + z)`. -/
private theorem natCast_mul_invGammaCoeff (k : ℕ) :
    (k : ℂ) * invGammaCoeff k =
      ∑ j ∈ range (k + 1), oneSubMulDigammaCoeff j * invGammaCoeff (k - j) := by
  have hf : AnalyticAt ℂ (fun z : ℂ => (Gamma z)⁻¹) 0 :=
    Differentiable.analyticAt (by simpa only [one_div] using differentiable_one_div_Gamma) 0
  have hg := hasFPowerSeriesAt_one_sub_mul_digamma_one_add
  have heq : (fun z : ℂ => z) * deriv (fun w : ℂ => (Gamma w)⁻¹) =ᶠ[𝓝 0]
      (fun z : ℂ => 1 - z * digamma (1 + z)) * fun z : ℂ => (Gamma z)⁻¹ := by
    filter_upwards [Metric.ball_mem_nhds 0 one_pos] with z hz
    refine mul_deriv_inv_Gamma fun m (h : z = -((m : ℂ) + 1)) => ?_
    rw [mem_ball_zero_iff, h, norm_neg, ← Nat.cast_succ, norm_natCast] at hz
    exact absurd hz (not_lt.mpr (by exact_mod_cast Nat.succ_pos m))
  have hT := TauCeti.taylorSeries_congr heq
  rw [TauCeti.taylorSeries_mul (f := fun z : ℂ => z) analyticAt_id hf.deriv,
    TauCeti.taylorSeries_mul hg.analyticAt hf,
    TauCeti.taylorSeries_id, ← TauCeti.derivative_taylorSeries hf] at hT
  have hR : PowerSeries.coeff k (TauCeti.taylorSeries (fun z : ℂ => 1 - z * digamma (1 + z)) 0 *
      TauCeti.taylorSeries (fun z : ℂ => (Gamma z)⁻¹) 0) =
      ∑ j ∈ range (k + 1), oneSubMulDigammaCoeff j * invGammaCoeff (k - j) := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [hg.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      coeff_taylorSeries_inv_Gamma]
  rw [← hR, ← hT]
  cases k with
  | zero => rw [PowerSeries.coeff_zero_X_mul, Nat.cast_zero, zero_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_taylorSeries_inv_Gamma]
    push_cast
    ring

/-- **The recurrence for the Maclaurin coefficients of the reciprocal Gamma function**
(DLMF 5.7.2): `(k - 1) c_k = γ c_{k-1} + ∑_{j = 2}^{k-1} (-1) ^ (j + 1) ζ(j) c_{k-j}`. For
`k ≤ 2` the sum is empty; for `k = 0` and `k = 1` both sides are `0`, and `k - 1` in the indices
is the truncated difference of natural numbers. -/
theorem invGammaCoeff_recurrence (k : ℕ) :
    ((k : ℂ) - 1) * invGammaCoeff k =
      Real.eulerMascheroniConstant * invGammaCoeff (k - 1) +
        ∑ j ∈ Icc 2 (k - 1), (-1) ^ (j + 1) * riemannZeta j * invGammaCoeff (k - j) := by
  obtain _ | _ | m := k
  · simp
  · simp
  · have h := natCast_mul_invGammaCoeff (m + 2)
    rw [sum_range_succ, sum_range_succ', sum_range_succ'] at h
    have hsum : ∑ j ∈ Icc 2 (m + 1), (-1 : ℂ) ^ (j + 1) * riemannZeta j *
        invGammaCoeff (m + 2 - j) = ∑ i ∈ range m, oneSubMulDigammaCoeff (i + 1 + 1) *
          invGammaCoeff (m + 2 - (i + 1 + 1)) := by
      rw [range_eq_Ico, sum_Ico_add' (fun j => oneSubMulDigammaCoeff j * invGammaCoeff (m + 2 - j))
        0 m 2, zero_add, ← Finset.Ico_add_one_right_eq_Icc]
      refine sum_congr rfl fun j hj => ?_
      have hj2 : 2 ≤ j := (mem_Ico.mp hj).1
      have hj0 : j ≠ 0 := by lia
      have hj1 : j ≠ 1 := by lia
      simp only [oneSubMulDigammaCoeff, hj0, hj1, ↓reduceIte]
    rw [Nat.sub_self, invGammaCoeff_zero, mul_zero, add_zero, ← hsum] at h
    simp only [oneSubMulDigammaCoeff, ↓reduceIte, zero_add, one_ne_zero, Nat.sub_zero] at h
    rw [Nat.add_sub_cancel]
    push_cast at h ⊢
    linear_combination h

/-- The quadratic Maclaurin coefficient of `1 / Γ` is Euler's constant `γ`. -/
@[simp]
theorem invGammaCoeff_two : invGammaCoeff 2 = Real.eulerMascheroniConstant := by
  have h := invGammaCoeff_recurrence 2
  simp only [Nat.reduceSub, invGammaCoeff_one, mul_one, Nat.cast_ofNat] at h
  rw [Icc_eq_empty (by decide), sum_empty, add_zero] at h
  linear_combination h

end Complex
