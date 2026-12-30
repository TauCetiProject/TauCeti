/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT 5.6 High
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SumIntegralComparisons
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Poisson summation for the Cauchy kernel

For `y > 0`, Poisson summation identifies the two-sided exponential lattice
sum with the lattice sum of its Cauchy Fourier transform. Combined with the
geometric lattice series, this evaluates the full Cauchy lattice sum.

## Main results

* `TauCeti.tsum_exp_neg_mul_abs_int_eq_tsum_div`: the real-valued Poisson identity.
* `TauCeti.tsum_int_inv_sq_add_sq`, `TauCeti.hasSum_int_inv_sq_add_sq`: the Cauchy lattice sum in
  exponential form, and its convergence, for `y ≠ 0`.
* `TauCeti.hasSum_int_neg_one_zpow_mul_inv_sq_add_sq`: the alternating Cauchy lattice sum
  `∑_{n ∈ ℤ} (-1) ^ n / (y² + n²) = π / (y sinh (π y))` for `y ≠ 0`.

## Provenance

Adapted from `ForTauCeti/Analysis/Fourier/Poisson/CauchyLattice.lean`
in AIQ-Kitware/aiq-dkps-formalization (Apache-2.0; Jon Crall and GPT 5.6 High).
-/

public section

namespace TauCeti

open MeasureTheory Set Filter Asymptotics
open scoped BigOperators FourierTransform

noncomputable section

/-- **Poisson summation for the Cauchy lattice.** For `y > 0`, the lattice sum of
`exp (-2π y |n|)` is the sum of its sampled Cauchy Fourier transform. -/
private theorem tsum_cexp_neg_mul_abs_int_eq_tsum_div {y : ℝ} (hy : 0 < y) :
    (∑' n : ℤ,
      Complex.exp ((-(2 * Real.pi * y * |(n : ℝ)|) : ℝ) : ℂ)) =
    ∑' n : ℤ, ((y / (Real.pi * (y ^ 2 + (n : ℝ) ^ 2)) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun t => Complex.exp ((-(2 * Real.pi * y * |t|) : ℝ) : ℂ)
  have hscale : 0 < 2 * Real.pi * y := by positivity
  have hfContinuous : Continuous f := by
    dsimp only [f]
    fun_prop
  have hfDecay : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
    refine IsLittleO.isBigO (IsLittleO.of_norm_left ?_)
    simpa only [f, Complex.norm_exp, Complex.ofReal_re] using
      exp_neg_mul_abs_isLittleO_abs_rpow_cocompact hscale (-2)
  set γ : NNReal := ⟨y, hy.le⟩
  have hγ_coe : (γ : ℝ) = y := NNReal.coe_mk y hy.le
  have hγ : γ ≠ 0 := fun hz => hy.ne' (hγ_coe ▸ congrArg (fun u : NNReal => (u : ℝ)) hz)
  have hFourierCauchy : 𝓕 f = fun x : ℝ =>
      (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ) := by
    simpa only [f, hγ_coe, Complex.ofReal_exp] using
      funext (TauCeti.Probability.fourier_exp_neg_mul_abs_eq_cauchyPDFReal_zero_loc hγ)
  have hFourier : 𝓕 f = fun x : ℝ =>
      ((y / (Real.pi * (y ^ 2 + x ^ 2)) : ℝ) : ℂ) := by
    rw [hFourierCauchy]
    funext x
    congr 1
    rw [ProbabilityTheory.cauchyPDFReal_def]
    simp only [sub_zero, hγ_coe]
    have hden : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    rw [add_comm (y ^ 2) (x ^ 2)]
    field_simp [Real.pi_ne_zero, hden]
  have hFourierDecay : (𝓕 f) =O[cocompact ℝ]
      (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
    rw [hFourierCauchy]
    refine IsBigO.of_norm_left ?_
    simpa only [Complex.norm_real] using
      (TauCeti.Probability.cauchyPDFReal_zero_loc_isBigO_rpow_neg_two γ).norm_left
  have hPoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay
    hfContinuous (by norm_num : (1 : ℝ) < 2) hfDecay hFourierDecay 0
  simpa only [f, zero_add, hFourier, Int.cast_zero, QuotientAddGroup.mk_zero,
    AddCircle.fourier_eval_zero, mul_one] using hPoisson

/-- **Real Cauchy Poisson identity.** For `y > 0`, the sum over integers of
`exp (-2π y |n|)` equals the sum of `y / (π (y² + n²))`. -/
theorem tsum_exp_neg_mul_abs_int_eq_tsum_div {y : ℝ} (hy : 0 < y) :
    (∑' n : ℤ, Real.exp (-(2 * Real.pi * y * |(n : ℝ)|))) =
      ∑' n : ℤ, y / (Real.pi * (y ^ 2 + (n : ℝ) ^ 2)) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_tsum, Complex.ofReal_exp] using
    (tsum_cexp_neg_mul_abs_int_eq_tsum_div hy)

/-- The Cauchy lattice sum for `y > 0`. -/
private theorem tsum_int_inv_sq_add_sq_of_pos {y : ℝ} (hy : 0 < y) :
    (∑' n : ℤ, (y ^ 2 + (n : ℝ) ^ 2)⁻¹) =
      (Real.pi / y) *
        ((1 + Real.exp (-(2 * Real.pi * y))) /
          (1 - Real.exp (-(2 * Real.pi * y)))) := by
  have hscale : 0 < 2 * Real.pi * y := by positivity
  have hPoissonReal := tsum_exp_neg_mul_abs_int_eq_tsum_div hy
  -- Pull out the common scalar in the Cauchy sum before rearranging.
  have hscaled :
      (∑' n : ℤ, y / (Real.pi * (y ^ 2 + (n : ℝ) ^ 2))) =
        (y / Real.pi) * ∑' n : ℤ, (y ^ 2 + (n : ℝ) ^ 2)⁻¹ := by
    calc
      (∑' n : ℤ, y / (Real.pi * (y ^ 2 + (n : ℝ) ^ 2))) =
          ∑' n : ℤ, (y / Real.pi) * (y ^ 2 + (n : ℝ) ^ 2)⁻¹ := by
        apply tsum_congr
        intro n
        have hden : y ^ 2 + (n : ℝ) ^ 2 ≠ 0 := by
          nlinarith [sq_nonneg (n : ℝ)]
        field_simp [Real.pi_ne_zero, hden]
      _ = (y / Real.pi) * ∑' n : ℤ, (y ^ 2 + (n : ℝ) ^ 2)⁻¹ :=
        tsum_mul_left
  have hgeom :
      (∑' n : ℤ, Real.exp (-(2 * Real.pi * y * |(n : ℝ)|))) =
        (1 + Real.exp (-(2 * Real.pi * y))) /
          (1 - Real.exp (-(2 * Real.pi * y))) := by
    exact tsum_int_exp_neg_mul_abs hscale
  have heq :
      (y / Real.pi) * ∑' n : ℤ, (y ^ 2 + (n : ℝ) ^ 2)⁻¹ =
        (1 + Real.exp (-(2 * Real.pi * y))) /
          (1 - Real.exp (-(2 * Real.pi * y))) := by
    rw [← hscaled, ← hPoissonReal]
    exact hgeom
  calc
    (∑' n : ℤ, (y ^ 2 + (n : ℝ) ^ 2)⁻¹) =
        (Real.pi / y) * ((y / Real.pi) *
          ∑' n : ℤ, (y ^ 2 + (n : ℝ) ^ 2)⁻¹) := by
      field_simp [Real.pi_ne_zero, hy.ne']
    _ = (Real.pi / y) *
          ((1 + Real.exp (-(2 * Real.pi * y))) /
            (1 - Real.exp (-(2 * Real.pi * y)))) := by
      rw [heq]

/-- **Convergence of the Cauchy lattice sum.** For `y ≠ 0`, the sum over the integers of
`1 / (y² + n²)` converges to `(π / y) * (1 + e^{-2πy}) / (1 - e^{-2πy})`. -/
theorem hasSum_int_inv_sq_add_sq {y : ℝ} (hy : y ≠ 0) :
    HasSum (fun n : ℤ ↦ (y ^ 2 + (n : ℝ) ^ 2)⁻¹) ((Real.pi / y) *
      ((1 + Real.exp (-(2 * Real.pi * y))) / (1 - Real.exp (-(2 * Real.pi * y))))) := by
  wlog hy₀ : 0 < y generalizing y
  · -- Both sides are even in `y`.
    convert this (neg_ne_zero.mpr hy) (neg_pos.mpr (hy.lt_of_le (not_lt.mp hy₀))) using 1
    · simp only [neg_sq]
    · have hE : Real.exp (-(2 * Real.pi * y)) ≠ 1 := by simp [hy, Real.pi_ne_zero]
      have h₁ : 1 - Real.exp (-(2 * Real.pi * y)) ≠ 0 := sub_ne_zero.mpr hE.symm
      have h₂ : Real.exp (-(2 * Real.pi * y)) - 1 ≠ 0 := sub_ne_zero.mpr hE
      have h₃ := Real.exp_pos (-(2 * Real.pi * y))
      rw [mul_neg, Real.exp_neg (-(2 * Real.pi * y))]
      generalize Real.exp (-(2 * Real.pi * y)) = E at *
      field_simp
      ring
  rw [← tsum_int_inv_sq_add_sq_of_pos hy₀]
  simpa only [add_zero, Real.rpow_neg_one, add_comm] using
    (summable_int_add_sq_add_sq_rpow_neg 0 y (s := 1) (by norm_num)).hasSum

/-- **Cauchy lattice sum.** For `y ≠ 0`, the sum over integers of
`1 / (y² + n²)` equals `(π / y) * (1 + exp (-2πy)) / (1 - exp (-2πy))`. -/
theorem tsum_int_inv_sq_add_sq {y : ℝ} (hy : y ≠ 0) :
    (∑' n : ℤ, (y ^ 2 + (n : ℝ) ^ 2)⁻¹) = (Real.pi / y) *
      ((1 + Real.exp (-(2 * Real.pi * y))) / (1 - Real.exp (-(2 * Real.pi * y)))) :=
  (hasSum_int_inv_sq_add_sq hy).tsum_eq

/-- The alternating Cauchy lattice sum for `y > 0`. -/
private theorem hasSum_int_neg_one_zpow_mul_inv_sq_add_sq_of_pos {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℤ ↦ (-1 : ℝ) ^ n * (y ^ 2 + (n : ℝ) ^ 2)⁻¹)
      (Real.pi / (y * Real.sinh (Real.pi * y))) := by
  -- The sum is twice the sum over the even integers, a Cauchy sum for `y / 2`, minus the full sum.
  have hterm (n : ℤ) : 2 * (y ^ 2 + ((2 * n : ℤ) : ℝ) ^ 2)⁻¹ =
      1 / 2 * ((y / 2) ^ 2 + (n : ℝ) ^ 2)⁻¹ := by
    have : (y / 2) ^ 2 + (n : ℝ) ^ 2 ≠ 0 := by positivity
    have : y ^ 2 + (2 * (n : ℝ)) ^ 2 ≠ 0 := by positivity
    push_cast
    field_simp
  have hinj : Function.Injective fun n : ℤ ↦ 2 * n := mul_right_injective₀ two_ne_zero
  have heven := (hinj.hasSum_iff (f := fun n : ℤ ↦
    if Even n then 2 * (y ^ 2 + (n : ℝ) ^ 2)⁻¹ else 0) fun n hn ↦ ite_eq_right fun h ↦ hn ?_).mp
      (((hasSum_int_inv_sq_add_sq (half_pos hy).ne').mul_left (1 / 2)).congr_fun fun n ↦ ?_)
  rotate_left
  · obtain ⟨m, rfl⟩ := h.two_dvd
    exact ⟨m, rfl⟩
  · rw [Function.comp_apply, ite_eq_left (even_two_mul n), hterm]
  convert heven.sub (hasSum_int_inv_sq_add_sq hy.ne') using 1
  · funext n
    rw [neg_one_zpow_eq_ite]
    split_ifs <;> ring
  · have hE : Real.exp (-(Real.pi * y)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    have h₁ : Real.exp (-(2 * Real.pi * (y / 2))) = Real.exp (-(Real.pi * y)) := by ring_nf
    have h₂ : Real.exp (-(2 * Real.pi * y)) = Real.exp (-(Real.pi * y)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; ring_nf
    have h₃ : Real.sinh (Real.pi * y) =
        (1 - Real.exp (-(Real.pi * y)) ^ 2) / (2 * Real.exp (-(Real.pi * y))) := by
      rw [Real.sinh_eq, ← neg_neg (Real.pi * y), Real.exp_neg (-(Real.pi * y)), neg_neg]
      field_simp
    have h₄ := Real.exp_pos (-(Real.pi * y))
    rw [h₁, h₂, h₃]
    generalize Real.exp (-(Real.pi * y)) = E at *
    have h₅ : 1 - E ≠ 0 := by linarith
    have h₆ : 1 - E ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring

/-- **Alternating Cauchy lattice sum.** For `y ≠ 0`, the sum over the integers of
`(-1) ^ n / (y² + n²)` equals `π / (y * sinh (π * y))`. -/
theorem hasSum_int_neg_one_zpow_mul_inv_sq_add_sq {y : ℝ} (hy : y ≠ 0) :
    HasSum (fun n : ℤ ↦ (-1 : ℝ) ^ n * (y ^ 2 + (n : ℝ) ^ 2)⁻¹)
      (Real.pi / (y * Real.sinh (Real.pi * y))) := by
  rcases hy.lt_or_gt with hy | hy
  · simpa using hasSum_int_neg_one_zpow_mul_inv_sq_add_sq_of_pos (neg_pos.mpr hy)
  · exact hasSum_int_neg_one_zpow_mul_inv_sq_add_sq_of_pos hy

end

end TauCeti
