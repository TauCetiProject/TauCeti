/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.PSeries
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Interval
import TauCeti.Analysis.SpecialFunctions.Complex.Log.UnitCircle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.DirichletSineSum

/-!
# Cardinal-sine Fourier expansion of `θ ↦ exp (π i x θ)` on `(-1, 1)`

On `[-1, 1]`, the `k`-th Fourier coefficient of the complex exponential `θ ↦ exp (π i x θ)` is
`sinc (π (x - k))`. This file proves that the symmetric Fourier partial sums

`S_N(x, θ) = ∑_{k = -N}^N sinc (π (x - k)) exp (π i k θ)`

are bounded in norm uniformly in both `N : ℕ` and `θ : ℝ`
(`TauCeti.exists_bound_sum_Icc_sinc_mul_exp`), converge pointwise to `exp (π i x θ)` for every
`θ ∈ (-1, 1)` (`TauCeti.tendsto_sum_Icc_sinc_mul_exp`), and converge to the jump midpoint
`cos (π x)` at the boundary points `θ = ±1`, where `exp (π i k θ) = (-1)^k`
(`TauCeti.tendsto_sum_Icc_sinc_mul_neg_one_zpow`).

## Method of proof

Subtracting `i sin (π x) θ` from `exp (π i x θ)` cancels the jump between `θ = -1` and `θ = 1`,
producing a continuous function on `[-1, 1]` whose Fourier coefficients decay like `O(k⁻²)` and are
therefore absolutely summable (`TauCeti.hasSum_fourier_smul_fourierCoeffOn`). The linear remainder
pairs its `±m` Fourier terms into the shifted Dirichlet sine sums
`-(2 / π) ∑_{k = 1}^N sin (k (π θ + π)) / k`, which are uniformly bounded
(`TauCeti.abs_sum_Icc_sin_div_le`), converge to `θ` on `(-1, 1)`
(`Real.tendsto_sum_Icc_sin_mul_div`), and vanish identically at `θ = ±1`.

## Main results

* `TauCeti.exists_bound_sum_Icc_sinc_mul_exp`: uniform norm bound on the symmetric cardinal-sine
  partial sums over all `N : ℕ` and `θ : ℝ`.
* `TauCeti.tendsto_sum_Icc_sinc_mul_exp`: pointwise convergence to `exp (π i x θ)` on `(-1, 1)`.
* `TauCeti.tendsto_sum_Icc_sinc_mul_neg_one_zpow`: convergence of the alternating cardinal-sine sum
  `∑_{k = -N}^N sinc (π (x - k)) (-1)^k` to `cos (π x)` at the boundary `θ = ±1`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real
open scoped Topology

namespace TauCeti

/-- The `k`-th Fourier coefficient on `[-1, 1]` of `θ ↦ exp (π i x θ)` is `sinc (π (x - k))`. -/
private theorem fourierCoeffOn_exp_pi_mul (x : ℝ) (k : ℤ) :
    AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1)
        (fun θ : ℝ ↦ cexp (π * x * θ * I)) k =
      (Real.sinc (π * (x - k)) : ℂ) := by
  have hF := (fourier_indicator_Icc_eq_intervalIntegral (by norm_num : (-1 : ℝ) ≤ 1)
    (1 : ℝ → ℂ) (((k : ℝ) - x) / 2)).symm.trans
    (fourier_indicator_Icc_one (by norm_num : (-1 : ℝ) ≤ 1) (((k : ℝ) - x) / 2))
  rw [AddCircle.fourierCoeffOn_eq_integral]
  have hfn : ∀ θ : ℝ,
      AddCircle.fourier (-k) (↑θ : AddCircle ((1 : ℝ) - -1)) • cexp (π * x * θ * I) =
      cexp (↑(-2 * π * θ * (((k : ℝ) - x) / 2)) * I) • (1 : ℝ → ℂ) θ := fun θ ↦ by
    rw [smul_eq_mul, Pi.one_apply, smul_eq_mul, mul_one, AddCircle.fourier_coe_apply,
      show (1 : ℝ) - -1 = 2 by norm_num, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  simp_rw [hfn]
  rw [hF]
  have harg : π * (1 - -1) * (((k : ℝ) - x) / 2) = -(π * (x - k)) := by ring
  rw [harg, Real.sinc_neg, Complex.real_smul]
  simp only [show (-1 : ℝ) + 1 = 0 by norm_num, mul_zero, zero_mul, neg_zero, ofReal_zero,
    Complex.exp_zero, one_mul]
  push_cast
  ring

/-- The `k`-th Fourier coefficient on `[-1, 1]` of `θ ↦ (θ : ℂ)` is `i (-1)^k / (π k)` (which
vanishes at `k = 0` by division by zero). -/
private theorem fourierCoeffOn_ofReal_Icc (k : ℤ) :
    AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun θ : ℝ ↦ (θ : ℂ)) k =
      I * (-1 : ℂ) ^ k / (π * k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [AddCircle.fourierCoeffOn_eq_integral, neg_zero, AddCircle.fourier_zero, one_smul,
      Int.cast_zero, mul_zero, div_zero]
    rw [intervalIntegral.integral_ofReal, integral_id]
    norm_num
  · have h1 : AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1)
        (fun _ : ℝ ↦ (1 : ℂ)) k = 0 := by
      simpa [hk] using TauCeti.fourierCoeffOn_fourier (by norm_num : (-1 : ℝ) < 1) 0 k
    have hderiv : ∀ θ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := fun θ _ ↦ by
      simpa using (hasDerivAt_id' θ).ofReal_comp
    have hibp := AddCircle.fourierCoeffOn_of_hasDerivAt (by norm_num : (-1 : ℝ) < 1) hk hderiv
      intervalIntegrable_const
    have hf : AddCircle.fourier (-k) (↑(-1 : ℝ) : AddCircle ((1 : ℝ) - -1)) = (-1 : ℂ) ^ k := by
      rw [AddCircle.fourier_coe_apply, show (1 : ℝ) - -1 = 2 by norm_num,
        show 2 * ↑π * I * ↑(-k) * ↑(-1 : ℝ) / ↑(2 : ℝ) = ↑k * (↑π * I) by push_cast; field_simp,
        Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
    rw [hibp, h1, hf]
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring

/-- Pairing the `±m` terms of the sawtooth Fourier series gives the `m`-th shifted sine term. -/
private theorem sawtooth_pair_term (m : ℕ) (θ : ℝ) :
    (I * (-1 : ℂ) ^ (m : ℤ) / (π * (m : ℤ))) * cexp (π * (m : ℤ) * θ * I) +
        (I * (-1 : ℂ) ^ (-(m : ℤ)) / (π * (-(m : ℤ)))) * cexp (π * (-(m : ℤ)) * θ * I) =
      ((-(2 / π) * (Real.sin (m * (π * θ + π)) / m) : ℝ) : ℂ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hneg : (-1 : ℂ) ^ (-(m : ℤ)) = (-1 : ℂ) ^ (m : ℤ) := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have hsin : Real.sin (m * (π * θ + π)) = (-1 : ℝ) ^ m * Real.sin (m * (π * θ)) := by
    rw [mul_add, Real.sin_add_nat_mul_pi]
  have hcsin : cexp (π * m * θ * I) - cexp (-(π * m * θ * I)) =
      2 * I * (Real.sin (m * (π * θ)) : ℂ) := by
    have h1 : (π : ℂ) * m * θ * I = ((m * (π * θ) : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg, ofReal_sin]
    ring
  have hpow : (-1 : ℂ) ^ (m : ℤ) = ((-1 : ℝ) ^ m : ℂ) := by simp
  have heq : (π : ℂ) * -(m : ℂ) * θ * I = -(π * m * θ * I) := by ring
  have hdenom : (π : ℂ) * -(m : ℂ) = -(π * m) := by ring
  rw [hneg, hsin, Int.cast_natCast, heq, hdenom, div_neg, neg_mul,
    ← sub_eq_add_neg, ← mul_sub, hcsin, hpow]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  simp only [ofReal_mul, ofReal_neg, ofReal_div, ofReal_ofNat, ofReal_pow, ofReal_one,
    ofReal_natCast]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Symmetric partial sums of the sawtooth Fourier series equal `-(2 / π)` times the shifted
Dirichlet sine sum. -/
private theorem sum_Icc_sawtooth_mul_exp (N : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (I * (-1 : ℂ) ^ k / (π * k)) * cexp (π * k * θ * I) =
      ((-(2 / π) * ∑ k ∈ Finset.Icc 1 N, Real.sin (k * (π * θ + π)) / k : ℝ) : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hpair := sawtooth_pair_term (N + 1) θ
    rw [Nat.cast_succ, Finset.sum_Icc_neg_natCast_succ, ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), mul_add, ofReal_add]
    rw [Nat.cast_succ] at hpair
    simp only [Int.cast_neg] at hpair ⊢
    linear_combination hpair

/-- The continuous periodic part obtained by subtracting the linear jump `i sin (π x) θ` from
`exp (π i x θ)`. -/
private def periodicPart (x θ : ℝ) : ℂ :=
  cexp (π * x * θ * I) - I * (Real.sin (π * x) : ℂ) * θ

/-- Formula for the Fourier coefficients of `periodicPart x` on `[-1, 1]`. -/
private theorem fourierCoeffOn_periodicPart (x : ℝ) (k : ℤ) :
    AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k =
      (Real.sinc (π * (x - k)) : ℂ) -
        I * (Real.sin (π * x) : ℂ) * (I * (-1 : ℂ) ^ k / (π * k)) := by
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ cexp (π * x * θ * I)) volume (-1) 1 :=
    (by fun_prop : Continuous fun θ : ℝ ↦ cexp (π * x * θ * I)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ I * (Real.sin (π * x) : ℂ) * θ) volume (-1) 1 :=
    (by fun_prop : Continuous fun θ : ℝ ↦ I * (Real.sin (π * x) : ℂ) * θ).intervalIntegrable _ _
  have hdef : periodicPart x =
      fun θ : ℝ ↦ cexp (π * x * θ * I) - I * (Real.sin (π * x) : ℂ) * θ := rfl
  rw [hdef, TauCeti.fourierCoeffOn_sub (by norm_num : (-1 : ℝ) < 1) hi1 hi2,
    fourierCoeffOn_exp_pi_mul, AddCircle.fourierCoeffOn_const_mul, fourierCoeffOn_ofReal_Icc]

/-- Off `k = 0` and `k = x`, the `k`-th Fourier coefficient of `periodicPart x` simplifies to
`(-1)^k sin (π x) x / (π k (x - k))`. -/
private theorem fourierCoeffOn_periodicPart_of_ne (x : ℝ) {k : ℤ} (hk0 : k ≠ 0)
    (hkx : (k : ℝ) ≠ x) :
    AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k =
      (-1 : ℂ) ^ k * (Real.sin (π * x) : ℂ) * x / (π * k * (x - k)) := by
  have hxmk : π * (x - k) ≠ 0 := mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hkx.symm)
  have hsin : Real.sin (π * (x - k)) = (-1 : ℝ) ^ k * Real.sin (π * x) := by
    rw [show π * (x - k) = π * x - k * π by ring, Real.sin_sub_int_mul_pi]
  rw [fourierCoeffOn_periodicPart, Real.sinc_of_ne_zero hxmk, hsin]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0
  have hxmkC : (x : ℂ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkx.symm)
  simp only [ofReal_div, ofReal_mul, ofReal_zpow, ofReal_neg, ofReal_one, ofReal_sub,
    ofReal_intCast]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Tail bound `‖c_k(periodicPart x)‖ ≤ (2 |x| / π) / k²` for `2 |x| + 1 ≤ |k|`. -/
private theorem norm_fourierCoeffOn_periodicPart_le (x : ℝ) {k : ℤ}
    (hge : 2 * |x| + 1 ≤ |(k : ℝ)|) :
    ‖AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k‖ ≤
      (2 * |x| / π) * (1 / (k : ℝ) ^ 2) := by
  have hkpos : (0 : ℝ) < |(k : ℝ)| := by linarith [abs_nonneg x]
  have hk0 : k ≠ 0 := Int.cast_ne_zero.mp (abs_pos.mp hkpos)
  have hxmk_ge : |(k : ℝ)| / 2 ≤ |x - (k : ℝ)| := by
    have htri := abs_sub_abs_le_abs_sub (k : ℝ) x
    rw [abs_sub_comm] at htri
    linarith [abs_nonneg x]
  have hkx : (k : ℝ) ≠ x := fun heq ↦ by
    have : |x - (k : ℝ)| = 0 := by rw [heq, sub_self, abs_zero]
    linarith
  rw [fourierCoeffOn_periodicPart_of_ne x hk0 hkx]
  simp only [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Complex.ofReal_intCast,
    ← Complex.ofReal_sub]
  calc |Real.sin (π * x)| * |x| / (π * |(k : ℝ)| * |x - (k : ℝ)|)
      ≤ 1 * |x| / (π * |(k : ℝ)| * (|(k : ℝ)| / 2)) := by
        gcongr
        exact Real.abs_sin_le_one _
    _ = (2 * |x| / π) * (1 / (k : ℝ) ^ 2) := by
        rw [← sq_abs (k : ℝ)]
        field_simp [Real.pi_ne_zero, hkpos.ne']

/-- The Fourier coefficients of `periodicPart x` on `[-1, 1]` are absolutely summable, since
they decay like `O(k⁻²)`. -/
private theorem summable_norm_fourierCoeffOn_periodicPart (x : ℝ) :
    Summable fun k : ℤ ↦
      ‖AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k‖ := by
  have hmaj : Summable fun k : ℤ ↦ (2 * |x| / π) * (1 / (k : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (2 * |x| / π)
  refine Summable.of_norm_bounded_eventually hmaj ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_Icc (-⌈2 * |x| + 1⌉) ⌈2 * |x| + 1⌉).subset fun k hk ↦ ?_
  by_contra hnot
  apply hk
  rw [norm_norm]
  refine norm_fourierCoeffOn_periodicPart_le x ?_
  have hgt : ⌈2 * |x| + 1⌉ < |k| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h | h <;> rw [lt_abs]
    · exact Or.inr (by omega)
    · exact Or.inl h
  have hgt' : (⌈2 * |x| + 1⌉ : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hgt.le
  exact (Int.le_ceil _).trans hgt'

/-- Decomposition of the cardinal-sine partial sum into the `periodicPart` partial sum and the
shifted Dirichlet sine sum. -/
private theorem sum_Icc_sinc_mul_exp_eq (x : ℝ) (N : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (Real.sinc (π * (x - k)) : ℂ) * cexp (π * k * θ * I) =
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k *
            cexp (π * k * θ * I)) +
        I * (Real.sin (π * x) : ℂ) *
          ((-(2 / π) * ∑ k ∈ Finset.Icc 1 N, Real.sin (k * (π * θ + π)) / k : ℝ) : ℂ) := by
  rw [← sum_Icc_sawtooth_mul_exp N θ, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourierCoeffOn_periodicPart x k]
  ring

/-- The symmetric Fourier partial sums of `periodicPart x` converge pointwise on `[-1, 1]`. -/
private theorem tendsto_sum_Icc_fourierCoeffOn_periodicPart (x : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k *
          cexp (π * k * θ * I))
      atTop (𝓝 (periodicPart x θ)) := by
  have hcont : ContinuousOn (periodicPart x) (Set.Icc (-1) 1) := by
    unfold periodicPart; fun_prop
  have hhas := TauCeti.hasSum_fourier_smul_fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) hcont
    (summable_norm_fourierCoeffOn_periodicPart x) hθ
  refine (hhas.comp Finset.tendsto_Icc_neg).congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [smul_eq_mul, mul_comm, AddCircle.fourier_coe_apply, show (1 : ℝ) - -1 = 2 by norm_num]
  congr 2; push_cast; field_simp

/-- **Uniform bound on the cardinal-sine partial sums.** For every `x : ℝ`, the symmetric Fourier
partial sums `∑_{k = -N}^N sinc (π (x - k)) exp (π i k θ)` are bounded in norm uniformly in both
`N : ℕ` and `θ : ℝ`. -/
theorem exists_bound_sum_Icc_sinc_mul_exp (x : ℝ) :
    ∃ C : ℝ, ∀ (N : ℕ) (θ : ℝ),
      ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (x - k)) : ℂ) * cexp (π * k * θ * I)‖ ≤ C := by
  have hsum := summable_norm_fourierCoeffOn_periodicPart x
  refine ⟨(∑' k : ℤ, ‖AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k‖) +
    |Real.sin (π * x)| * (2 / π * (1 + 2 * π)), fun N θ ↦ ?_⟩
  rw [sum_Icc_sinc_mul_exp_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            ‖AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k *
              cexp (π * k * θ * I)‖
        = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            ‖AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have harg : (π : ℂ) * k * θ * I = ((π * k * θ : ℝ) : ℂ) * I := by push_cast; ring
          rw [norm_mul, harg, norm_exp_ofReal_mul_I, mul_one]
      _ ≤ ∑' k : ℤ,
            ‖AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k‖ :=
          hsum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
  · simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos two_pos Real.pi_pos)]
    gcongr
    exact TauCeti.abs_sum_Icc_sin_div_le N (π * θ + π)

/-- **Pointwise convergence of the cardinal-sine Fourier series on `(-1, 1)`.** For every `x : ℝ`
and `θ ∈ (-1, 1)`, the symmetric partial sums `∑_{k = -N}^N sinc (π (x - k)) exp (π i k θ)`
converge to `exp (π i x θ)`. The open interval is sharp: at `θ = ±1` they converge to `cos (π x)`
(`TauCeti.tendsto_sum_Icc_sinc_mul_neg_one_zpow`), which equals `0 ≠ ±i` at `x = 1 / 2`. -/
theorem tendsto_sum_Icc_sinc_mul_exp (x : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (x - k)) : ℂ) * cexp (π * k * θ * I)) atTop
      (𝓝 (cexp (π * x * θ * I))) := by
  simp_rw [sum_Icc_sinc_mul_exp_eq]
  have h1 := tendsto_sum_Icc_fourierCoeffOn_periodicPart x (Set.Ioo_subset_Icc_self hθ)
  have harg : π * θ + π ∈ Set.Ioo 0 (2 * π) := by
    obtain ⟨hlo, hhi⟩ := hθ
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have h2 : Tendsto (fun N : ℕ ↦
      ((-(2 / π) * ∑ k ∈ Finset.Icc 1 N, Real.sin (k * (π * θ + π)) / k : ℝ) : ℂ))
      atTop (𝓝 (θ : ℂ)) := by
    have hr := (Real.tendsto_sum_Icc_sin_mul_div harg).const_mul (-(2 / π))
    have hval : -(2 / π) * ((π - (π * θ + π)) / 2) = θ := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hval] at hr
    exact (Complex.continuous_ofReal.tendsto θ).comp hr
  have hlim : periodicPart x θ + I * (Real.sin (π * x) : ℂ) * θ = cexp (π * x * θ * I) := by
    simp [periodicPart]
  rw [← hlim]
  exact h1.add (h2.const_mul _)

/-- **Boundary value of the cardinal-sine Fourier series.** At the endpoints `θ = ±1`, where
`exp (π i k θ) = (-1)^k`, the symmetric partial sums `∑_{k = -N}^N sinc (π (x - k)) (-1)^k`
converge to the jump midpoint `cos (π x)`. -/
theorem tendsto_sum_Icc_sinc_mul_neg_one_zpow (x : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        Real.sinc (π * (x - k)) * (-1 : ℝ) ^ k) atTop (𝓝 (Real.cos (π * x))) := by
  have hsum (N : ℕ) :
      ((∑ k ∈ Finset.Icc (-(N : ℤ)) N, Real.sinc (π * (x - k)) * (-1 : ℝ) ^ k : ℝ) : ℂ) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k *
            cexp (π * k * (1 : ℝ) * I) := by
    have h := sum_Icc_sinc_mul_exp_eq x N 1
    have hsin : ∑ k ∈ Finset.Icc 1 N, Real.sin (k * (π * (1 : ℝ) + π)) / k = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [show (k : ℝ) * (π * 1 + π) = ((2 * k : ℕ) : ℝ) * π by push_cast; ring,
        Real.sin_nat_mul_pi, zero_div]
    rw [hsin, mul_zero, ofReal_zero, mul_zero, add_zero] at h
    rw [← h, ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ofReal_mul, ofReal_zpow, ofReal_neg, ofReal_one,
      show (π : ℂ) * k * 1 * I = ↑k * (π * I) by ring,
      Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  have hlim : periodicPart x 1 = (Real.cos (π * x) : ℂ) := by
    have harg : (π : ℂ) * x * (1 : ℝ) * I = ((π * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [periodicPart, harg, Complex.exp_mul_I, ofReal_cos, ofReal_sin]
    push_cast; ring
  have hC := tendsto_sum_Icc_fourierCoeffOn_periodicPart x (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
  rw [hlim] at hC
  simp_rw [← hsum] at hC
  simpa only [Function.comp_def, ofReal_re] using (Complex.continuous_re.tendsto _).comp hC

/-- Sharpness of `θ ∈ (-1, 1)` in `tendsto_sum_Icc_sinc_mul_exp`: at `x = 1 / 2` and the boundary
point `θ = 1`, the partial sums converge to `cos (π / 2) = 0 ≠ i = exp (π i / 2)`. -/
example :
    ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (1 / 2 - k)) : ℂ) * cexp (π * k * 1 * I)) atTop
      (𝓝 (cexp (π * (1 / 2 : ℝ) * 1 * I))) := by
  have h0 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (Real.sinc (π * (1 / 2 - k)) : ℂ) * cexp (π * k * 1 * I)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_sum_Icc_sinc_mul_neg_one_zpow (1 / 2))
    rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.cos_pi_div_two, ofReal_zero] at h
    refine h.congr fun N ↦ ?_
    simp only [Function.comp_def, ofReal_sum, ofReal_mul, ofReal_zpow, ofReal_neg, ofReal_one]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (π : ℂ) * k * 1 * I = ↑k * (π * I) by ring, Complex.exp_intCast_mul,
      Complex.exp_pi_mul_I]
  intro h
  have hzero := tendsto_nhds_unique h0 h
  rw [show (π : ℂ) * ((1 / 2 : ℝ) : ℂ) * 1 * I = (π / 2 : ℂ) * I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I] at hzero
  exact I_ne_zero hzero.symm

end TauCeti
