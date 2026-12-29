/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.SpecialFunctions.Airy.Envelope
public import TauCeti.Analysis.SpecialFunctions.Airy.Zeta
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.SpecialFunctions.Airy.LargeArgument.Real
import TauCeti.Analysis.SpecialFunctions.Airy.ModulusPhase.Monotone

/-!
# Asymptotics and monotonicity of Olver's weight and modulus functions

This file proves the asymptotic forms at `±∞` of Olver's weight function `E` and modulus functions
`M`, `N` of the Airy functions, defined in `TauCeti.Analysis.SpecialFunctions.Airy.Envelope`, and
their monotonicity on the interval `(−∞, c]` left of the crossing point `c`. The weight makes `M`
and `N` behave in the same way at both ends: `M ∼ π^{−1/2} |x|^{−1/4}` and `N ∼ π^{−1/2} |x|^{1/4}`
as `x → ±∞`.

## Main results

* `TauCeti.isEquivalent_airyWeight_atTop`, `TauCeti.isEquivalent_airyEnvModulus_atTop`,
  `TauCeti.isEquivalent_airyEnvModulus_atBot`, `TauCeti.isEquivalent_airyEnvDerivModulus_atTop`,
  `TauCeti.isEquivalent_airyEnvDerivModulus_atBot`: the asymptotic forms of `E`, `M` and `N`,
  collected in `TauCeti.airyEnv_isEquivalent`.
* `TauCeti.airyEnv_strictMonoOn`: Olver's Lemma 5.1, the monotonicity of `(|x|^{1/4} M)⁻¹`,
  `N/|x|^{1/4}`, `M`, `M′` and `M N` on `(−∞, c]`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 11, §2.2 and
  Lemma 5.1.
-/

public section

open Asymptotics Filter Set
open Real

namespace TauCeti

/-! ### Asymptotic forms -/

/-- `(x^{1/4})² = √x` for `x ≥ 0`. -/
private theorem rpow_one_div_four_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 2 = √x := by
  rw [← Real.rpow_mul_natCast hx, Real.sqrt_eq_rpow]
  norm_num

/-- `E² ∼ 2 e^{2ζ}` as `x → ∞`. -/
private theorem isEquivalent_airyWeight_sq :
    (fun x ↦ airyWeight x ^ 2) ~[atTop] fun x ↦ 2 * Real.exp (2 * Real.airyZeta x) := by
  refine ((Real.isEquivalent_airyBi.div Real.isEquivalent_airyAi).congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop airyCrossing] with x hx
    exact (airyWeight_sq hx).symm
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have : 0 < x ^ (1 / 4 : ℝ) := by positivity
    simp only [Pi.div_apply, Real.exp_neg, two_mul, Real.exp_add]
    field_simp

/-- As `x → ∞`, `E(x) ∼ √2 e^{ζ}` with `ζ = (2/3) x^{3/2}` (Olver, Chapter 11, (2.06)). -/
theorem isEquivalent_airyWeight_atTop :
    airyWeight ~[atTop] fun x ↦ √2 * Real.exp (Real.airyZeta x) := by
  refine ((isEquivalent_airyWeight_sq.rpow (r := 1 / 2) fun x ↦ by positivity).congr_left
    (.of_forall fun x ↦ ?_)).congr_right (.of_forall fun x ↦ ?_)
  · rw [Pi.pow_apply, ← Real.sqrt_eq_rpow, Real.sqrt_sq (airyWeight_pos x).le]
  · rw [Pi.pow_apply, ← Real.sqrt_eq_rpow, Real.sqrt_mul zero_le_two, two_mul, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]

/-- As `x → ∞`, `M(x) ∼ π^{−1/2} x^{−1/4}` (Olver, Chapter 11, (2.07)). -/
theorem isEquivalent_airyEnvModulus_atTop :
    airyEnvModulus ~[atTop] fun x ↦ (√π)⁻¹ * x ^ (-(1 / 4 : ℝ)) := by
  have h : (fun x ↦ 2 * Real.airyAi x * Real.airyBi x) ~[atTop] fun x ↦ (π * √x)⁻¹ := by
    refine (((IsEquivalent.refl (u := fun _ ↦ (2 : ℝ))).mul Real.isEquivalent_airyAi).mul
      Real.isEquivalent_airyBi).congr_right ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have : 0 < x ^ (1 / 4 : ℝ) := by positivity
    simp only [Pi.mul_apply, Real.exp_neg, ← rpow_one_div_four_sq hx.le]
    field_simp
    rw [Real.sq_sqrt Real.pi_pos.le]
  refine ((h.rpow (r := 1 / 2) fun x ↦ by positivity).congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop airyCrossing] with x hx
    rw [Pi.pow_apply, ← Real.sqrt_eq_rpow, airyEnvModulus_of_ge hx]
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Pi.pow_apply, ← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_mul Real.pi_pos.le, mul_inv,
      Real.sqrt_eq_rpow √x, Real.sqrt_eq_rpow x, ← Real.rpow_mul hx.le, Real.rpow_neg hx.le]
    norm_num

/-- As `x → −∞`, `M(x) ∼ π^{−1/2} |x|^{−1/4}` (Olver, Chapter 11, (2.07)). -/
theorem isEquivalent_airyEnvModulus_atBot :
    airyEnvModulus ~[atBot] fun x ↦ (√π)⁻¹ * (-x) ^ (-(1 / 4 : ℝ)) :=
  Real.isEquivalent_airyModulus_atBot.congr_left <|
    (eventually_le_atBot airyCrossing).mono fun _ hx ↦ (airyEnvModulus_of_le hx).symm

/-- As `x → ∞`, `N(x) ∼ π^{−1/2} x^{1/4}` (Olver, Chapter 11, (2.12)). -/
theorem isEquivalent_airyEnvDerivModulus_atTop :
    airyEnvDerivModulus ~[atTop] fun x ↦ (√π)⁻¹ * x ^ (1 / 4 : ℝ) := by
  -- Each of the two terms of `N²` is equivalent to `√x/(2π)`.
  have h1 : (fun x ↦ airyWeight x ^ 2 * deriv Real.airyAi x ^ 2) ~[atTop]
      fun x ↦ √x / (2 * π) := by
    refine (isEquivalent_airyWeight_sq.mul (Real.isEquivalent_deriv_airyAi.pow 2)).congr_right ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Pi.mul_apply, Pi.pow_apply, neg_sq, div_pow, mul_pow, rpow_one_div_four_sq hx.le,
      Real.sq_sqrt Real.pi_pos.le, Real.exp_neg, two_mul (airyZeta x), Real.exp_add]
    field_simp
  have h2 : (fun x ↦ deriv Real.airyBi x ^ 2 / airyWeight x ^ 2) ~[atTop]
      fun x ↦ √x / (2 * π) := by
    refine ((Real.isEquivalent_deriv_airyBi.pow 2).div isEquivalent_airyWeight_sq).congr_right ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Pi.div_apply, Pi.pow_apply, div_pow, mul_pow, rpow_one_div_four_sq hx.le,
      Real.sq_sqrt Real.pi_pos.le, two_mul (airyZeta x), Real.exp_add]
    field_simp
  have h := (h1.add_add_of_nonneg (fun x ↦ by positivity) (fun x ↦ by positivity) h2).rpow
    (r := 1 / 2) fun x ↦ by simp only [Pi.add_apply]; positivity
  refine (h.congr_left (.of_forall fun x ↦ ?_)).congr_right ?_
  · rw [Pi.pow_apply, ← Real.sqrt_eq_rpow, airyEnvDerivModulus_def, Pi.add_apply]
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Pi.pow_apply, ← Real.sqrt_eq_rpow, Pi.add_apply,
      show √x / (2 * π) + √x / (2 * π) = π⁻¹ * (x ^ (1 / 4 : ℝ)) ^ 2 by
        rw [rpow_one_div_four_sq hx.le]; field_simp; norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq (by positivity)]

/-- As `x → −∞`, `N(x) ∼ π^{−1/2} |x|^{1/4}` (Olver, Chapter 11, (2.12)). -/
theorem isEquivalent_airyEnvDerivModulus_atBot :
    airyEnvDerivModulus ~[atBot] fun x ↦ (√π)⁻¹ * (-x) ^ (1 / 4 : ℝ) :=
  Real.isEquivalent_airyDerivModulus_atBot.congr_left <|
    (eventually_le_atBot airyCrossing).mono fun _ hx ↦ (airyEnvDerivModulus_of_le hx).symm

/-- **Asymptotic forms of Olver's auxiliary functions** `E`, `M` and `N` (Olver, Chapter 11,
(2.06), (2.07) and (2.12)), with `ζ = (2/3) x^{3/2}`. -/
theorem airyEnv_isEquivalent :
    airyWeight ~[atTop] (fun x ↦ √2 * Real.exp (Real.airyZeta x)) ∧
      airyEnvModulus ~[atTop] (fun x ↦ (√π)⁻¹ * x ^ (-(1 / 4 : ℝ))) ∧
      airyEnvModulus ~[atBot] (fun x ↦ (√π)⁻¹ * (-x) ^ (-(1 / 4 : ℝ))) ∧
      airyEnvDerivModulus ~[atTop] (fun x ↦ (√π)⁻¹ * x ^ (1 / 4 : ℝ)) ∧
      airyEnvDerivModulus ~[atBot] (fun x ↦ (√π)⁻¹ * (-x) ^ (1 / 4 : ℝ)) :=
  ⟨isEquivalent_airyWeight_atTop, isEquivalent_airyEnvModulus_atTop,
    isEquivalent_airyEnvModulus_atBot, isEquivalent_airyEnvDerivModulus_atTop,
    isEquivalent_airyEnvDerivModulus_atBot⟩

/-! ### Monotonicity left of the crossing point -/

/-- **Olver's Lemma 5.1** (Chapter 11): on `(−∞, c]` the functions `(|x|^{1/4} M)⁻¹`,
`N/|x|^{1/4}`, `M`, `M′` and `M N` are strictly increasing. -/
theorem airyEnv_strictMonoOn :
    StrictMonoOn (fun x ↦ (|x| ^ (1 / 4 : ℝ) * airyEnvModulus x)⁻¹) (Iic airyCrossing) ∧
      StrictMonoOn (fun x ↦ airyEnvDerivModulus x / |x| ^ (1 / 4 : ℝ)) (Iic airyCrossing) ∧
      StrictMonoOn airyEnvModulus (Iic airyCrossing) ∧
      StrictMonoOn (deriv airyEnvModulus) (Iic airyCrossing) ∧
      StrictMonoOn (fun x ↦ airyEnvModulus x * airyEnvDerivModulus x) (Iic airyCrossing) := by
  have hneg {x : ℝ} (hx : x ∈ Iic airyCrossing) : x < 0 := (mem_Iic.1 hx).trans_lt airyCrossing_neg
  refine ⟨fun x hx y hy hxy ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simp only [airyEnvModulus_of_le hx, airyEnvModulus_of_le hy]
    exact inv_strictAnti₀
      (mul_pos (Real.rpow_pos_of_pos (abs_pos.2 (hneg hy).ne) _) (Real.airyModulus_pos y))
      (strictAntiOn_abs_rpow_mul_airyModulus (hneg hx).le (hneg hy).le hxy)
  · exact (strictMonoOn_airyDerivModulus_div_abs_rpow.mono fun _ ↦ hneg).congr fun x hx ↦ by
      simp only [airyEnvDerivModulus_of_le hx]
  · exact (strictMono_airyModulus.strictMonoOn _).congr fun x hx ↦ (airyEnvModulus_of_le hx).symm
  · exact (strictMono_deriv_airyModulus.strictMonoOn _).congr fun x hx ↦
      (deriv_airyEnvModulus_of_le hx).symm
  · exact (strictMono_airyModulus_mul_airyDerivModulus.strictMonoOn _).congr fun x hx ↦ by
      simp only [airyEnvModulus_of_le hx, airyEnvDerivModulus_of_le hx]

end TauCeti
