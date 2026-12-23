/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.LogarithmicNorm.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Ring.Units

/-!
# Exponential and resolvent bounds by the logarithmic norm

Let `a` be an element of a complete normed algebra `A` over `𝕜 = ℝ` or `ℂ` with `‖1‖ = 1`, and
`μ(a) = logNorm 𝕜 a` its logarithmic norm. For a bounded operator `T` on a nonzero Banach space,
`A = E →L[𝕜] E`, this file proves the two classical characterizations of the bound `μ(T) ≤ w`
used in the stability theory of the method of lines:

* `TauCeti.logNorm_le_iff_norm_exp_le`: `μ(a) ≤ w` exactly when `‖exp (t a)‖ ≤ exp (t w)` for
  every `t ≥ 0`;
* `TauCeti.logNorm_le_iff_norm_resolvent_le`: `μ(a) ≤ w` exactly when for every `τ > 0` with
  `τ w < 1` the element `1 - τ a` is a unit with `‖(1 - τ a)⁻¹‖ ≤ 1 / (1 - τ w)`.

The resolvent results only require `[HasSummableGeomSeries A]` in place of completeness.

The exponential bound follows from `exp (t a) = exp ((t / n) a) ^ n` and the fact that the
difference quotients `(‖exp (τ a)‖ - 1) / τ` have the same limit `μ(a)` as `τ ↓ 0` as those of
`‖1 + τ a‖` (`TauCeti.tendsto_norm_exp_smul_sub_one_div_logNorm`), since
`exp (τ a) = 1 + τ a + O(τ ^ 2)`. For the resolvent bound, `1 - τ a` is a positive multiple of
`1 - x` with `x` a multiple of `1 + σ a` of norm less than one, whose Neumann series gives the
inverse (`TauCeti.isUnit_one_sub_smul_and_norm_inverse_le`); letting `σ ↓ 0` gives the bound in
terms of `μ(a)` (`TauCeti.isUnit_one_sub_smul_and_norm_inverse_le_of_logNorm_le`). Conversely
`1 + τ a = (1 - τ ^ 2 a ^ 2) (1 - τ a)⁻¹` bounds the quotients defining `μ(a)`.

## References

* W. Hundsdorfer and J. G. Verwer, *Numerical Solution of Time-Dependent
  Advection-Diffusion-Reaction Equations*, Springer, 2003, Theorem I.2.4, p. 32, and
  Theorem I.2.13, p. 41, proof p. 42.
-/

public section

open Filter Set Topology NormedSpace

namespace TauCeti

/-- Scaling by a scalar scales the ring inverse by the inverse scalar. Both sides are `0` when the
scalar is `0` or the element is not a unit. -/
private theorem ring_inverse_smul {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] (c : 𝕜) (y : A) :
    Ring.inverse (c • y) = c⁻¹ • Ring.inverse y := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  -- `c • y` is `Units.mk0 c hc • y`, a unit exactly when `y` is.
  have h : c • y = Units.mk0 c hc • y := by rw [Units.smul_def, Units.val_mk0]
  by_cases hy : IsUnit y
  · obtain ⟨u, rfl⟩ := hy
    rw [h, ← Units.val_smul, Ring.inverse_unit, Ring.inverse_unit]
    simp [Units.smul_def]
  · rw [Ring.inverse_non_unit _ hy, Ring.inverse_non_unit _ (by rwa [h, isUnit_smul_iff]),
      smul_zero]

variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [NormOneClass A]

section Exponential

variable [CompleteSpace A]

/-- The difference quotient `(‖exp (τ a)‖ - 1) / τ` tends to the logarithmic norm as `τ ↓ 0`, as
does the quotient `(‖1 + τ a‖ - 1) / τ` defining it. -/
theorem tendsto_norm_exp_smul_sub_one_div_logNorm (a : A) :
    Tendsto (fun τ : ℝ => (‖exp ((τ : 𝕜) • a)‖ - 1) / τ) (𝓝[>] 0) (𝓝 (logNorm 𝕜 a)) := by
  have hf : Tendsto (fun τ : ℝ => (τ : 𝕜) • a) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  -- `exp (τ a) = 1 + τ a + O(τ ^ 2)`
  obtain ⟨C, hC⟩ := (isBigO_exp_comp_sub_sum_range 𝕜 hf 2).bound
  have h0 : Tendsto (fun τ : ℝ => C * ‖a‖ ^ 2 * τ) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun τ : ℝ => (‖exp ((τ : 𝕜) • a)‖ - 1) / τ - (‖1 + (τ : 𝕜) • a‖ - 1) / τ)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hC, self_mem_nhdsWithin] with τ hτ (hτ0 : 0 < τ)
    have hsum :
        ∑ j ∈ Finset.range 2, (j.factorial : 𝕜)⁻¹ • ((τ : 𝕜) • a) ^ j = 1 + (τ : 𝕜) • a := by
      simp [Finset.sum_range_succ]
    rw [hsum, norm_pow, norm_norm, norm_smul, RCLike.norm_ofReal, abs_of_pos hτ0] at hτ
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div, Real.norm_of_nonneg hτ0.le,
      div_le_iff₀ hτ0]
    calc ‖‖exp ((τ : 𝕜) • a)‖ - ‖1 + (τ : 𝕜) • a‖‖
        ≤ ‖exp ((τ : 𝕜) • a) - (1 + (τ : 𝕜) • a)‖ := abs_norm_sub_norm_le _ _
      _ ≤ C * (τ * ‖a‖) ^ 2 := hτ
      _ = C * ‖a‖ ^ 2 * τ * τ := by ring
  simpa using hd.add (tendsto_logNorm (𝕜 := 𝕜) a)

/-- **Exponential bound.** In a complete normed algebra with `‖1‖ = 1`, `μ(a) ≤ w` exactly when
`‖exp (t a)‖ ≤ exp (t w)` for every `t ≥ 0`. -/
theorem logNorm_le_iff_norm_exp_le (a : A) (w : ℝ) :
    logNorm 𝕜 a ≤ w ↔ ∀ t : ℝ, 0 ≤ t → ‖exp ((t : 𝕜) • a)‖ ≤ Real.exp (t * w) := by
  refine ⟨fun h t ht => ?_, fun h => ?_⟩
  · -- the growth bound `‖exp (t a)‖ ≤ exp (t μ(a))`
    refine le_trans ?_ (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h ht))
    rcases ht.eq_or_lt with rfl | ht
    · simp
    -- `exp (t a) = exp ((t / n) a) ^ n` and `‖exp ((t / n) a)‖ ^ n ≤ exp (n (b - 1))` for
    -- `b = ‖exp ((t / n) a)‖`, whose exponent `t (b - 1) / (t / n)` tends to `t μ(a)`
    have hn : Tendsto (fun n : ℕ => t / n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat t,
        eventually_atTop.2 ⟨1, fun n hn => div_pos ht (by exact_mod_cast hn)⟩⟩
    have hlim : Tendsto
        (fun n : ℕ => Real.exp (t * ((‖exp (((t / n : ℝ) : 𝕜) • a)‖ - 1) / (t / n)))) atTop
        (𝓝 (Real.exp (t * logNorm 𝕜 a))) :=
      (Real.continuous_exp.tendsto _).comp
        (((tendsto_norm_exp_smul_sub_one_div_logNorm a).comp hn).const_mul t)
    refine ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hsplit : exp ((t : 𝕜) • a) = exp (((t / n : ℝ) : 𝕜) • a) ^ n := by
      -- Restrict scalars from `𝕜` to supply the rational algebra required by `exp_nsmul`.
      let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕜 A
      rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]
      congr 2
      push_cast
      field_simp
    set b := ‖exp (((t / n : ℝ) : 𝕜) • a)‖
    have hexp : t * ((b - 1) / (t / n)) = n * (b - 1) := by
      field_simp
    rw [hexp, hsplit, Real.exp_natCast_mul]
    calc ‖exp (((t / n : ℝ) : 𝕜) • a) ^ n‖ ≤ b ^ n := norm_pow_le _ n
      _ ≤ Real.exp (b - 1) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith [Real.add_one_le_exp (b - 1)]) n
  -- the difference quotients of `τ ↦ exp (τ w)` at `0` tend to `w`
  have hw : Tendsto (fun τ : ℝ => (Real.exp (τ * w) - 1) / τ) (𝓝[>] 0) (𝓝 w) := by
    have := ((hasDerivAt_mul_const (x := (0 : ℝ)) w).exp).tendsto_slope_zero_right
    simpa [div_eq_inv_mul] using this
  refine le_of_tendsto_of_tendsto (tendsto_norm_exp_smul_sub_one_div_logNorm a) hw ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  exact div_le_div_of_nonneg_right (by linarith [h τ hτ.le]) hτ.le

end Exponential

variable [HasSummableGeomSeries A]

/-- **Resolvent bound from one difference quotient.** If `τ > 0`, `σ > 0` and
`τ q < 1` for the difference quotient `q = (‖1 + σ a‖ - 1) / σ`, then `1 - τ a` is a unit and
`‖(1 - τ a)⁻¹‖ ≤ 1 / (1 - τ q)`. -/
theorem isUnit_one_sub_smul_and_norm_inverse_le (a : A) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (h : τ * ((‖1 + (σ : 𝕜) • a‖ - 1) / σ) < 1) :
    IsUnit (1 - (τ : 𝕜) • a) ∧
      ‖Ring.inverse (1 - (τ : 𝕜) • a)‖ ≤ 1 / (1 - τ * ((‖1 + (σ : 𝕜) • a‖ - 1) / σ)) := by
  set n := ‖1 + (σ : 𝕜) • a‖
  set x : A := ((τ / (σ + τ) : ℝ) : 𝕜) • (1 + (σ : 𝕜) • a)
  have hst : 0 < σ + τ := by linarith
  have hlt : τ * n < σ + τ := by
    rw [mul_div_assoc', div_lt_one hσ] at h
    linarith
  have hx : ‖x‖ = τ / (σ + τ) * n := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (div_pos hτ hst)]
  have hx1 : ‖x‖ < 1 := by
    rw [hx, div_mul_eq_mul_div, div_lt_one hst]
    exact hlt
  -- `1 - τ a = λ (1 - x)` with `λ = (σ + τ) / σ`
  have hid : 1 - (τ : 𝕜) • a = (((σ + τ) / σ : ℝ) : 𝕜) • (1 - x) := by
    unfold x
    match_scalars <;> norm_cast <;> field_simp
    ring
  -- `1 - x` is a unit by the Neumann series; scaling it by `λ` scales its inverse by `λ⁻¹`.
  have hu : IsUnit (1 - x) := (Units.oneSub x hx1).isUnit
  have hc : (((σ + τ) / σ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (div_pos hst hσ).ne'
  rw [hid]
  -- the action of the unit `Units.mk0 λ hc` is that of `λ` (`Units.smul_def`)
  refine ⟨hu.smul (Units.mk0 _ hc), ?_⟩
  have hinv : ‖Ring.inverse (1 - x)‖ ≤ (1 - ‖x‖)⁻¹ := by
    have := NormedRing.norm_inverse_one_sub_le hx1
    rwa [norm_one, sub_self, zero_add] at this
  calc ‖Ring.inverse ((((σ + τ) / σ : ℝ) : 𝕜) • (1 - x))‖
        = σ / (σ + τ) * ‖Ring.inverse (1 - x)‖ := by
        rw [ring_inverse_smul, norm_smul, norm_inv, RCLike.norm_ofReal,
          abs_of_pos (div_pos hst hσ), inv_div]
    _ ≤ σ / (σ + τ) * (1 - ‖x‖)⁻¹ := by gcongr
    _ = 1 / (1 - τ * ((n - 1) / σ)) := by
      have h1 : 1 - τ / (σ + τ) * n = (σ + τ - τ * n) / (σ + τ) := by field_simp
      have h2 : 1 - τ * ((n - 1) / σ) = (σ + τ - τ * n) / σ := by
        field_simp
        ring
      rw [hx, h1, h2]
      field_simp

/-- **Resolvent bound from the logarithmic norm.** If `μ(a) ≤ w`, `τ > 0` and `τ w < 1`, then
`1 - τ a` is a unit and `‖(1 - τ a)⁻¹‖ ≤ 1 / (1 - τ w)`. -/
theorem isUnit_one_sub_smul_and_norm_inverse_le_of_logNorm_le (a : A) {w τ : ℝ}
    (h : logNorm 𝕜 a ≤ w) (hτ : 0 < τ) (hτw : τ * w < 1) :
    IsUnit (1 - (τ : 𝕜) • a) ∧ ‖Ring.inverse (1 - (τ : 𝕜) • a)‖ ≤ 1 / (1 - τ * w) := by
  have hμ : τ * logNorm 𝕜 a < 1 := (mul_le_mul_of_nonneg_left h hτ.le).trans_lt hτw
  -- for small `σ > 0`, the quotient `q(σ) = (‖1 + σ a‖ - 1) / σ` has `τ q(σ) < 1`
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] 0, τ * ((‖1 + (σ : 𝕜) • a‖ - 1) / σ) < 1 :=
    ((tendsto_logNorm a).const_mul τ).eventually (gt_mem_nhds hμ)
  obtain ⟨σ, hσ, hσ0 : 0 < σ⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨(isUnit_one_sub_smul_and_norm_inverse_le a hτ hσ0 hσ).1, ?_⟩
  -- the bounds `1 / (1 - τ q(σ))` tend to `1 / (1 - τ μ(a))` as `σ ↓ 0`
  have hlim : Tendsto (fun σ : ℝ => 1 / (1 - τ * ((‖1 + (σ : 𝕜) • a‖ - 1) / σ))) (𝓝[>] 0)
      (𝓝 (1 / (1 - τ * logNorm 𝕜 a))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub ((tendsto_logNorm a).const_mul τ))
      (by linarith)
  refine (ge_of_tendsto hlim ?_).trans ?_
  · filter_upwards [hev, self_mem_nhdsWithin] with σ h1 (h2 : 0 < σ)
    exact (isUnit_one_sub_smul_and_norm_inverse_le a hτ h2 h1).2
  · exact one_div_le_one_div_of_le (by linarith) (by nlinarith)

/-- **Resolvent bound.** In a normed algebra with `‖1‖ = 1` where geometric series converge
for elements of norm less than one, `μ(a) ≤ w` exactly when for every `τ > 0` with `τ w < 1`
the element `1 - τ a` is a unit with
`‖(1 - τ a)⁻¹‖ ≤ 1 / (1 - τ w)`. -/
theorem logNorm_le_iff_norm_resolvent_le (a : A) (w : ℝ) :
    logNorm 𝕜 a ≤ w ↔ ∀ τ : ℝ, 0 < τ → τ * w < 1 →
      IsUnit (1 - (τ : 𝕜) • a) ∧ ‖Ring.inverse (1 - (τ : 𝕜) • a)‖ ≤ 1 / (1 - τ * w) := by
  refine ⟨fun h τ hτ hτw => isUnit_one_sub_smul_and_norm_inverse_le_of_logNorm_le a h hτ hτw,
    fun h => ?_⟩
  -- the bound `(w + τ ‖a‖ ^ 2) / (1 - τ w)` on the quotient at `τ` tends to `w` as `τ ↓ 0`
  have hg : Tendsto (fun τ : ℝ => (w + τ * ‖a‖ ^ 2) / (1 - τ * w)) (𝓝[>] 0) (𝓝 w) := by
    have hc : ContinuousAt (fun τ : ℝ => (w + τ * ‖a‖ ^ 2) / (1 - τ * w)) 0 :=
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).div
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (by simp)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ * w < 1 :=
    ((Continuous.tendsto' (by fun_prop) 0 0 (by simp) :
      Tendsto (fun τ : ℝ => τ * w) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds one_pos)
  refine ge_of_tendsto hg ?_
  filter_upwards [hev, self_mem_nhdsWithin] with τ hτw (hτ : 0 < τ)
  obtain ⟨hu, hR⟩ := h τ hτ hτw
  have hτw' : 0 < 1 - τ * w := by linarith
  refine (logNorm_le_div a hτ).trans ?_
  set R := Ring.inverse (1 - (τ : 𝕜) • a)
  -- `1 + τ a = (1 - (τ a) ^ 2) (1 - τ a)⁻¹`
  have hid : 1 + (τ : 𝕜) • a = (1 - (τ : 𝕜) • a * (τ : 𝕜) • a) * R := by
    have key : ∀ b : A, (1 + b) * (1 - b) = 1 - b * b := fun b => by noncomm_ring
    rw [← key, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  have hnorm : ‖1 + (τ : 𝕜) • a‖ ≤ (1 + τ ^ 2 * ‖a‖ ^ 2) * ‖R‖ := by
    rw [hid]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    gcongr
    refine (norm_mul_le _ _).trans_eq ?_
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hτ]
    ring
  have hR' : ‖R‖ * (1 - τ * w) ≤ 1 := by
    rwa [le_div_iff₀ hτw'] at hR
  have h3 : ‖1 + (τ : 𝕜) • a‖ * (1 - τ * w) ≤ 1 + τ ^ 2 * ‖a‖ ^ 2 :=
    calc ‖1 + (τ : 𝕜) • a‖ * (1 - τ * w) ≤ (1 + τ ^ 2 * ‖a‖ ^ 2) * ‖R‖ * (1 - τ * w) :=
          mul_le_mul_of_nonneg_right hnorm hτw'.le
      _ = (1 + τ ^ 2 * ‖a‖ ^ 2) * (‖R‖ * (1 - τ * w)) := by ring
      _ ≤ (1 + τ ^ 2 * ‖a‖ ^ 2) * 1 := by gcongr
      _ = 1 + τ ^ 2 * ‖a‖ ^ 2 := mul_one _
  rw [div_le_div_iff₀ hτ hτw']
  nlinarith [h3]

end TauCeti
