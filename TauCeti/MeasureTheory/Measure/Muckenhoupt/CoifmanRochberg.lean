/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling.Basic
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
-- `TauCeti.Analysis.SpecialFunctions.Pow.Integral` is imported privately: it supplies Kolmogorov's
-- inequality `TauCeti.lintegral_rpow_le_mul_rpow_mul_measure_univ_rpow`, used only in proofs.
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# The Coifman–Rochberg theorem: powers of maximal functions are `A₁` weights

Let `μ` be a doubling measure with constant `D` on a pseudometric space with measurable open sets,
and let `M_u` be its uncentred maximal function (`TauCeti.uncenteredMaximalFunction`). For every
function `f` and `0 ≤ δ < 1`, the power `(M_u f)^δ` satisfies the `A₁` inequality

`M_u ((M_u f)^δ) ≤ (D^{3δ} + D^{4δ} / (1 - δ)) (M_u f)^δ`

at every point. So `[(M_u f)^δ]_{A₁} ≤ D^{3δ} + D^{4δ} / (1 - δ)`, and `(M_u f)^δ` is an `A₁`
weight when `μ` is locally finite, `f` is not null and `M_u f < ∞` almost everywhere. For `D ≥ 1`
the constant is at most `2 D⁴ / (1 - δ)`. Some growth as `δ → 1` is unavoidable: for
`f = 1_{[0, 1]}` on `ℝ`, the function `M_u f` itself is not an `A₁` weight.

This is the basic way of producing `A₁` weights out of arbitrary functions.

## Main results

* `TauCeti.IsDoubling.uncenteredMaximalFunction_rpow_uncenteredMaximalFunction_le`: the pointwise
  `A₁` inequality for `(M_u f)^δ`.
* `TauCeti.IsDoubling.muckenhouptA1Const_rpow_uncenteredMaximalFunction_le`: the bound for the `A₁`
  constant.
* `TauCeti.IsDoubling.isMuckenhouptA1_rpow_uncenteredMaximalFunction`: `(M_u f)^δ` is an `A₁`
  weight.

## Proof

Fix a ball `B = B(c, r)` and a point `x ∈ B`. Write `f₁ = 1_{3B} ‖f‖`. At every point `z ∈ B`,
`M_u f z ≤ M_u f₁ z + D³ M_u f x`
(`TauCeti.IsDoubling.uncenteredMaximalFunction_le_indicator_add_mul`), so
`(M_u f z)^δ ≤ (M_u f₁ z)^δ + D^{3δ} (M_u f x)^δ`, since `δ ≤ 1`. The weak type `(1, 1)` bound
`t μ({M_u f₁ > t}) ≤ D² ∫ f₁` and Kolmogorov's inequality
(`TauCeti.lintegral_rpow_le_mul_rpow_mul_measure_univ_rpow`) bound the average of `(M_u f₁)^δ` over
`B` by `(1 - δ)⁻¹ (D² ∫_{3B} ‖f‖ / μ(B))^δ`, and `∫_{3B} ‖f‖ ≤ μ(3B) M_u f x ≤ D² μ(B) M_u f x`.

## References

* R. R. Coifman and R. Rochberg, *Another characterization of BMO*, Proc. Amer. Math. Soc. **79**
  (1980), 249–254.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.2.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ENorm F] {μ : Measure X} {D : ℝ≥0} {δ : ℝ}

namespace IsDoubling

/-- Kolmogorov's inequality for the part of `f` near a ball: the integral over `B = B(c, r)` of
`(M_u (1_{3B} ‖f‖))^δ` is at most `(1 - δ)⁻¹ D^{4δ} (M_u f x)^δ μ(B)` for every `x ∈ B`. -/
private theorem setLIntegral_rpow_uncenteredMaximalFunction_indicator_le (hD : IsDoubling μ D)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (f : X → F) {c x : X} {r : ℝ} (hx : x ∈ ball c r)
    (hB : μ (ball c r) ≠ ∞) :
    ∫⁻ z in ball c r,
        uncenteredMaximalFunction μ ((ball c (3 * r)).indicator fun y ↦ ‖f y‖ₑ) z ^ δ ∂μ ≤
      ENNReal.ofReal (1 - δ)⁻¹ * (D : ℝ≥0∞) ^ (4 * δ) * uncenteredMaximalFunction μ f x ^ δ *
        μ (ball c r) := by
  set f₁ := (ball c (3 * r)).indicator fun y ↦ ‖f y‖ₑ
  have hr : 0 < r := pos_of_mem_ball hx
  have h3 : μ (ball c (3 * r)) ≤ D ^ 2 * μ (ball c r) :=
    (measure_mono (ball_subset_ball (by linarith))).trans (hD.measure_ball_two_pow_mul_le c r 2)
  have h3top : μ (ball c (3 * r)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hB) h3
  -- The integral of `f₁` is at most `D⁴ μ(B) M_u f x`.
  have hW : (D : ℝ≥0∞) ^ 2 * ∫⁻ y, ‖f₁ y‖ₑ ∂μ ≤
      (D : ℝ≥0∞) ^ 4 * (μ (ball c r) * uncenteredMaximalFunction μ f x) := by
    simp only [f₁, eNorm_eq_self, lintegral_indicator measurableSet_ball]
    calc (D : ℝ≥0∞) ^ 2 * ∫⁻ y in ball c (3 * r), ‖f y‖ₑ ∂μ
        ≤ D ^ 2 * (μ (ball c (3 * r)) * uncenteredMaximalFunction μ f x) := by
          gcongr
          exact setLIntegral_ball_le_measure_mul_uncenteredMaximalFunction h3top
            (ball_subset_ball (by linarith) hx)
      _ ≤ D ^ 2 * (D ^ 2 * μ (ball c r) * uncenteredMaximalFunction μ f x) := by gcongr
      _ = _ := by ring
  -- Kolmogorov's inequality on `B`, from the weak type `(1, 1)` bound for `f₁`.
  have hK := lintegral_rpow_le_mul_rpow_mul_measure_univ_rpow (μ.restrict (ball c r))
    (u := uncenteredMaximalFunction μ f₁) hδ0 hδ1 (W := D ^ 2 * ∫⁻ y, ‖f₁ y‖ₑ ∂μ)
    fun t ht ↦ by
      rw [Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos ht, ← ENNReal.div_eq_inv_mul,
        ENNReal.le_div_iff_mul_le (.inl (by simp [ht])) (.inl ENNReal.ofReal_ne_top)]
      calc _ ≤ μ {y | ENNReal.ofReal t < uncenteredMaximalFunction μ f₁ y} * ENNReal.ofReal t := by
            gcongr
            exact Measure.restrict_le_self
        _ ≤ _ := (mul_comm _ _).trans_le (mul_meas_lt_uncenteredMaximalFunction_le hD f₁ _)
  rw [Measure.restrict_apply_univ, div_one, one_div] at hK
  refine hK.trans ?_
  rcases eq_or_ne (μ (ball c r)) 0 with h0 | h0
  · simp [h0, ENNReal.zero_rpow_of_pos (sub_pos.2 hδ1)]
  calc ENNReal.ofReal (1 - δ)⁻¹ * (D ^ 2 * ∫⁻ y, ‖f₁ y‖ₑ ∂μ) ^ δ * μ (ball c r) ^ (1 - δ)
      ≤ ENNReal.ofReal (1 - δ)⁻¹ *
          ((D : ℝ≥0∞) ^ 4 * (μ (ball c r) * uncenteredMaximalFunction μ f x)) ^ δ *
          μ (ball c r) ^ (1 - δ) := by gcongr
    _ = ENNReal.ofReal (1 - δ)⁻¹ * (D : ℝ≥0∞) ^ (4 * δ) * uncenteredMaximalFunction μ f x ^ δ *
          (μ (ball c r) ^ δ * μ (ball c r) ^ (1 - δ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hδ0, ENNReal.mul_rpow_of_nonneg _ _ hδ0,
          ENNReal.rpow_mul, ENNReal.rpow_ofNat]
        ring
    _ = _ := by rw [← ENNReal.rpow_add _ _ h0 hB, add_sub_cancel, ENNReal.rpow_one]

/-- **The Coifman–Rochberg theorem, pointwise.** For a doubling measure `μ` with constant `D`, every
function `f` and `0 ≤ δ < 1`, the power `(M_u f)^δ` of the uncentred maximal function satisfies the
`A₁` inequality

`M_u ((M_u f)^δ) x ≤ (D^{3δ} + D^{4δ} / (1 - δ)) (M_u f x)^δ`

at every point `x`. No measurability or integrability of `f` is needed. -/
theorem uncenteredMaximalFunction_rpow_uncenteredMaximalFunction_le (hD : IsDoubling μ D)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (f : X → F) (x : X) :
    uncenteredMaximalFunction μ (fun y ↦ uncenteredMaximalFunction μ f y ^ δ) x ≤
      ((D : ℝ≥0∞) ^ (3 * δ) + (D : ℝ≥0∞) ^ (4 * δ) * ENNReal.ofReal (1 - δ)⁻¹) *
        uncenteredMaximalFunction μ f x ^ δ := by
  refine uncenteredMaximalFunction_le fun c r hx ↦ ?_
  simp only [eNorm_eq_self]
  rw [setLAverage_eq]
  rcases eq_or_ne (μ (ball c r)) ∞ with hB | hB
  · rw [hB, ENNReal.div_top]
    exact zero_le
  refine ENNReal.div_le_of_le_mul' ?_
  set f₁ := (ball c (3 * r)).indicator fun y ↦ ‖f y‖ₑ
  -- On `B`, `(M_u f)^δ ≤ (M_u f₁)^δ + D^{3δ} (M_u f x)^δ`.
  have hpt : ∀ z ∈ ball c r, uncenteredMaximalFunction μ f z ^ δ ≤
      uncenteredMaximalFunction μ f₁ z ^ δ +
        (D : ℝ≥0∞) ^ (3 * δ) * uncenteredMaximalFunction μ f x ^ δ := fun z hz ↦ by
    calc uncenteredMaximalFunction μ f z ^ δ
        ≤ (uncenteredMaximalFunction μ f₁ z + D ^ 3 * uncenteredMaximalFunction μ f x) ^ δ :=
          ENNReal.rpow_le_rpow (hD.uncenteredMaximalFunction_le_indicator_add_mul f hx hz) hδ0
      _ ≤ uncenteredMaximalFunction μ f₁ z ^ δ +
            ((D : ℝ≥0∞) ^ 3 * uncenteredMaximalFunction μ f x) ^ δ :=
          ENNReal.rpow_add_le_add_rpow _ _ hδ0 hδ1.le
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hδ0, ENNReal.rpow_mul, ENNReal.rpow_ofNat]
  calc ∫⁻ z in ball c r, uncenteredMaximalFunction μ f z ^ δ ∂μ
      ≤ ∫⁻ z in ball c r, (uncenteredMaximalFunction μ f₁ z ^ δ +
          (D : ℝ≥0∞) ^ (3 * δ) * uncenteredMaximalFunction μ f x ^ δ) ∂μ :=
        setLIntegral_mono
          (((measurable_uncenteredMaximalFunction μ f₁).pow_const δ).add measurable_const) hpt
    _ = ∫⁻ z in ball c r, uncenteredMaximalFunction μ f₁ z ^ δ ∂μ +
          (D : ℝ≥0∞) ^ (3 * δ) * uncenteredMaximalFunction μ f x ^ δ * μ (ball c r) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal (1 - δ)⁻¹ * (D : ℝ≥0∞) ^ (4 * δ) * uncenteredMaximalFunction μ f x ^ δ *
          μ (ball c r) +
          (D : ℝ≥0∞) ^ (3 * δ) * uncenteredMaximalFunction μ f x ^ δ * μ (ball c r) := by
        gcongr
        exact setLIntegral_rpow_uncenteredMaximalFunction_indicator_le hD hδ0 hδ1 f hx hB
    _ = _ := by ring

/-- **The Coifman–Rochberg theorem: the `A₁` constant.** For a doubling measure `μ` with constant
`D`, every function `f` and `0 ≤ δ < 1`,
`[(M_u f)^δ]_{A₁} ≤ D^{3δ} + D^{4δ} / (1 - δ)`. -/
theorem muckenhouptA1Const_rpow_uncenteredMaximalFunction_le (hD : IsDoubling μ D) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (f : X → F) :
    μ.muckenhouptA1Const (fun y ↦ uncenteredMaximalFunction μ f y ^ δ) ≤
      (D : ℝ≥0∞) ^ (3 * δ) + (D : ℝ≥0∞) ^ (4 * δ) * ENNReal.ofReal (1 - δ)⁻¹ :=
  Measure.muckenhouptA1Const_le_of_ae_le <| .of_forall
    (hD.uncenteredMaximalFunction_rpow_uncenteredMaximalFunction_le hδ0 hδ1 f)

/-- **The Coifman–Rochberg theorem** (Coifman–Rochberg (1980)). Let `μ` be a locally finite
doubling measure with constant `D`, and let `0 ≤ δ < 1`. If `f` is not null and its uncentred
maximal function is finite almost everywhere, then `(M_u f)^δ` is an `A₁` weight, with
`[(M_u f)^δ]_{A₁} ≤ D^{3δ} + D^{4δ} / (1 - δ)`
(`TauCeti.IsDoubling.muckenhouptA1Const_rpow_uncenteredMaximalFunction_le`). -/
theorem isMuckenhouptA1_rpow_uncenteredMaximalFunction [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {f : X → F}
    (hf0 : ∫⁻ x, ‖f x‖ₑ ∂μ ≠ 0) (hftop : ∀ᵐ x ∂μ, uncenteredMaximalFunction μ f x < ∞) :
    μ.IsMuckenhouptA1 (fun y ↦ uncenteredMaximalFunction μ f y ^ δ) := by
  have hpos (x : X) : uncenteredMaximalFunction μ f x ≠ 0 := fun hx ↦
    hf0 (lintegral_enorm_eq_zero_of_uncenteredMaximalFunction_eq_zero
      (fun r ↦ hD.measure_ball_ne_top x r) hx)
  refine ⟨((measurable_uncenteredMaximalFunction μ f).pow_const δ).aemeasurable,
    hftop.mono fun x hx ↦ ENNReal.rpow_pos (pos_iff_ne_zero.2 (hpos x)) hx.ne,
    hftop.mono fun x hx ↦ ENNReal.rpow_lt_top_of_nonneg hδ0 hx.ne,
    fun x r ↦ (hD.measure_ball_ne_top x r).lt_top,
    (hD.muckenhouptA1Const_rpow_uncenteredMaximalFunction_le hδ0 hδ1 f).trans_lt ?_⟩
  exact ENNReal.add_lt_top.2 ⟨ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp),
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp))
      ENNReal.ofReal_lt_top⟩

end IsDoubling

end TauCeti
