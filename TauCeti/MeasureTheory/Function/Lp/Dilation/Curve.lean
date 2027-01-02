/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Rescaled curves in `Lᵖ`

For a curve `u : ℝ → Lᵖ(E)` in time, `λ > 0` and a real amplitude `b`, the rescaled curve
`t ↦ λ ^ b u(λt, λ ·)` is, in terms of the normalized dilation `D_r` of `Lᵖ`
(`MeasureTheory.Measure.dilateLp`), the curve `t ↦ λ ^ (b - n / p) • D_{λ⁻¹} (u (λt))`, where `n`
is the dimension of `E` (`MeasureTheory.Measure.coeFn_rpow_smul_dilateLp_inv`). Such rescalings are
the scaling symmetries of evolution equations. This file records how they act on time derivatives
and on space-time integrals.

## Main results

* `MeasureTheory.Measure.hasDerivWithinAt_rpow_smul_dilateLp_inv_comp_mul`: the time derivative
  of `t ↦ λ ^ b u(λt, λ ·)` is `λ ^ (b + 1) (∂ₜu)(λt, λ ·)`.
* `MeasureTheory.Measure.setLIntegral_lintegral_rpow_smul_dilateLp_inv_comp_mul`: the space-time
  integral of `|λ ^ a u(λt, λx)| ^ q` over `(λ ·)⁻¹ S × E` is `λ ^ (a q - n - 1)` times that of
  `|u| ^ q` over `S × E`.

These results are kept apart from `TauCeti.MeasureTheory.Function.Lp.Dilation` because they need
the calculus of curves and the change of variables for lower Lebesgue integrals
(`MeasureTheory.Measure.lintegral_comp_smul`), which that file does not import.
-/

public section

namespace MeasureTheory.Measure

open Module Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {𝕜 F : Type*} [NormedField 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [SMulCommClass ℝ 𝕜 F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {l : ℝ}

/-- **The time derivative of a rescaled curve.** For `λ > 0` and every real amplitude `b`, if the
curve `u` in `Lᵖ` has derivative `u'` at `λt` within `s'`, and `t ↦ λt` maps `s` into `s'`, then
the rescaled curve `t ↦ λ ^ b u(λt, λ ·)`, written `λ ^ (b - n / p) • D_{λ⁻¹} (u (λt))`, has
derivative `λ ^ (b + 1) u'(λ ·)` at `t` within `s`. Here `D_r` is the normalized dilation and `n`
the dimension of `E`. -/
theorem hasDerivWithinAt_rpow_smul_dilateLp_inv_comp_mul (b : ℝ) (hl : 0 < l)
    {u : ℝ → Lp F p μ} {u' : Lp F p μ} {s s' : Set ℝ} {t : ℝ} (hmaps : MapsTo (l * ·) s s')
    (hu : HasDerivWithinAt u u' s' (l * t)) :
    HasDerivWithinAt (fun t ↦ l ^ (b - (finrank ℝ E : ℝ) / p.toReal) •
        dilateLp μ 𝕜 p l⁻¹ (inv_pos.2 hl) (u (l * t)))
      (l ^ (b + 1 - (finrank ℝ E : ℝ) / p.toReal) • dilateLp μ 𝕜 p l⁻¹ (inv_pos.2 hl) u') s t := by
  -- The dilation is the same map for every field of scalars; use its real-linear version.
  rw [coe_dilateLp_eq_coe_dilateLp 𝕜 ℝ]
  set D := dilateLp (F := F) μ ℝ p l⁻¹ (inv_pos.2 hl)
  have hlin : HasDerivAt (l * ·) l t := by
    simpa using (hasDerivAt_id t).const_mul l
  have h := (D.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivWithinAt t
    (hu.scomp t hlin.hasDerivWithinAt hmaps)).const_smul (l ^ (b - (finrank ℝ E : ℝ) / p.toReal))
  convert h using 1
  · funext r
    simp only [Pi.smul_apply, Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    map_smul, smul_smul]
  rw [← Real.rpow_add_one hl.ne', sub_add_eq_add_sub]

/-- **The space-time integral of a rescaled curve.** For `λ > 0`, a real amplitude `a` and a real
exponent `q`, the integral of `|λ ^ a u(λt, λx)| ^ q` over `t ∈ (λ ·)⁻¹ S` and `x ∈ E`, where the
rescaled curve is written `λ ^ (a - n / p) • D_{λ⁻¹} (u (λt))`, is `λ ^ (a q - n - 1)` times the
integral of `|u(s, y)| ^ q` over `s ∈ S` and `y ∈ E`. Here `D_r` is the normalized dilation and
`n` the dimension of `E`. Neither `u` nor `S` need be measurable. -/
theorem setLIntegral_lintegral_rpow_smul_dilateLp_inv_comp_mul (a q : ℝ) (hl : 0 < l)
    (u : ℝ → Lp F p μ) (S : Set ℝ) :
    ∫⁻ t in (l * ·) ⁻¹' S, ∫⁻ x, ‖⇑(l ^ (a - (finrank ℝ E : ℝ) / p.toReal) •
        dilateLp μ 𝕜 p l⁻¹ (inv_pos.2 hl) (u (l * t))) x‖ₑ ^ q ∂μ =
      ENNReal.ofReal (l ^ (a * q - finrank ℝ E - 1)) *
        ∫⁻ s in S, ∫⁻ x, ‖(u s : E → F) x‖ₑ ^ q ∂μ := by
  set G : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ x, ‖(u s : E → F) x‖ₑ ^ q ∂μ
  -- At each time, the change of variables `y = λx` in space.
  have hx (t : ℝ) : ∫⁻ x, ‖⇑(l ^ (a - (finrank ℝ E : ℝ) / p.toReal) •
      dilateLp μ 𝕜 p l⁻¹ (inv_pos.2 hl) (u (l * t))) x‖ₑ ^ q ∂μ =
      ENNReal.ofReal (l ^ (a * q - finrank ℝ E)) * G (l * t) := by
    rw [lintegral_congr_ae (by
        filter_upwards [coeFn_rpow_smul_dilateLp_inv (𝕜 := 𝕜) a hl (u (l * t))] with x hx
        rw [hx, eNorm_smul, ENNReal.mul_rpow_of_ne_top eNorm_ne_top eNorm_ne_top]),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero
        (eNorm_ne_zero.2 (Real.rpow_pos_of_pos hl a).ne') eNorm_ne_top),
      lintegral_comp_smul μ (fun y ↦ ‖(u (l * t) : E → F) y‖ₑ ^ q) hl.ne', ← mul_assoc,
      Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity), ← Real.rpow_mul hl.le,
      ← Real.rpow_natCast, ← Real.rpow_neg hl.le, ← Real.rpow_add hl, ← sub_eq_add_neg]
  -- The change of variables `s = λt` in time.
  have ht : ∫⁻ t in (l * ·) ⁻¹' S, G (l * t) = ENNReal.ofReal l⁻¹ * ∫⁻ s in S, G s := by
    simpa only [zero_add, smul_eq_mul, finrank_self, pow_one, abs_of_pos (inv_pos.2 hl)] using
      setLIntegral_comp_add_smul volume G 0 hl.ne' S
  simp_rw [hx]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ht, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_neg_one, ← Real.rpow_add hl, ← sub_eq_add_neg]

end MeasureTheory.Measure
