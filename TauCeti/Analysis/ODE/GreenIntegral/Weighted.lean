/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.GreenIntegral
-- Private: the measurability of derivatives, the exponential-kernel Schur test and the absorption
-- step for extended reals are used only inside the proofs below.
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Weighted bounds for the Green integral of an exponential dichotomy

Let `A` be a bounded operator on a real Banach space `X` whose flow `exp (t A)` has an exponential
dichotomy with projection `P`, constant `K` and rate `α > 0`. The Green integral
`ContinuousLinearMap.greenIntegral A P` is bounded on `Lᵖ` with norm at most `2 K / α`, since its
kernel is bounded by `K exp (-α |t - s|)` (`ContinuousLinearMap.eLpNorm_greenIntegral_le`).

This file proves the same bound in weighted `Lᵖ` norms `‖ρ g‖_{Lᵖ}`, for weights `ρ ≥ 0` that grow
more slowly than the kernel decays: if

`ρ t ≤ C exp (β |t - s|) ρ s` for all `t`, `s`, with `β < α`,

then `‖ρ G g‖_{Lᵖ} ≤ 2 K C / (α - β) ‖ρ g‖_{Lᵖ}`
(`ContinuousLinearMap.eLpNorm_smul_greenIntegral_le`). Indeed the weighted kernel
`ρ t K exp (-α |t - s|) / ρ s` is at most `K C exp (-(α - β) |t - s|)`, and Schur's test applies to
it. Polynomial weights satisfy this hypothesis for every `β > 0`, with a constant `C` depending on
`β` (`TauCeti.exists_forall_le_mul_exp_mul_abs_sub_mul`).

Since the Green integral inverts `d/ds - A` on compactly supported paths
(`ContinuousLinearMap.greenIntegral_deriv_sub_eq`), this gives the weighted a priori estimate
`‖ρ u‖_{Lᵖ} ≤ 2 K C / (α - β) ‖ρ (u' - A u)‖_{Lᵖ}` for every compactly supported `C¹` path `u`
(`TauCeti.eLpNorm_smul_le_of_dichotomy`). It survives a perturbation `r` of the
equation with `‖r‖ ≤ δ ‖u‖` pointwise, for `δ` small compared with the constant
(`TauCeti.eLpNorm_smul_le_of_dichotomy_of_norm_le_mul`), as for a time-dependent
coefficient `A + R(s)` with `‖R(s)‖ ≤ δ` on the support of `u`. When the weight is differentiable
with `|ρ'| ≤ K' ρ`, the product rule bounds the derivative of the weighted path,
`‖(ρ u)'‖_{Lᵖ} ≤ ‖ρ (u' - A u - r)‖_{Lᵖ} + (K' + ‖A‖ + δ) ‖ρ u‖_{Lᵖ}`
(`TauCeti.eLpNorm_deriv_smul_le`), and so adds it to the left-hand side
(`TauCeti.eLpNorm_smul_add_eLpNorm_deriv_smul_le_of_dichotomy`): this is the estimate
of the weighted `W^{1,p}` norm of `u` by the weighted `Lᵖ` norm of `u' - A u - r`.

## Main results

* `ContinuousLinearMap.eLpNorm_smul_greenIntegral_le`: the weighted `Lᵖ` bound for the Green
  integral.
* `TauCeti.eLpNorm_smul_le_of_dichotomy`: the weighted a priori estimate for
  `d/ds - A`.
* `TauCeti.eLpNorm_smul_le_of_dichotomy_of_norm_le_mul`: the same, for a small
  perturbation of the equation.
* `TauCeti.eLpNorm_deriv_smul_le`: the product rule in weighted `Lᵖ` norms.
* `TauCeti.eLpNorm_smul_add_eLpNorm_deriv_smul_le_of_dichotomy`: the weighted
  `W^{1,p}` estimate.
* `TauCeti.exists_forall_eLpNorm_smul_add_eLpNorm_deriv_smul_le_of_dichotomy`: the same, with the
  constants `M` and `δ` chosen.
* `TauCeti.exists_forall_eLpNorm_add_eLpNorm_deriv_le_of_dichotomy`: the unweighted `W^{1,p}`
  estimate for `d/ds + B(s)` where `B(s)` is close to `-A`.

## References

* W. A. Coppel, *Dichotomies in Stability Theory*, Lecture Notes in Mathematics **629**,
  Springer (1978) (exponential dichotomies and the Green function of `u' = A u + g`).
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace Set Topology
open scoped NNReal ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {A P : X →L[ℝ] X} {K α C : ℝ≥0} {ρ : ℝ → ℝ} {β : ℝ} {p : ℝ≥0∞}

section Dichotomy

variable (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
  (hβα : β < α) (hρ0 : ∀ t, 0 ≤ ρ t) (hρC : ∀ t s, ρ t ≤ C * Real.exp (β * |t - s|) * ρ s)
include hs hu hβα hρ0 hρC

namespace ContinuousLinearMap

/-- **The Green integral is bounded on weighted `Lᵖ`.** Under an exponential dichotomy with
constant `K` and rate `α`, for an a.e.-strongly measurable weight `ρ ≥ 0` with
`ρ t ≤ C exp (β |t - s|) ρ s` and `β < α`, `‖ρ G g‖_{Lᵖ} ≤ 2 K C / (α - β) ‖ρ g‖_{Lᵖ}` for every
a.e.-strongly measurable `g` and every `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_smul_greenIntegral_le (hρ : AEStronglyMeasurable ρ) {g : ℝ → X}
    (hg : AEStronglyMeasurable g) (hp : 1 ≤ p) :
    eLpNorm (fun t ↦ ρ t • greenIntegral A P g t) p volume ≤
      ENNReal.ofReal (2 * (K * C) / (α - β)) * eLpNorm (fun t ↦ ρ t • g t) p volume := by
  refine TauCeti.eLpNorm_le_of_enorm_le_lintegral_exp_neg_mul_abs (sub_pos.2 hβα) (K * C)
    (hρ.smul (aestronglyMeasurable_greenIntegral hg)) (hρ.smul hg) (ae_of_all _ fun t ↦ ?_) hp
  calc ‖ρ t • greenIntegral A P g t‖ₑ = ‖ρ t‖ₑ * ‖greenIntegral A P g t‖ₑ := eNorm_smul _ _
    _ ≤ ‖ρ t‖ₑ * ∫⁻ s, ENNReal.ofReal (K * Real.exp (-(α * |t - s|))) * ‖g s‖ₑ := by
      gcongr
      exact enorm_greenIntegral_le hs hu g t
    _ = ∫⁻ s, ‖ρ t‖ₑ * (ENNReal.ofReal (K * Real.exp (-(α * |t - s|))) * ‖g s‖ₑ) :=
      (lintegral_const_mul' _ _ eNorm_ne_top).symm
    _ ≤ ∫⁻ s, ENNReal.ofReal (K * C * Real.exp (-((α - β) * |t - s|))) * ‖ρ s • g s‖ₑ := by
      refine lintegral_mono fun s ↦ ?_
      -- the weighted kernel `ρ t K exp (-α |t - s|) / ρ s` is at most `K C exp (-(α - β) |t - s|)`
      have hk : ρ t * (K * Real.exp (-(α * |t - s|))) ≤
          K * C * Real.exp (-((α - β) * |t - s|)) * ρ s := by
        calc ρ t * (K * Real.exp (-(α * |t - s|)))
            ≤ C * Real.exp (β * |t - s|) * ρ s * (K * Real.exp (-(α * |t - s|))) :=
              mul_le_mul_of_nonneg_right (hρC t s) (by positivity)
          _ = K * C * Real.exp (-((α - β) * |t - s|)) * ρ s := by
              rw [show -((α - β) * |t - s|) = β * |t - s| + -(α * |t - s|) by ring, Real.exp_add]
              ring
      rw [eNorm_smul, ← mul_assoc, ← mul_assoc, Real.eNorm_of_nonneg (hρ0 t),
        Real.eNorm_of_nonneg (hρ0 s), ← ENNReal.ofReal_mul (hρ0 t),
        ← ENNReal.ofReal_mul' (hρ0 s)]
      gcongr

end ContinuousLinearMap

namespace TauCeti

/-- **The weighted a priori estimate for `d/ds - A`.** Under an exponential dichotomy for
`exp (t A)` with constant `K`, rate `α` and a projection commuting with `A`, for an
a.e.-strongly measurable weight `ρ ≥ 0` with `ρ t ≤ C exp (β |t - s|) ρ s` and `β < α`, every
compactly supported `C¹` path `u` satisfies
`‖ρ u‖_{Lᵖ} ≤ 2 K C / (α - β) ‖ρ (u' - A u)‖_{Lᵖ}`. -/
theorem eLpNorm_smul_le_of_dichotomy (hρ : AEStronglyMeasurable ρ) (hAP : Commute A P)
    {u : ℝ → X} (hu₁ : ContDiff ℝ 1 u) (huc : HasCompactSupport u) (hp : 1 ≤ p) :
    eLpNorm (fun t ↦ ρ t • u t) p volume ≤
      ENNReal.ofReal (2 * (K * C) / (α - β)) *
        eLpNorm (fun t ↦ ρ t • (deriv u t - A (u t))) p volume := by
  have hgc : Continuous fun s ↦ deriv u s - A (u s) :=
    (hu₁.continuous_deriv le_rfl).sub (A.continuous.comp hu₁.continuous)
  have key := ContinuousLinearMap.eLpNorm_smul_greenIntegral_le hs hu hβα hρ0 hρC hρ
    hgc.aestronglyMeasurable hp
  rwa [funext (ContinuousLinearMap.greenIntegral_deriv_sub_eq hAP hu₁ huc)] at key

/-- **The weighted a priori estimate survives small perturbations.** Under the hypotheses of
`TauCeti.eLpNorm_smul_le_of_dichotomy`, with a continuous weight, write
`c = 2 K C / (α - β)` for its constant. If `‖r t‖ ≤ δ ‖u t‖` for all `t`, with `c δ ≤ 1 / 2`, then
`‖ρ u‖_{Lᵖ} ≤ 2 c ‖ρ (u' - A u - r)‖_{Lᵖ}`. For `r = R u` this is the estimate for the
coefficient `A + R(s)` with `‖R(s)‖ ≤ δ`. -/
theorem eLpNorm_smul_le_of_dichotomy_of_norm_le_mul (hρ : Continuous ρ) (hAP : Commute A P)
    {u : ℝ → X}
    (hu₁ : ContDiff ℝ 1 u) (huc : HasCompactSupport u) {r : ℝ → X}
    (hr : AEStronglyMeasurable r) {δ : ℝ≥0} (hrδ : ∀ t, ‖r t‖ ≤ δ * ‖u t‖)
    (hδ : 2 * (K * C) / (α - β) * δ ≤ 2⁻¹) (hp : 1 ≤ p) :
    eLpNorm (fun t ↦ ρ t • u t) p volume ≤
      ENNReal.ofReal (2 * (2 * (K * C) / (α - β))) *
        eLpNorm (fun t ↦ ρ t • (deriv u t - A (u t) - r t)) p volume := by
  set c : ℝ := 2 * (K * C) / (α - β)
  have hc : 0 ≤ c := div_nonneg (by positivity) (sub_pos.2 hβα).le
  set N := eLpNorm (fun t ↦ ρ t • u t) p volume
  set Y := eLpNorm (fun t ↦ ρ t • (deriv u t - A (u t) - r t)) p volume
  have hN : N ≠ ∞ :=
    ((hρ.smul hu₁.continuous).memLp_of_hasCompactSupport huc.smul_left).eLpNorm_ne_top
  -- the perturbation costs at most `δ ‖ρ u‖`
  have hrN : eLpNorm (fun t ↦ ρ t • r t) p volume ≤ ENNReal.ofReal δ * N := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hρ.aestronglyMeasurable.smul hr)
      (ae_of_all _ fun t ↦ ?_) p
    simp only [Pi.smul_apply', norm_smul, Real.norm_of_nonneg (hρ0 t)]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hrδ t) (hρ0 t)
  have hsplit : (fun t ↦ ρ t • (deriv u t - A (u t))) =
      (fun t ↦ ρ t • (deriv u t - A (u t) - r t)) + fun t ↦ ρ t • r t := by
    funext t
    simp [← smul_add]
  have h₁ : N ≤ ENNReal.ofReal c * Y + N / 2 := by
    calc N ≤ ENNReal.ofReal c * eLpNorm (fun t ↦ ρ t • (deriv u t - A (u t))) p volume :=
          eLpNorm_smul_le_of_dichotomy hs hu hβα hρ0 hρC hρ.aestronglyMeasurable hAP hu₁ huc hp
      _ ≤ ENNReal.ofReal c * (Y + ENNReal.ofReal δ * N) := by
          rw [hsplit]
          gcongr
          exact (eLpNorm_add_le hp).trans (by gcongr)
      _ = ENNReal.ofReal c * Y + ENNReal.ofReal (c * δ) * N := by
          rw [mul_add, ENNReal.ofReal_mul hc, mul_assoc]
      _ ≤ ENNReal.ofReal c * Y + N / 2 := by
          rw [ENNReal.div_eq_inv_mul]
          gcongr
          calc ENNReal.ofReal (c * δ) ≤ ENNReal.ofReal 2⁻¹ := ENNReal.ofReal_le_ofReal hδ
            _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  -- absorb `N / 2` into the left-hand side, which is finite
  refine (ENNReal.le_mul_two_of_le_add_div_two hN h₁).trans_eq ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm _ (2 : ℝ≥0∞), mul_assoc]

end TauCeti

end Dichotomy

namespace TauCeti

omit [CompleteSpace X] in
/-- **The product rule in weighted norms.** For a differentiable weight `ρ ≥ 0` with
`|ρ'| ≤ K' ρ` and a differentiable path `u`, with `‖r t‖ ≤ δ ‖u t‖`,
`‖(ρ u)'‖_{Lᵖ} ≤ ‖ρ (u' - A u - r)‖_{Lᵖ} + (K' + ‖A‖ + δ) ‖ρ u‖_{Lᵖ}`. -/
theorem eLpNorm_deriv_smul_le (hρd : Differentiable ℝ ρ) (hρ0 : ∀ t, 0 ≤ ρ t)
    {K' : ℝ≥0} (hK' : ∀ t, |deriv ρ t| ≤ K' * ρ t) {u : ℝ → X} (hud : Differentiable ℝ u)
    {r : ℝ → X} (hr : AEStronglyMeasurable r) {δ : ℝ≥0} (hrδ : ∀ t, ‖r t‖ ≤ δ * ‖u t‖)
    (hp : 1 ≤ p) :
    eLpNorm (deriv fun t ↦ ρ t • u t) p volume ≤
      eLpNorm (fun t ↦ ρ t • (deriv u t - A (u t) - r t)) p volume +
        ENNReal.ofReal (K' + ‖A‖ + δ) * eLpNorm (fun t ↦ ρ t • u t) p volume := by
  have hsplit : (deriv fun t ↦ ρ t • u t) = (fun t ↦ ρ t • (deriv u t - A (u t) - r t)) +
      fun t ↦ deriv ρ t • u t + ρ t • (A (u t) + r t) := by
    funext t
    rw [deriv_fun_smul (hρd t) (hud t), Pi.add_apply, smul_sub, smul_sub, smul_add]
    abel
  rw [hsplit]
  refine (eLpNorm_add_le hp).trans (add_le_add le_rfl
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (ae_of_all _ fun t ↦ ?_) p))
  · exact ((aestronglyMeasurable_deriv ρ volume).smul hud.continuous.aestronglyMeasurable).add
      (hρd.continuous.aestronglyMeasurable.smul
        ((A.continuous.comp hud.continuous).aestronglyMeasurable.add hr))
  · have hAr : ‖A (u t) + r t‖ ≤ (‖A‖ + δ) * ‖u t‖ :=
      (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (A.le_opNorm _) (hrδ t))
    calc ‖deriv ρ t • u t + ρ t • (A (u t) + r t)‖
        ≤ |deriv ρ t| * ‖u t‖ + ρ t * ‖A (u t) + r t‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hρ0 t)]
      _ ≤ K' * ρ t * ‖u t‖ + ρ t * ((‖A‖ + δ) * ‖u t‖) := by
          gcongr
          · exact hK' t
          · exact hρ0 t
      _ = (K' + ‖A‖ + δ) * ‖ρ t • u t‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hρ0 t)]
          ring

/-- **The weighted `W^{1,p}` estimate for `d/ds - A`.** Under an exponential dichotomy for
`exp (t A)` with constant `K`, rate `α` and a projection commuting with `A`, let `ρ ≥ 0` be a
differentiable weight with `ρ t ≤ C exp (β |t - s|) ρ s`, `β < α`, and `|ρ'| ≤ K' ρ`, and write
`c = 2 K C / (α - β)`. For every compactly supported `C¹` path `u` and every `r` with
`‖r t‖ ≤ δ ‖u t‖` and `c δ ≤ 1 / 2`,

`‖ρ u‖_{Lᵖ} + ‖(ρ u)'‖_{Lᵖ} ≤ (1 + 2 c (1 + K' + ‖A‖ + δ)) ‖ρ (u' - A u - r)‖_{Lᵖ}`. -/
theorem eLpNorm_smul_add_eLpNorm_deriv_smul_le_of_dichotomy
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hAP : Commute A P) (hβα : β < α) (hρd : Differentiable ℝ ρ) (hρ0 : ∀ t, 0 ≤ ρ t)
    (hρC : ∀ t s, ρ t ≤ C * Real.exp (β * |t - s|) * ρ s) {K' : ℝ≥0}
    (hK' : ∀ t, |deriv ρ t| ≤ K' * ρ t) {u : ℝ → X} (hu₁ : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) {r : ℝ → X} (hr : AEStronglyMeasurable r) {δ : ℝ≥0}
    (hrδ : ∀ t, ‖r t‖ ≤ δ * ‖u t‖) (hδ : 2 * (K * C) / (α - β) * δ ≤ 2⁻¹) (hp : 1 ≤ p) :
    eLpNorm (fun t ↦ ρ t • u t) p volume + eLpNorm (deriv fun t ↦ ρ t • u t) p volume ≤
      ENNReal.ofReal (1 + 2 * (2 * (K * C) / (α - β)) * (1 + K' + ‖A‖ + δ)) *
        eLpNorm (fun t ↦ ρ t • (deriv u t - A (u t) - r t)) p volume := by
  set c : ℝ := 2 * (K * C) / (α - β)
  have hc : 0 ≤ 2 * c := mul_nonneg zero_le_two (div_nonneg (by positivity) (sub_pos.2 hβα).le)
  have hL : (0 : ℝ) ≤ K' + ‖A‖ + δ := by positivity
  set N := eLpNorm (fun t ↦ ρ t • u t) p volume
  set Y := eLpNorm (fun t ↦ ρ t • (deriv u t - A (u t) - r t)) p volume
  have hN : N ≤ ENNReal.ofReal (2 * c) * Y :=
    eLpNorm_smul_le_of_dichotomy_of_norm_le_mul hs hu hβα hρ0 hρC hρd.continuous hAP hu₁ huc hr
      hrδ hδ hp
  have hD := eLpNorm_deriv_smul_le (A := A) hρd hρ0 hK' (hu₁.differentiable one_ne_zero) hr hrδ hp
  calc N + eLpNorm (deriv fun t ↦ ρ t • u t) p volume
      ≤ ENNReal.ofReal (2 * c) * Y + (Y + ENNReal.ofReal (K' + ‖A‖ + δ) *
          (ENNReal.ofReal (2 * c) * Y)) := by
        gcongr
        exact hD.trans (by gcongr)
    _ = ENNReal.ofReal (1 + 2 * c * (1 + K' + ‖A‖ + δ)) * Y := by
        rw [show (1 : ℝ) + K' + ‖A‖ + δ = 1 + (K' + ‖A‖ + δ) by ring,
          ENNReal.ofReal_add zero_le_one (mul_nonneg hc (add_nonneg zero_le_one hL)),
          ENNReal.ofReal_mul hc, ENNReal.ofReal_add zero_le_one hL, ENNReal.ofReal_one]
        ring

/-- **The weighted `W^{1,p}` estimate with its constants chosen.** Under an exponential dichotomy
for `exp (t A)` with constant `K`, rate `α` and a projection commuting with `A`, let `ρ ≥ 0` be a
differentiable weight with `ρ t ≤ C exp (β |t - s|) ρ s`, `β < α`, and `|ρ'| ≤ K' ρ`. Then there
are constants `M ≥ 0` and `δ > 0` such that every compactly supported `C¹` path `u` and every `r`
with `‖r t‖ ≤ δ ‖u t‖` satisfy

`‖ρ u‖_{Lᵖ} + ‖(ρ u)'‖_{Lᵖ} ≤ M ‖ρ (u' - A u - r)‖_{Lᵖ}`.

This is `TauCeti.eLpNorm_smul_add_eLpNorm_deriv_smul_le_of_dichotomy` with `δ` chosen small
compared with `2 K C / (α - β)`. -/
theorem exists_forall_eLpNorm_smul_add_eLpNorm_deriv_smul_le_of_dichotomy
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hAP : Commute A P) (hβα : β < α) (hρd : Differentiable ℝ ρ) (hρ0 : ∀ t, 0 ≤ ρ t)
    (hρC : ∀ t s, ρ t ≤ C * Real.exp (β * |t - s|) * ρ s) {K' : ℝ≥0}
    (hK' : ∀ t, |deriv ρ t| ≤ K' * ρ t) (hp : 1 ≤ p) :
    ∃ M δ : ℝ, 0 ≤ M ∧ 0 < δ ∧ ∀ u r : ℝ → X, ContDiff ℝ 1 u → HasCompactSupport u →
      AEStronglyMeasurable r → (∀ t, ‖r t‖ ≤ δ * ‖u t‖) →
      eLpNorm (fun t ↦ ρ t • u t) p volume + eLpNorm (deriv fun t ↦ ρ t • u t) p volume ≤
        ENNReal.ofReal M * eLpNorm (fun t ↦ ρ t • (deriv u t - A (u t) - r t)) p volume := by
  set κ : ℝ := 2 * (K * C) / (α - β) with hκ_def
  set δ : ℝ := (2 * (κ + 1))⁻¹
  have hδ0 : 0 < δ := by positivity
  have hδ : κ * δ ≤ 2⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hδe : (δ.toNNReal : ℝ) = δ := Real.coe_toNNReal _ hδ0.le
  refine ⟨1 + 2 * κ * (1 + K' + ‖A‖ + δ), δ, by positivity, hδ0, fun u r hu₁ huc hr hrδ ↦ ?_⟩
  have key := eLpNorm_smul_add_eLpNorm_deriv_smul_le_of_dichotomy (δ := δ.toNNReal) hs hu hAP
    hβα hρd hρ0 hρC hK' hu₁ huc hr (by rwa [hδe]) (by rwa [hδe, ← hκ_def]) hp
  rwa [hδe, ← hκ_def] at key

/-- **The `W^{1,p}` estimate for `d/ds + B(s)` with `B(s)` close to `-A`.** Under an exponential
dichotomy for `exp (t A)` with constant `K`, rate `α > 0` and a projection commuting with `A`, and
for a continuous family `B` of operators, there are constants `M ≥ 0` and `δ > 0` such that every
compactly supported `C¹` path `ξ` with `‖B t + A‖ ≤ δ` on its support satisfies

`‖ξ‖_{Lᵖ} + ‖ξ'‖_{Lᵖ} ≤ M ‖ξ' + B ξ‖_{Lᵖ}`.

This is the estimate near a hyperbolic end of the operator `ξ ↦ ξ' + B ξ`, where `B(t) → -A`. It is
the case of the constant weight `1` and the perturbation `r = -(B + A) ξ` of
`TauCeti.exists_forall_eLpNorm_smul_add_eLpNorm_deriv_smul_le_of_dichotomy`. -/
theorem exists_forall_eLpNorm_add_eLpNorm_deriv_le_of_dichotomy
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : X, ‖exp (t • A) (P w)‖ ≤ K * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : X, ‖exp (t • A) (w - P w)‖ ≤ K * Real.exp (α * t) * ‖w‖)
    (hα : 0 < α) (hAP : Commute A P) {B : ℝ → X →L[ℝ] X} (hB : Continuous B) (hp : 1 ≤ p) :
    ∃ M δ : ℝ, 0 ≤ M ∧ 0 < δ ∧ ∀ ξ : ℝ → X, ContDiff ℝ 1 ξ → HasCompactSupport ξ →
      (∀ t ∈ tsupport ξ, ‖B t + A‖ ≤ δ) →
      eLpNorm ξ p volume + eLpNorm (deriv ξ) p volume ≤
        ENNReal.ofReal M * eLpNorm (fun t ↦ deriv ξ t + B t (ξ t)) p volume := by
  -- the constant weight `1`, with `C = 1`, `β = α / 2` and `K' = 0`
  obtain ⟨M, δ, hM, hδ0, hest⟩ := exists_forall_eLpNorm_smul_add_eLpNorm_deriv_smul_le_of_dichotomy
    (ρ := fun _ ↦ 1) (C := 1) (K' := 0) hs hu hAP (half_lt_self (NNReal.coe_pos.2 hα))
    (differentiable_const _) (fun _ ↦ zero_le_one)
    (fun t s ↦ by simpa using Real.one_le_exp (by positivity : 0 ≤ α / 2 * |t - s|))
    (fun t ↦ by simp) hp
  refine ⟨M, δ, hM, hδ0, fun ξ hξ hξc hBA ↦ ?_⟩
  -- the perturbation `r = -(B + A) ξ` is at most `δ ‖ξ‖`, since `ξ` vanishes off its support
  have hr : ∀ t, ‖-((B t + A) (ξ t))‖ ≤ δ * ‖ξ t‖ := fun t ↦ by
    by_cases ht : t ∈ tsupport ξ
    · rw [norm_neg]
      exact ((B t + A).le_opNorm _).trans (by gcongr; exact hBA t ht)
    · simp [image_eq_zero_of_notMem_tsupport ht]
  have heq (t : ℝ) : deriv ξ t - A (ξ t) - -((B t + A) (ξ t)) = deriv ξ t + B t (ξ t) := by
    rw [sub_neg_eq_add, IsAddApply.add_apply]
    abel
  simpa only [one_smul, heq] using hest ξ (fun t ↦ -((B t + A) (ξ t))) hξ hξc
    ((hB.add continuous_const).clm_apply hξ.continuous).neg.aestronglyMeasurable hr

end TauCeti
