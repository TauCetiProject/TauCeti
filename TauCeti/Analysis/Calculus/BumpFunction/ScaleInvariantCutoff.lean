/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Geometry.Manifold.Riemannian.Surface.LogCutoff.Profile

/-!
# Cutoffs with small scale-invariant gradient

A cutoff `χ` equal to `1` on the ball of radius `r` about the origin and to `0` off the ball of
radius `2 r` has a derivative of size `1 / r`, so `‖x‖ ‖Dχ(x)‖` is of size `1`, whatever `r` is.
Spreading the transition over many scales makes this scale-invariant quantity as small as desired:
for all `ρ, η > 0` there is a smooth cutoff `χ`, equal to `1` near the origin and to `0` off the
ball of radius `ρ`, with `‖x‖ ‖Dχ(x)‖ ≤ η` everywhere
(`TauCeti.exists_contDiff_cutoff_norm_mul_norm_fderiv_le`). It is `1 - ψ(‖x‖)` for the
logarithmic cutoff profile `ψ = TauCeti.logCutoffProfile ε ρ`, with `ε > 0` so small that
`c₀ / log (ρ / ε) ≤ η`.

Such a cutoff interpolates between two maps `f` and `g` with `f 0 = g 0` with a controlled
derivative: the error term `Dχ ⊗ (f - g)` of `D(χ f + (1 - χ) g)` is at most `η` times a
Lipschitz constant of `f - g`, even if `Df(0) ≠ Dg(0)`. In particular, interpolating between the
identity and a map `f` with `‖f x - x‖ ≤ L ‖x‖` and `c ‖v‖² ≤ ⟪Df(x) v, v⟫` keeps the derivative
of the cutoff perturbation `x ↦ x + χ x • (f x - x)` positive when `L η < min 1 c`
(`DifferentiableAt.le_inner_fderiv_cutoff_perturbation`).
-/

public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `ρ, η > 0` there is a scale `ε ∈ (0, ρ / 4]` with `c₀ / log (ρ / ε) ≤ η`, for the
constant `c₀ = TauCeti.logCutoffConst` of the logarithmic cutoff profile. -/
private theorem exists_pos_logCutoffConst_div_log_le {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ ε > 0, 4 * ε ≤ ρ ∧ logCutoffConst / Real.log (ρ / ε) ≤ η := by
  have hc : 0 < logCutoffConst / η := div_pos logCutoffConst_pos hη
  refine ⟨ρ / 4 * Real.exp (-(logCutoffConst / η)), by positivity, ?_, ?_⟩
  · nlinarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hc.le)]
  · have hρε : ρ / (ρ / 4 * Real.exp (-(logCutoffConst / η))) =
        4 * Real.exp (logCutoffConst / η) := by
      rw [Real.exp_neg]
      field_simp
    have hΛ : logCutoffConst / η ≤ Real.log (4 * Real.exp (logCutoffConst / η)) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    rw [hρε, div_le_iff₀ (hc.trans_le hΛ)]
    rwa [div_le_iff₀' hη] at hΛ

/-- **Cutoffs with small scale-invariant gradient.** For all `ρ, η > 0` there is a smooth function
`χ : E → [0, 1]`, equal to `1` near the origin and to `0` where `ρ ≤ ‖x‖`, with
`‖x‖ ‖Dχ(x)‖ ≤ η` for every `x`. -/
theorem exists_contDiff_cutoff_norm_mul_norm_fderiv_le {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝 0, χ x = 1) ∧
      (∀ x, ρ ≤ ‖x‖ → χ x = 0) ∧ ∀ x, ‖x‖ * ‖fderiv ℝ χ x‖ ≤ η := by
  -- The cutoff is `1 - ψ ‖x‖` for the logarithmic cutoff profile `ψ = logCutoffProfile ε ρ`, with
  -- `ε` so small that `c₀ / log (ρ / ε) ≤ η`.
  obtain ⟨ε, hε, h4, hεη⟩ := exists_pos_logCutoffConst_div_log_le hρ hη
  have h2 : 2 * ε ≤ ρ := by linarith
  have hΛ : 0 < Real.log (ρ / ε) := Real.log_pos ((one_lt_div hε).2 (by linarith))
  set ψ := logCutoffProfile ε ρ
  have hψ : ContDiff ℝ ∞ ψ := contDiff_logCutoffProfile hρ.ne'
  have hψ0 : ∀ᶠ x : E in 𝓝 0, ψ ‖x‖ = 0 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) hε] with x hx
    exact logCutoffProfile_eq_zero_of_le h2 (mem_closedBall_zero_iff.1 hx)
  refine ⟨fun x ↦ 1 - ψ ‖x‖, ?_, fun x ↦ ⟨sub_nonneg.2 (logCutoffProfile_le_one hε h2 _),
    sub_le_self _ (logCutoffProfile_nonneg hε h2 _)⟩, ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact contDiffAt_const.congr_of_eventuallyEq (by
        filter_upwards [hψ0] with y hy
        rw [hy, sub_zero])
    · exact contDiffAt_const.sub (hψ.contDiffAt.comp x (contDiffAt_norm ℝ hx))
  · filter_upwards [hψ0] with x hx
    rw [hx, sub_zero]
  · exact sub_eq_zero.2 (logCutoffProfile_eq_one_of_ge hε h2 hx).symm
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [norm_zero, zero_mul]
      exact hη.le
    have hd : HasFDerivAt (fun x : E ↦ 1 - ψ ‖x‖)
        (-(deriv ψ ‖x‖ • fderiv ℝ (fun x : E ↦ ‖x‖) x)) x :=
      ((hψ.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x
        ((contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero).hasFDerivAt).const_sub 1
    have hnorm : ‖fderiv ℝ (fun x : E ↦ ‖x‖) x‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (lipschitzWith_one_norm (E := E))
    rw [hd.fderiv, norm_neg, norm_smul,
      Real.norm_of_nonneg (deriv_logCutoffProfile_nonneg hε h2 _)]
    calc ‖x‖ * (deriv ψ ‖x‖ * ‖fderiv ℝ (fun x : E ↦ ‖x‖) x‖)
        ≤ ‖x‖ * (logCutoffConst / (‖x‖ * Real.log (ρ / ε)) * 1) := by
          gcongr
          · exact div_nonneg logCutoffConst_pos.le (by positivity)
          · exact deriv_logCutoffProfile_le hε h4 (norm_nonneg x)
      _ = logCutoffConst / Real.log (ρ / ε) := by field_simp
      _ ≤ η := hεη

/-- **Cutting off a strongly monotone map towards the identity.** Interpolating between the
identity and a map `f` with `c ‖v‖² ≤ ⟪Df(x) v, v⟫` and `‖f x - x‖ ≤ L ‖x‖` by the cutoff
perturbation `x ↦ x + χ x • (f x - x)`, with `χ x ∈ [0, 1]`, keeps the derivative positive when the
scale-invariant gradient `‖x‖ ‖Dχ(x)‖` of the cutoff is at most `η`, with `L η < min 1 c`. -/
theorem _root_.DifferentiableAt.le_inner_fderiv_cutoff_perturbation {χ : E → ℝ} {f : E → E}
    {x : E} {c L η : ℝ}
    (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x) (hχI : χ x ∈ Icc (0 : ℝ) 1)
    (hη : ‖x‖ * ‖fderiv ℝ χ x‖ ≤ η) (hL : 0 ≤ L) (hfL : ‖f x - x‖ ≤ L * ‖x‖)
    (hc : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ f x v, v⟫) (v : E) :
    (min 1 c - L * η) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (fun x ↦ x + χ x • (f x - x)) x v, v⟫ := by
  rw [(hχ.hasFDerivAt_cutoff_perturbation hf).fderiv]
  have herr : |fderiv ℝ χ x v * ⟪f x - x, v⟫| ≤ L * η * ‖v‖ ^ 2 := by
    rw [abs_mul]
    calc |fderiv ℝ χ x v| * |⟪f x - x, v⟫|
        ≤ (‖fderiv ℝ χ x‖ * ‖v‖) * (L * ‖x‖ * ‖v‖) := by
          gcongr
          · exact (fderiv ℝ χ x).le_opNorm v
          · exact (abs_real_inner_le_norm _ _).trans (by gcongr)
      _ = L * (‖x‖ * ‖fderiv ℝ χ x‖) * ‖v‖ ^ 2 := by ring
      _ ≤ L * η * ‖v‖ ^ 2 := by gcongr
  have hconv : min 1 c * ‖v‖ ^ 2 ≤ (1 - χ x) * ‖v‖ ^ 2 + χ x * ⟪fderiv ℝ f x v, v⟫ := by
    have h₁ : min 1 c * ‖v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 := by gcongr; exact min_le_left _ _
    have h₂ : min 1 c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ f x v, v⟫ :=
      (by gcongr; exact min_le_right _ _ : _ ≤ c * ‖v‖ ^ 2).trans (hc v)
    nlinarith [hχI.1, hχI.2, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hχI.2),
      mul_le_mul_of_nonneg_left h₂ hχI.1]
  have hinner : ⟪(ContinuousLinearMap.id ℝ E + (χ x • (fderiv ℝ f x - ContinuousLinearMap.id ℝ E) +
      (fderiv ℝ χ x).smulRight (f x - x))) v, v⟫ =
      (1 - χ x) * ‖v‖ ^ 2 + χ x * ⟪fderiv ℝ f x v, v⟫ + fderiv ℝ χ x v * ⟪f x - x, v⟫ := by
    simp [inner_add_left, inner_sub_left, inner_smul_left]
    ring
  rw [hinner]
  linarith [(abs_le.1 herr).1]


end TauCeti
