/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Bounds from integrals over sets of finite measure

On a σ-finite measure space, bounds on integrals over all sets of finite measure give pointwise
and `L¹` bounds. If `|∫_s f| ≤ M μ(s)` for every set `s` of finite measure, then `|f| ≤ M` almost
everywhere (`TauCeti.ae_norm_le_of_abs_setIntegral_le`). If `∫_s |f| ≤ A` for every such `s`,
then `f` is integrable (`TauCeti.integrable_of_setIntegral_norm_le`) with `∫ |f| ≤ A`
(`TauCeti.integral_norm_le_of_setIntegral_norm_le`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- A function whose integral over every set `s` of finite measure is at most `M μ(s)` in
absolute value is bounded by `M` almost everywhere. -/
theorem ae_norm_le_of_abs_setIntegral_le {f : α → ℝ} {M : ℝ}
    (hfs : ∀ s : Set α, μ s < ∞ → IntegrableOn f s μ)
    (hset : ∀ s, MeasurableSet s → μ s < ∞ → |∫ x in s, f x ∂μ| ≤ M * μ.real s) :
    ∀ᵐ y ∂μ, ‖f y‖ ≤ M := by
  have hle (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : ∀ᵐ y ∂μ, σ * f y ≤ M := by
    have hσf (s : Set α) (hμs : μ s < ∞) : IntegrableOn (fun y ↦ M - σ * f y) s μ :=
      (integrableOn_const hμs.ne).sub ((hfs s hμs).const_mul σ)
    have hpos (s : Set α) (hs : MeasurableSet s) (hμs : μ s < ∞) :
        0 ≤ ∫ y in s, (M - σ * f y) ∂μ := by
      rw [integral_sub (integrableOn_const hμs.ne) ((hfs s hμs).const_mul σ), setIntegral_const,
        integral_const_mul, smul_eq_mul]
      have := hset s hs hμs
      rcases hσ with rfl | rfl
      · nlinarith [le_abs_self (∫ x in s, f x ∂μ)]
      · nlinarith [neg_abs_le (∫ x in s, f x ∂μ)]
    filter_upwards [ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
      (fun s _ hμs ↦ hσf s hμs) hpos] with y hy
    simpa using hy
  filter_upwards [hle 1 (Or.inl rfl), hle (-1) (Or.inr rfl)] with y h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

omit [SigmaFinite μ] in
/-- The real bound `∫_s ‖f‖ ≤ A` on a set of finite measure, as a bound on the lower integral
of `‖f‖ₑ`. -/
private theorem setLIntegral_enorm_le_ofReal {f : α → ℝ} {A : ℝ}
    (hfs : ∀ s : Set α, μ s < ∞ → IntegrableOn f s μ)
    (hL : ∀ s, MeasurableSet s → μ s < ∞ → ∫ x in s, ‖f x‖ ∂μ ≤ A) (s : Set α)
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) : ∫⁻ x in s, ‖f x‖ₑ ∂μ ≤ ENNReal.ofReal A := by
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hfs s hμs.lt_top)]
  exact ENNReal.ofReal_le_ofReal (hL s hs hμs.lt_top)

/-- A function whose integral of `‖f‖` over every set of finite measure is at most `A` is
integrable. -/
theorem integrable_of_setIntegral_norm_le {f : α → ℝ} {A : ℝ} (hsm : AEStronglyMeasurable f μ)
    (hfs : ∀ s : Set α, μ s < ∞ → IntegrableOn f s μ)
    (hL : ∀ s, MeasurableSet s → μ s < ∞ → ∫ x in s, ‖f x‖ ∂μ ≤ A) : Integrable f μ :=
  integrable_of_forall_fin_meas_le _ ENNReal.ofReal_lt_top hsm (setLIntegral_enorm_le_ofReal hfs hL)

/-- If the integral of `‖f‖` over every set of finite measure is at most `A`, then so is the
integral of `‖f‖` over the whole space. -/
theorem integral_norm_le_of_setIntegral_norm_le {f : α → ℝ} {A : ℝ}
    (hsm : AEStronglyMeasurable f μ) (hfs : ∀ s : Set α, μ s < ∞ → IntegrableOn f s μ)
    (hL : ∀ s, MeasurableSet s → μ s < ∞ → ∫ x in s, ‖f x‖ ∂μ ≤ A) : ∫ x, ‖f x‖ ∂μ ≤ A := by
  have hA0 : 0 ≤ A := by simpa using hL ∅ MeasurableSet.empty (by simp)
  rw [integral_norm_eq_lintegral_eNorm hsm]
  exact ENNReal.toReal_le_of_le_ofReal hA0
    (lintegral_le_of_forall_fin_meas_le _ (setLIntegral_enorm_le_ofReal hfs hL))

end TauCeti
