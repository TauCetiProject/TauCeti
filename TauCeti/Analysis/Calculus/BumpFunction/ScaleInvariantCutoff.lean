/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cutoffs with small scale-invariant gradient

A cutoff `χ` equal to `1` on the ball of radius `r` about the origin and to `0` off the ball of
radius `2 r` has a derivative of size `1 / r`, so `‖x‖ ‖Dχ(x)‖` is of size `1`, whatever `r` is.
Spreading the transition over many scales makes this scale-invariant quantity as small as desired:
for all `ρ, η > 0` there is a smooth cutoff `χ`, equal to `1` near the origin and to `0` off the
ball of radius `ρ`, with `‖x‖ ‖Dχ(x)‖ ≤ η` everywhere
(`TauCeti.exists_contDiff_cutoff_norm_mul_norm_fderiv_le`). It is a function of `log (δ + ‖x‖²)`,
for a small `δ > 0` depending on `ρ` and `η`.

Such a cutoff interpolates between two maps `f` and `g` with `f 0 = g 0` with a controlled
derivative: the error term `Dχ ⊗ (f - g)` of `D(χ f + (1 - χ) g)` is at most `η` times a
Lipschitz constant of `f - g`, even if `Df(0) ≠ Dg(0)`.
-/

public section

open Set Filter Topology
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The function `x ↦ log (δ + ‖x‖²)` has scale-invariant gradient at most `2`. -/
private theorem norm_mul_norm_fderiv_log_add_norm_sq_le {δ : ℝ} (hδ : 0 < δ) (x : E) :
    ‖x‖ * ‖fderiv ℝ (fun x : E ↦ Real.log (δ + ‖x‖ ^ 2)) x‖ ≤ 2 := by
  have hpos : 0 < δ + ‖x‖ ^ 2 := by positivity
  rw [(((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add δ).log hpos.ne').fderiv, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  have hn : ‖(2 : ℕ) • innerSL ℝ x‖ ≤ 2 * ‖x‖ :=
    (norm_nsmul_le ..).trans_eq (by rw [innerSL_apply_norm]; norm_num)
  calc ‖x‖ * ((δ + ‖x‖ ^ 2)⁻¹ * ‖(2 : ℕ) • innerSL ℝ x‖)
      ≤ ‖x‖ * ((δ + ‖x‖ ^ 2)⁻¹ * (2 * ‖x‖)) := by gcongr
    _ = 2 * ‖x‖ ^ 2 / (δ + ‖x‖ ^ 2) := by ring
    _ ≤ 2 := by rw [div_le_iff₀ hpos]; linarith

/-- **Cutoffs with small scale-invariant gradient.** For all `ρ, η > 0` there is a smooth function
`χ : E → [0, 1]`, equal to `1` near the origin and to `0` where `ρ ≤ ‖x‖`, with
`‖x‖ ‖Dχ(x)‖ ≤ η` for every `x`. -/
theorem exists_contDiff_cutoff_norm_mul_norm_fderiv_le {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝 0, χ x = 1) ∧
      (∀ x, ρ ≤ ‖x‖ → χ x = 0) ∧ ∀ x, ‖x‖ * ‖fderiv ℝ χ x‖ ≤ η := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  -- The cutoff is `σ (κ log (ρ² / (δ + ‖x‖²)))`, with `κ` small and `κ log (ρ² / (2 δ)) = 1`.
  set κ : ℝ := η / (2 * (L + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  set δ : ℝ := ρ ^ 2 * Real.exp (-κ⁻¹) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hpos (x : E) : 0 < δ + ‖x‖ ^ 2 := by positivity
  set g : E → ℝ := fun x ↦ κ * (Real.log (ρ ^ 2) - Real.log (δ + ‖x‖ ^ 2)) with hg
  have hlogc : ContDiff ℝ ∞ fun x : E ↦ Real.log (δ + ‖x‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log fun x ↦ (hpos x).ne'
  have hgc : ContDiff ℝ ∞ g := contDiff_const.mul (contDiff_const.sub hlogc)
  refine ⟨fun x ↦ Real.smoothTransition (g x), Real.smoothTransition.contDiff.comp hgc,
    fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, fun x hx ↦ ?_,
    fun x ↦ ?_⟩
  · have hnhds : ∀ᶠ x : E in 𝓝 0, ‖x‖ ^ 2 < δ :=
      (continuous_norm.pow 2).continuousAt.eventually_lt continuousAt_const (by simpa using hδ0)
    filter_upwards [hnhds] with x hx
    refine Real.smoothTransition.one_of_one_le ?_
    have hlog : Real.log (δ + ‖x‖ ^ 2) ≤ Real.log (ρ ^ 2) - κ⁻¹ := by
      calc Real.log (δ + ‖x‖ ^ 2) ≤ Real.log (ρ ^ 2 * Real.exp (-κ⁻¹)) :=
            Real.log_le_log (hpos x) (by linarith)
        _ = Real.log (ρ ^ 2) - κ⁻¹ := by
            rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, sub_eq_add_neg]
    calc (1 : ℝ) = κ * κ⁻¹ := (mul_inv_cancel₀ hκ0.ne').symm
      _ ≤ g x := by simp only [hg]; gcongr; linarith
  · refine Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hκ0.le ?_)
    rw [sub_nonpos]
    exact Real.log_le_log (by positivity) (by nlinarith)
  · have hσ : HasFDerivAt (fun x ↦ Real.smoothTransition (g x)) _ x :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        (g x)).hasDerivAt.comp_hasFDerivAt x
        (((hlogc.differentiable (by simp) x).hasFDerivAt.const_sub _).const_mul κ)
    rw [hσ.fderiv, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hκ0.le]
    calc ‖x‖ * (‖deriv Real.smoothTransition (g x)‖ *
          (κ * ‖fderiv ℝ (fun x : E ↦ Real.log (δ + ‖x‖ ^ 2)) x‖))
        ≤ ‖x‖ * (L * (κ * ‖fderiv ℝ (fun x : E ↦ Real.log (δ + ‖x‖ ^ 2)) x‖)) := by
          gcongr
          exact hL _
      _ = L * κ * (‖x‖ * ‖fderiv ℝ (fun x : E ↦ Real.log (δ + ‖x‖ ^ 2)) x‖) := by ring
      _ ≤ L * κ * 2 := by gcongr; exact norm_mul_norm_fderiv_log_add_norm_sq_le hδ0 x
      _ = η * (L / (L + 1)) := by rw [hκ]; field_simp
      _ ≤ η := mul_le_of_le_one_right hη.le (by rw [div_le_one (by positivity)]; linarith)

end TauCeti
