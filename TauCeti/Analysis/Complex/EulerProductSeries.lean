/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.Complex.EulerProduct
public import TauCeti.NumberTheory.ModularForms.EulerDiscriminant
public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic
/-!
# Euler reciprocal series for the same analytic function

This contribution was aided by Muse Spark and Codex.
-/
public noncomputable section
open Filter Topology
namespace TauCeti
/-- The formal inverse of the native Taylor series reconstructs the same analytic reciprocal
on the entire open ball, with convergence in the conclusion. -/
private theorem hasSum_inverse_nativeTaylor {g : ℂ → ℂ} {r : ℝ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r))
    (hne : ∀ z ∈ Metric.ball 0 r, g z ≠ 0) {z : ℂ} (hz : z ∈ Metric.ball 0 r) :
    HasSum (fun n : ℕ ↦ ((TauCeti.taylorSeries g 0)⁻¹).coeff n * z ^ n) (g z)⁻¹ := by
  have hz0 : (0 : ℂ) ∈ Metric.ball 0 r := by simpa using Metric.pos_of_mem_ball hz
  have hg0 : AnalyticAt ℂ g 0 := hg.analyticAt (Metric.isOpen_ball.mem_nhds hz0)
  have hginv : DifferentiableOn ℂ g⁻¹ (Metric.ball 0 r) := hg.inv hne
  have hi0 := hg0.inv (hne 0 hz0)
  rw [← TauCeti.taylorSeries_inv hg0 (hne 0 hz0)]
  convert Complex.hasSum_taylorSeries_on_ball hginv hz using 1
  funext n
  rw [hi0.coeff_taylorSeries_eq_iteratedDeriv_div n]
  simp only [sub_zero, smul_eq_mul]
  ring
/-- The proved general Euler product supplies every analytic hypothesis of the formal
inverse reconstruction, with all polynomially bounded multiplicities retained. -/
theorem hasSum_euler_inverse_nativeTaylor (b : ℕ → ℕ) {C : ℝ} (d : ℕ)
    (hb : ∀ n : ℕ, (b (n + 1) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((TauCeti.taylorSeries (TauCeti.eulerProduct b) 0)⁻¹).coeff n * z ^ n)
      (TauCeti.eulerProduct b z)⁻¹ := by
  apply hasSum_inverse_nativeTaylor (r := 1)
  · simpa only [Metric.ball, dist_zero_right] using
      TauCeti.eulerProduct_differentiableOn b d hb
  · intro w hw
    exact TauCeti.eulerProduct_ne_zero b d hb (by simpa using hw)
  · simpa using hz
/-- A formal supplier satisfying the exact inverse identity has coefficients of the SAME
analytic reciprocal at every point of the disc; convergence is part of the conclusion. -/
theorem hasSum_euler_of_formal_inverse (b : ℕ → ℕ) {C : ℝ} (d : ℕ)
    (hb : ∀ n : ℕ, (b (n + 1) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d)
    (F : PowerSeries ℂ) (hF : F * TauCeti.taylorSeries (TauCeti.eulerProduct b) 0 = 1)
    {z : ℂ} (hz : ‖z‖ < 1) : HasSum (fun n : ℕ ↦ F.coeff n * z ^ n)
      (TauCeti.eulerProduct b z)⁻¹ := by
  have hc : (TauCeti.taylorSeries (TauCeti.eulerProduct b) 0).constantCoeff ≠ 0 := by
    simp [TauCeti.constantCoeff_taylorSeries, TauCeti.eulerProduct_zero]
  have hEq : F = (TauCeti.taylorSeries (TauCeti.eulerProduct b) 0)⁻¹ :=
    (PowerSeries.eq_inv_iff_mul_eq_one hc).mpr hF
  rw [hEq]
  exact hasSum_euler_inverse_nativeTaylor b d hb hz
/-- Every positive-period q-parameter and integer pole shift has the SAME convergent
coefficient series, supplied by the formal inverse of the native Taylor series. -/
theorem hasSum_eulerReciprocal_nativeTaylor {h : ℝ} (hh : 0 < h) (b : ℕ → ℕ)
    {C : ℝ} (d : ℕ) (K : ℤ)
    (hb : ∀ n : ℕ, (b (n + 1) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d)
    (τ : UpperHalfPlane) :
    HasSum (fun n : ℕ ↦ ((TauCeti.taylorSeries (TauCeti.eulerProduct b) 0)⁻¹).coeff n *
      Function.Periodic.qParam h τ ^ n / Function.Periodic.qParam h τ ^ K)
      (TauCeti.eulerReciprocal h b K τ) := by
  simpa only [TauCeti.eulerReciprocal] using
    (hasSum_euler_inverse_nativeTaylor b d hb
      (Function.Periodic.norm_qParam_lt_one hh τ.im_pos)).div_const
      (Function.Periodic.qParam h τ ^ K)
/-- The same native coefficient series reconstructs the actual inverse discriminant;
this supplies the inverse factor used in the VVMF pole-clearing interface. -/
theorem hasSum_discriminant_inverse_nativeTaylor (τ : UpperHalfPlane) :
    HasSum (fun n : ℕ ↦
      ((TauCeti.taylorSeries (TauCeti.eulerProduct (fun _ ↦ 24)) 0)⁻¹).coeff n *
        Function.Periodic.qParam 1 τ ^ n / Function.Periodic.qParam 1 τ)
      (_root_.ModularForm.discriminant τ)⁻¹ := by
  have h := hasSum_eulerReciprocal_nativeTaylor (by norm_num : (0 : ℝ) < 1)
    (fun _ ↦ 24) (C := 24) 0 1 (by intro n; simp) τ
  simpa only [_root_.ModularForm.eulerReciprocal_eq_discriminant_inv, zpow_one] using h
end TauCeti
