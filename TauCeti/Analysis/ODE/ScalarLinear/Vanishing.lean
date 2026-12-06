/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Solutions of `b' = μ b` that do not decay vanish

A solution of the scalar linear equation `b' = μ(s) b` on `ℝ`, with a continuous real coefficient
`μ`, is `b(s) = exp (∫_{s₀}^s μ) b(s₀)`
(`TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul`). So its size is
`‖b(s)‖ = ‖b(s₀)‖ exp ∫_{s₀}^s μ` (`TauCeti.norm_eq_mul_exp_integral_of_hasDerivAt`), it vanishes
everywhere as soon as it vanishes at one point (`TauCeti.eq_zero_of_hasDerivAt_of_eq_zero`), and its
size is monotone on every interval where `μ` has a sign. This file records two consequences, the
decay alternatives that decide the kernels of the operators `d/ds - μ(s)` on half-lines:

* if `μ ≥ 0` on `[s₀, ∞)`, then `‖b‖` cannot decrease there, so a solution with `‖b‖²` integrable
  on `(s₀, ∞)` vanishes (`TauCeti.eq_zero_of_hasDerivAt_of_integrableOn_Ioi`);
* if `μ ≤ -δ < 0` on `(-∞, s₀]`, then `‖b‖` grows like `e^{δ (s₀ - s)}` going left, so a solution
  bounded on `(-∞, s₀]` vanishes (`TauCeti.eq_zero_of_hasDerivAt_of_bounded_Iic`).

These are the one-dimensional statements behind the vanishing of the Fourier modes of solutions of
`∂s f + i ∂t f = ν(s) f` on the cylinder, in
`TauCeti.Analysis.Complex.CauchyRiemann.CylinderModes`.
-/

public section

open Complex MeasureTheory Set Filter Topology

namespace TauCeti

variable {b : ℝ → ℂ} {μ : ℝ → ℝ}

/-- The size of a solution of `b' = μ b` is `‖b(s)‖ = ‖b(s₀)‖ exp ∫_{s₀}^s μ`, by the
integrating factor (`TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul`). -/
theorem norm_eq_mul_exp_integral_of_hasDerivAt (hμ : Continuous μ)
    (hb : ∀ s, HasDerivAt b (μ s * b s) s) (s₀ s : ℝ) :
    ‖b s‖ = ‖b s₀‖ * Real.exp (∫ r in s₀..s, μ r) := by
  have h := eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_univ hμ.continuousOn
    (P := b) (fun u _ ↦ by simpa [← Complex.real_smul] using (hb u).hasDerivWithinAt (s := univ))
    (mem_univ s₀) (mem_univ s)
  rw [h, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]

/-- A solution of `b' = μ b` vanishing at one point vanishes everywhere. -/
theorem eq_zero_of_hasDerivAt_of_eq_zero (hμ : Continuous μ)
    (hb : ∀ s, HasDerivAt b (μ s * b s) s) {s₀ : ℝ} (h₀ : ‖b s₀‖ = 0) : b = 0 := by
  funext s
  rw [Pi.zero_apply, ← norm_eq_zero, norm_eq_mul_exp_integral_of_hasDerivAt hμ hb s₀ s, h₀,
    zero_mul]

/-- A square integrable function bounded below by a constant on a half-line of infinite measure
vanishes at the constant. -/
private theorem eq_zero_of_le_norm_of_integrableOn {s : Set ℝ} (hsm : MeasurableSet s)
    (hs : volume s = ⊤) {m : ℝ} (hm : 0 ≤ m) (hle : ∀ r ∈ s, m ≤ ‖b r‖)
    (hi : IntegrableOn (fun r ↦ ‖b r‖ ^ 2) s) : m = 0 := by
  have hc : IntegrableOn (fun _ : ℝ ↦ m ^ 2) s :=
    hi.mono' continuous_const.aestronglyMeasurable
      (ae_restrict_of_forall_mem hsm fun r hr ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg m)]
        exact pow_le_pow_left₀ hm (hle r hr) 2)
  rw [integrableOn_const_iff, hs] at hc
  simpa [hm] using hc

/-- **A square integrable solution that cannot decay at `+∞` vanishes.** If `b' = μ b` on `ℝ` with
`μ` continuous and `μ ≥ 0` on `[s₀, ∞)`, and `‖b‖²` is integrable on `(s₀, ∞)`, then `b = 0`. -/
theorem eq_zero_of_hasDerivAt_of_integrableOn_Ioi (hμ : Continuous μ)
    (hb : ∀ s, HasDerivAt b (μ s * b s) s) {s₀ : ℝ} (hμ₀ : ∀ s, s₀ ≤ s → 0 ≤ μ s)
    (hi : IntegrableOn (fun s ↦ ‖b s‖ ^ 2) (Ioi s₀)) : b = 0 := by
  have hb₀ : ‖b s₀‖ = 0 := by
    refine eq_zero_of_le_norm_of_integrableOn measurableSet_Ioi (by simp) (norm_nonneg _)
      (fun r hr ↦ ?_) hi
    rw [norm_eq_mul_exp_integral_of_hasDerivAt hμ hb s₀ r]
    refine le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp ?_)
    exact intervalIntegral.integral_nonneg (le_of_lt hr) fun x hx ↦ hμ₀ x hx.1
  exact eq_zero_of_hasDerivAt_of_eq_zero hμ hb hb₀

/-- **A bounded solution that must grow at `-∞` vanishes.** If `b' = μ b` on `ℝ` with `μ`
continuous and `μ ≤ -δ < 0` on `(-∞, s₀]`, and `b` is bounded on `(-∞, s₀]`, then `b = 0`: going
left from `s₀`, the size of `b` grows like `e^{δ (s₀ - s)}`. -/
theorem eq_zero_of_hasDerivAt_of_bounded_Iic (hμ : Continuous μ)
    (hb : ∀ s, HasDerivAt b (μ s * b s) s) {s₀ δ : ℝ} (hδ : 0 < δ) (hμ₀ : ∀ s ≤ s₀, μ s ≤ -δ)
    {C : ℝ} (hC : ∀ s ≤ s₀, ‖b s‖ ≤ C) : b = 0 := by
  -- For `s ≤ s₀`, `‖b s₀‖ ≤ C e^{-δ (s₀ - s)}`.
  have hle (s : ℝ) (hs : s ≤ s₀) : ‖b s₀‖ ≤ C * Real.exp (-δ * (s₀ - s)) := by
    rw [norm_eq_mul_exp_integral_of_hasDerivAt hμ hb s s₀]
    have hint : ∫ r in s..s₀, μ r ≤ -δ * (s₀ - s) := by
      have := intervalIntegral.integral_mono_on hs (hμ.intervalIntegrable s s₀)
        (intervalIntegrable_const (μ := volume) (c := -δ)) fun x hx ↦ hμ₀ x hx.2
      simpa [mul_comm] using this
    exact mul_le_mul (hC s hs) (Real.exp_le_exp.2 hint) (Real.exp_nonneg _)
      ((norm_nonneg _).trans (hC s hs))
  have hlim : Tendsto (fun s ↦ C * Real.exp (-δ * (s₀ - s))) atBot (𝓝 (C * 0)) := by
    refine tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ?_)
    refine tendsto_atBot_mono (fun s ↦ ?_) (tendsto_atBot_add_const_left atBot (-δ * s₀)
      ((tendsto_id.const_mul_atBot hδ)))
    exact le_of_eq (by simp only [id]; ring)
  have hb₀ : ‖b s₀‖ ≤ 0 := by
    rw [← mul_zero C]
    exact ge_of_tendsto hlim (eventually_atBot.2 ⟨s₀, hle⟩)
  exact eq_zero_of_hasDerivAt_of_eq_zero hμ hb (le_antisymm hb₀ (norm_nonneg _))


end TauCeti
