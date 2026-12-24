/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Solutions of `b' = μ b` that do not decay vanish

A solution of the scalar linear equation `b' = μ(s) b` on `ℝ`, with values in a real normed space
and a continuous real coefficient `μ`, is `b(s) = exp (∫_{s₀}^s μ) b(s₀)`
(`TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul`). So its size is
`‖b(s)‖ = ‖b(s₀)‖ exp ∫_{s₀}^s μ` (`TauCeti.norm_eq_mul_exp_integral_of_hasDerivAt`), it vanishes
everywhere as soon as it vanishes at one point (`TauCeti.eq_zero_of_hasDerivAt_of_eq_zero`), and its
size is monotone on every interval where `μ` has a sign. This file records two consequences, the
decay alternatives that decide the kernels of the operators `d/ds - μ(s)` on half-lines:

* if `μ ≥ 0` on `[s₀, ∞)`, then `‖b‖` cannot decrease there, so a solution with `‖b‖²` integrable
  on `(s₀, ∞)` vanishes (`TauCeti.eq_zero_of_hasDerivAt_of_integrableOn_Ioi`);
* if `μ ≤ -δ < 0` on `(-∞, s₀]`, then `‖b‖` grows like `e^{δ (s₀ - s)}` going left, so a solution
  bounded on `(-∞, s₀]` vanishes (`TauCeti.eq_zero_of_hasDerivAt_of_bounded_Iic`).

In particular a square integrable solution on `ℝ` vanishes when `μ` has a positive limit at `∞`
(`TauCeti.eq_zero_of_hasDerivAt_of_memLp_of_tendsto_atTop`) or a negative limit at `-∞`
(`TauCeti.eq_zero_of_hasDerivAt_of_memLp_of_tendsto_atBot`).

These are the one-dimensional statements behind the vanishing of the Fourier modes of solutions of
`∂s f + i ∂t f = ν(s) f` on the cylinder, in
`TauCeti.Analysis.Complex.CauchyRiemann.CylinderModes`.
-/

public section

open MeasureTheory Set Filter Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {b : ℝ → V} {μ : ℝ → ℝ}

/-- The size of a solution of `b' = μ b` is `‖b(s)‖ = ‖b(s₀)‖ exp ∫_{s₀}^s μ`, by the
integrating factor (`TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul`). -/
theorem norm_eq_mul_exp_integral_of_hasDerivAt (hμ : Continuous μ)
    (hb : ∀ s, HasDerivAt b (μ s • b s) s) (s₀ s : ℝ) :
    ‖b s‖ = ‖b s₀‖ * Real.exp (∫ r in s₀..s, μ r) := by
  rw [eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_univ hμ.continuousOn
    (fun u _ ↦ (hb u).hasDerivWithinAt) (mem_univ s₀) (mem_univ s), norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]

/-- A solution of `b' = μ b` vanishing at one point vanishes everywhere. -/
theorem eq_zero_of_hasDerivAt_of_eq_zero (hμ : Continuous μ)
    (hb : ∀ s, HasDerivAt b (μ s • b s) s) {s₀ : ℝ} (h₀ : b s₀ = 0) : b = 0 := by
  funext s
  rw [Pi.zero_apply, ← norm_eq_zero, norm_eq_mul_exp_integral_of_hasDerivAt hμ hb s₀ s, h₀,
    norm_zero, zero_mul]

/-- **A square integrable solution that cannot decay at `+∞` vanishes.** If `b' = μ b` on `ℝ` with
`μ` continuous and `μ ≥ 0` on `[s₀, ∞)`, and `‖b‖²` is integrable on `(s₀, ∞)`, then `b = 0`. -/
theorem eq_zero_of_hasDerivAt_of_integrableOn_Ioi (hμ : Continuous μ)
    (hb : ∀ s, HasDerivAt b (μ s • b s) s) {s₀ : ℝ} (hμ₀ : ∀ s, s₀ ≤ s → 0 ≤ μ s)
    (hi : IntegrableOn (fun s ↦ ‖b s‖ ^ 2) (Ioi s₀)) : b = 0 := by
  refine eq_zero_of_hasDerivAt_of_eq_zero hμ hb (s₀ := s₀) (by_contra fun hne ↦ ?_)
  -- `‖b‖² ≥ ‖b s₀‖² > 0` on `(s₀, ∞)`, which has infinite measure.
  have hsub : Ioi s₀ ⊆ {r | ‖b s₀‖ ^ 2 ≤ ‖‖b r‖ ^ 2‖} := fun r hr ↦ by
    rw [mem_ofPred_eq, Real.norm_of_nonneg (sq_nonneg _),
      norm_eq_mul_exp_integral_of_hasDerivAt hμ hb s₀ r]
    refine pow_le_pow_left₀ (norm_nonneg _)
      (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp ?_)) 2
    exact intervalIntegral.integral_nonneg (le_of_lt hr) fun x hx ↦ hμ₀ x hx.1
  have hlt := (Measure.le_restrict_apply _ _).trans_lt
    (Integrable.measure_norm_ge_lt_top hi (pow_pos (norm_pos_iff.2 hne) 2))
  rw [inter_eq_right.2 hsub, Real.volume_Ioi] at hlt
  exact hlt.ne rfl

/-- **A bounded solution that must grow at `-∞` vanishes.** If `b' = μ b` on `ℝ` with `μ`
continuous and `μ ≤ -δ < 0` on `(-∞, s₀]`, and `b` is bounded on `(-∞, s₀]`, then `b = 0`: going
left from `s₀`, the size of `b` grows like `e^{δ (s₀ - s)}`. -/
theorem eq_zero_of_hasDerivAt_of_bounded_Iic (hμ : Continuous μ)
    (hb : ∀ s, HasDerivAt b (μ s • b s) s) {s₀ δ : ℝ} (hδ : 0 < δ) (hμ₀ : ∀ s ≤ s₀, μ s ≤ -δ)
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
  exact eq_zero_of_hasDerivAt_of_eq_zero hμ hb (norm_le_zero_iff.1 hb₀)

/-- A square integrable solution of `b' = μ b` on `ℝ` vanishes if `μ` has a positive limit at
`∞`. -/
theorem eq_zero_of_hasDerivAt_of_memLp_of_tendsto_atTop (hμ : Continuous μ)
    (hb : ∀ s, HasDerivAt b (μ s • b s) s) (hb2 : MemLp b 2) {a : ℝ} (ha : 0 < a)
    (hlim : Tendsto μ atTop (𝓝 a)) : b = 0 := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds ha))
  exact eq_zero_of_hasDerivAt_of_integrableOn_Ioi hμ hb (fun s hs ↦ (hT s hs).le)
    (hb2.integrable_norm_pow two_ne_zero).integrableOn

/-- A square integrable solution of `b' = μ b` on `ℝ` vanishes if `μ` has a negative limit at
`-∞`. -/
theorem eq_zero_of_hasDerivAt_of_memLp_of_tendsto_atBot (hμ : Continuous μ)
    (hb : ∀ s, HasDerivAt b (μ s • b s) s) (hb2 : MemLp b 2) {a : ℝ} (ha : a < 0)
    (hlim : Tendsto μ atBot (𝓝 a)) : b = 0 := by
  -- Reflect time: `s ↦ b (-s)` solves the equation with coefficient `-μ (-s)`.
  have h : (fun s ↦ b (-s)) = 0 :=
    eq_zero_of_hasDerivAt_of_memLp_of_tendsto_atTop (μ := fun s ↦ -μ (-s)) (by fun_prop)
      (fun s ↦ by simpa [Function.comp_def] using (hb (-s)).scomp s (hasDerivAt_neg s))
      (hb2.comp_measurePreserving (Measure.measurePreserving_neg _)) (neg_pos.2 ha)
      (hlim.comp tendsto_neg_atTop_atBot).neg
  funext s
  simpa using congrFun h (-s)

end TauCeti
