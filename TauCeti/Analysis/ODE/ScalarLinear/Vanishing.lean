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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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

For a constant complex coefficient `c` with `re c ≠ 0`, a solution grows exponentially at one of
the two ends of `ℝ`, so a bounded continuous solution of `f' = c • f` on `ℝ` vanishes. Here only the
right derivative is needed (`TauCeti.eq_zero_of_hasDerivWithinAt_Ici_of_bounded`).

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

/-- **A bounded solution of `f' = c • f` with `re c ≠ 0` vanishes.** If `f : ℝ → E` is continuous
and bounded, and has right derivative `c • f t` at every `t`, where `re c ≠ 0`, then `f = 0`: the
function `exp (-t c) • f t` has right derivative zero, so it is constant, and
`‖f 0‖ = exp (-t re c) ‖f t‖` tends to zero as `t re c → ∞`. -/
theorem eq_zero_of_hasDerivWithinAt_Ici_of_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {c : ℂ} (hc : c.re ≠ 0) (hcont : Continuous f)
    (hf : ∀ t, HasDerivWithinAt f (c • f t) (Ici t) t) {C : ℝ} (hC : ∀ t, ‖f t‖ ≤ C) :
    f = 0 := by
  -- `t ↦ exp (-t c) • f t` has right derivative zero, so it is constant.
  set g : ℝ → E := fun t => Complex.exp (-(t : ℂ) * c) • f t with hg
  have hg' (t : ℝ) : HasDerivWithinAt g 0 (Ici t) t := by
    have hlin : HasDerivAt (fun s : ℝ => -(s : ℂ) * c) (-c) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.neg).mul_const c
    convert hlin.cexp.hasDerivWithinAt.smul (hf t) using 1
    rw [smul_smul, ← add_smul, mul_neg, mul_comm, add_neg_cancel, zero_smul]
  have hgc : Continuous g := by
    rw [hg]
    fun_prop
  have hle (a b : ℝ) (hab : a ≤ b) : g b = g a :=
    constant_of_has_deriv_right_zero hgc.continuousOn (fun s _ => hg' s) b ⟨hab, le_rfl⟩
  have hconst (t : ℝ) : g t = g 0 := by
    rcases le_total 0 t with ht | ht
    · exact hle 0 t ht
    · exact (hle t 0 ht).symm
  -- Hence `‖g 0‖ = exp (-t re c) ‖f t‖ ≤ C exp (-s)` with `t = s / re c`.
  have hbound (s : ℝ) : ‖g 0‖ ≤ C * Real.exp (-s) := by
    rw [← hconst (s / c.re), hg]
    simp only
    rw [norm_smul, Complex.norm_exp]
    have hre : (-((s / c.re : ℝ) : ℂ) * c).re = -s := by
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      field_simp
    rw [hre, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le
  have hlim : Tendsto (fun s : ℝ => C * Real.exp (-s)) atTop (𝓝 (C * 0)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at hlim
  have hg0 : g 0 = 0 := norm_le_zero_iff.mp (ge_of_tendsto' hlim hbound)
  funext t
  have ht := (hconst t).trans hg0
  rw [hg] at ht
  simpa [Complex.exp_ne_zero] using ht

end TauCeti
