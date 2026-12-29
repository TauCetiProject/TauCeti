/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Integral.Exp.AddMul

/-!
# Entropy of an exponential from norms of nearby exponents

The entropy of `exp u` is the derivative at `s = 0` of `(∫ exp ((1 + s) u)) ^ (1 / (1 + s))`, the
norm of `exp u` with exponent `1 + s`. If this norm is at most `∫ exp (u + s v)` for small `s > 0`,
then, both sides being equal at `s = 0`, comparing derivatives gives

`Ent(exp u) ≤ ∫ v exp u`

(`MeasureTheory.Measure.entropy_exp_le_of_frequently_rpow_le`). This is how a family of integral
inequalities of Prékopa–Leindler or hypercontractive type yields a logarithmic Sobolev inequality.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}

/-- The entropy of an exponential: `Ent(exp u) = ∫ u exp u - (∫ exp u) log (∫ exp u)`. -/
theorem entropy_exp (μ : Measure α) (u : α → ℝ) :
    entropy μ (fun x ↦ Real.exp (u x)) =
      ∫ x, u x * Real.exp (u x) ∂μ -
        (∫ x, Real.exp (u x) ∂μ) * Real.log (∫ x, Real.exp (u x) ∂μ) := by
  simp only [entropy_def, Real.log_exp, mul_comm (Real.exp _)]

/-- If `(∫ exp (u + s u)) ^ (1 / (1 + s)) ≤ ∫ exp (u + s v)` for arbitrarily small `s > 0`, then
`Ent(exp u) ≤ ∫ v exp u`. The integrability hypotheses hold for instance when `μ` is finite and
`u` and `v` are bounded and measurable. -/
theorem entropy_exp_le_of_frequently_rpow_le
    (hu : ∀ᶠ s in 𝓝 (0 : ℝ), Integrable (fun x ↦ Real.exp (u x + s * u x)) μ)
    (hv : ∀ᶠ s in 𝓝 (0 : ℝ), Integrable (fun x ↦ Real.exp (u x + s * v x)) μ)
    (h : ∃ᶠ s in 𝓝[>] (0 : ℝ), (∫ x, Real.exp (u x + s * u x) ∂μ) ^ (1 + s)⁻¹ ≤
      ∫ x, Real.exp (u x + s * v x) ∂μ) :
    entropy μ (fun x ↦ Real.exp (u x)) ≤ ∫ x, v x * Real.exp (u x) ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  have hpos : 0 < ∫ x, Real.exp (u x) ∂μ :=
    integral_exp_pos (by simpa using hu.self_of_nhds)
  -- Take logarithms: `Φ s = (1 + s) log ∫ exp (u + s v) - log ∫ exp (u + s u)` vanishes at `0`.
  have hdu := (TauCeti.hasDerivAt_integral_exp_add_mul hu).log (by simpa using hpos.ne')
  have hdv := (TauCeti.hasDerivAt_integral_exp_add_mul hv).log (by simpa using hpos.ne')
  have hd := ((((hasDerivAt_id (0 : ℝ)).const_add 1).fun_mul hdv).fun_sub hdu).hasDerivWithinAt
    (s := Ioi 0)
  simp only [id, zero_mul, add_zero, one_mul] at hd
  -- `Φ` is nonnegative for arbitrarily small `s > 0`, so its derivative at `0` is nonnegative.
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd
  have hnonneg := ge_of_tendsto_of_frequently hslope (b := 0) <|
    (h.and_eventually (eventually_mem_nhdsWithin.and
      (hu.filter_mono nhdsWithin_le_nhds))).mono fun s ⟨hs, hs₀, hus⟩ ↦ by
    have hs₀ : 0 < s := hs₀
    have hupos := integral_exp_pos hus
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hupos _) hs
    rw [Real.log_rpow hupos, inv_mul_le_iff₀ (by positivity)] at hlog
    simp only [slope_def_field, zero_mul, add_zero, one_mul, sub_self, sub_zero]
    exact div_nonneg (sub_nonneg.2 hlog) hs₀.le
  rw [entropy_exp]
  field_simp at hnonneg
  linarith

end MeasureTheory.Measure
