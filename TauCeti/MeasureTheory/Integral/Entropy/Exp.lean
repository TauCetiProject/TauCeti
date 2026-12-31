/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Integral.Exp.AddMul

/-!
# Entropy of an exponential

The entropy of `exp (t X)` is `t E[X exp (t X)] - M log M`, where `M = E exp (t X)` is the moment
generating function of `X` (`TauCeti.entropy_exp_mul_eq`).

The entropy of `exp u` is also the derivative at `s = 0` of
`(∫ exp ((1 + s) u)) ^ (1 / (1 + s))`, the norm of `exp u` with exponent `1 + s`. If this norm is at
most `∫ exp (u + s v)` for small `s > 0`, then, both sides being equal at `s = 0`, comparing
derivatives gives

`Ent(exp u) ≤ ∫ v exp u`

(`MeasureTheory.Measure.entropy_exp_le_of_frequently_rpow_le`). This is how a family of integral
inequalities of Prékopa–Leindler or hypercontractive type yields a logarithmic Sobolev inequality.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- The entropy of `exp (t X)` in terms of the moment generating function `M = E exp (t X)`:
`Ent(exp (t X)) = t E[X exp (t X)] - M log M`. No integrability is needed, since both sides use
the same Bochner integrals. -/
theorem entropy_exp_mul_eq (t : ℝ) :
    μ.entropy (fun ω ↦ Real.exp (t * X ω)) =
      t * ∫ ω, X ω * Real.exp (t * X ω) ∂μ - mgf X μ t * Real.log (mgf X μ t) := by
  have h : (fun ω ↦ Real.exp (t * X ω) * Real.log (Real.exp (t * X ω))) =
      fun ω ↦ t * (X ω * Real.exp (t * X ω)) := by
    ext ω
    rw [Real.log_exp]
    ring
  rw [Measure.entropy_def, h, integral_const_mul, mgf]

end TauCeti

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}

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
  have hent : entropy μ (fun x ↦ Real.exp (u x)) = ∫ x, u x * Real.exp (u x) ∂μ -
      (∫ x, Real.exp (u x) ∂μ) * Real.log (∫ x, Real.exp (u x) ∂μ) := by
    simpa only [one_mul, ProbabilityTheory.mgf] using
      TauCeti.entropy_exp_mul_eq (μ := μ) (X := u) 1
  rw [hent]
  field_simp at hnonneg
  linarith

end MeasureTheory.Measure
