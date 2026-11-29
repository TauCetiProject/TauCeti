/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Limits of the logarithm

The logarithmic scale of a fixed nonzero numerator divided by a variable approaching zero
tends to infinity. This supplies the diverging scale in logarithmic cutoff estimates. Conversely, if
`f : ℝ → ℝ` is differentiable at `0`, then `(f x - f 0) * Real.log x → 0` as `x → 0⁺`, and
similarly on `ℂ`: if `g : ℂ → ℂ` satisfies `g z = O(z)` as `z → 0` (in particular `f z - f 0`
when `f : ℂ → ℂ` is differentiable at `0`), then `g z * Complex.log z → 0` as `z → 0`.

## Main results

* `Real.tendsto_log_div_nhdsNE_zero`: for `δ ≠ 0`, `log (δ / ε) → ∞` as `ε → 0`, `ε ≠ 0`.
* `Real.tendsto_sub_mul_log_nhdsGT_zero`: if `f` is differentiable at `0`, then
  `(f x - f 0) * log x → 0` as `x → 0⁺`.
* `Complex.tendsto_mul_log_zero_of_isBigO`: if `g =O[𝓝 0] id`, then
  `g z * Complex.log z → 0` as `z → 0`.
* `Complex.tendsto_sub_mul_log_zero`: if `f` is differentiable at `0`, then
  `(f z - f 0) * Complex.log z → 0` as `z → 0`.

Adapted from Giada Franz’s formalization in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory),
`ForTauCeti/Geometry/Manifold/Riemannian/Surface/LogCutoff/Tendsto.lean`.
-/

public section

open Filter Set Topology

namespace Real

/-- For fixed `δ ≠ 0`, the scale `log (δ / ε)` tends to infinity as `ε → 0`
through nonzero values. -/
theorem tendsto_log_div_nhdsNE_zero {δ : ℝ} (hδ : δ ≠ 0) :
    Tendsto (fun ε ↦ Real.log (δ / ε)) (𝓝[≠] 0) atTop := by
  have h := tendsto_atTop_add_const_left _ (Real.log δ)
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp_apply, Real.log_div hδ hε]
  ring

/-- If `f : ℝ → ℝ` is differentiable at `0`, then `(f x - f 0) * log x → 0` as `x → 0⁺`. -/
theorem tendsto_sub_mul_log_nhdsGT_zero {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) :
    Tendsto (fun x : ℝ ↦ (f x - f 0) * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have hmul := (((hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).mono_left
      (nhdsWithin_mono 0 fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ hx.ne')).congr
      (f₂ := fun x : ℝ ↦ (f x - f 0) / x) fun _ ↦ by simp [slope_def_field]).mul
    (by simpa using (Real.continuous_mul_log.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto :
      Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0))
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  field_simp [hx.ne']

end Real

namespace Complex

/-- If `g : ℂ → ℂ` satisfies `g z = O(z)` as `z → 0`, then `g z * Complex.log z → 0` as
`z → 0`. -/
theorem tendsto_mul_log_zero_of_isBigO {g : ℂ → ℂ} (hg : g =O[𝓝 0] id) :
    Tendsto (fun z : ℂ ↦ g z * Complex.log z) (𝓝 0) (𝓝 0) := by
  obtain ⟨C, hbound⟩ := hg.bound
  have h1 : Tendsto (fun z : ℂ ↦ ‖z‖ * |Real.log ‖z‖|) (𝓝 0) (𝓝 0) := by
    have h0 := (Real.continuous_mul_log.abs.tendsto 0).comp
      (by simpa using continuous_norm.tendsto (0 : ℂ) : Tendsto norm (𝓝 (0 : ℂ)) (𝓝 0))
    simpa [Function.comp_def, abs_mul, abs_norm] using h0
  have h2 : Tendsto (fun z : ℂ ↦ Real.pi * ‖z‖) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.pi)).mul (continuous_norm.tendsto (0 : ℂ))
  have hnorm : Tendsto (fun z : ℂ ↦ C * (‖z‖ * |Real.log ‖z‖| + Real.pi * ‖z‖)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (h1.add h2)
  refine squeeze_zero_norm' ?_ hnorm
  filter_upwards [hbound] with z hz
  rw [norm_mul]
  have hlog : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
    refine (Complex.norm_le_abs_re_add_abs_im (Complex.log z)).trans ?_
    rw [Complex.log_re, Complex.log_im]
    exact add_le_add_right (Complex.abs_arg_le_pi z) _
  calc
    ‖g z‖ * ‖Complex.log z‖
        ≤ (C * ‖z‖) * (|Real.log ‖z‖| + Real.pi) :=
      mul_le_mul hz hlog (norm_nonneg _) ((norm_nonneg _).trans hz)
    _ = C * (‖z‖ * |Real.log ‖z‖| + Real.pi * ‖z‖) := by ring

/-- If `f : ℂ → ℂ` is differentiable at `0`, then `(f z - f 0) * Complex.log z → 0` as
`z → 0`. -/
theorem tendsto_sub_mul_log_zero {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) :
    Tendsto (fun z : ℂ ↦ (f z - f 0) * Complex.log z) (𝓝 0) (𝓝 0) :=
  tendsto_mul_log_zero_of_isBigO (hf.isBigO_sub.congr_right fun _ ↦ sub_zero _)

end Complex
