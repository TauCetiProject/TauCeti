/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.ODE.Adaptive.Reliability
public import TauCeti.Analysis.ODE.RungeKutta.Embedded
import TauCeti.Analysis.Calculus.SecondOrderExpansion

/-!
# Asymptotic exactness of embedded error indicators

An embedded pair estimates the local error `eL` of its lower output by the difference `Δ` of the two
outputs. This file shows that the estimate is asymptotically exact, `‖Δ‖ / ‖eL‖ → 1` as the step
size tends to `0`, if the scaled error `c • eL` has a nonzero limit and the scaled error `c • eH` of
the higher output tends to `0` (`TauCeti.embedded_asymptotically_exact`). For a pair of orders
`p < pH` the factor `c` is `(h ^ (p + 1))⁻¹`.

For the Heun–Euler pair these limits are proved here for a solution `y` of `y' = f(t, y)`: if `y'`
has the derivative `v` at `t`, then the error of Euler's step divided by `h²` tends to `v / 2`
(`TauCeti.tendsto_inv_sq_smul_sub_heunEulerPair_lowOutput`), and that of Heun's step to `0`,
if `f` is Lipschitz in the state near the initial point
(`TauCeti.tendsto_inv_sq_smul_sub_heunEulerPair_highOutput`). So the indicator is asymptotically
exact wherever `v ≠ 0` (`TauCeti.heunEulerPair_asymptotically_exact`).

The conclusion concerns the limit of small steps and the lower output. A single step gives no such
guarantee: for `y' = t (1 - t)`, `y 0 = 0` and the step size `1` the indicator is `0`, and the error
is `1 / 6`. Where `v = 0`, the quotient need not tend to `1`: for the same equation at `t = 1 / 2`
it is `3 / 2` for every step size. Both are proved in
`TauCeti.Examples.Analysis.ODE.Adaptive.AsymptoticExactness`.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford (2022), Section 5, for error control by embedded pairs.
-/

public section

open Asymptotics Filter Set Topology
open scoped NNReal

namespace TauCeti

section Abstract

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι}
  {endpoint low high : ι → E}

/-- **Asymptotic exactness of the embedded indicator.** Along a filter `l`, for instance for step
sizes tending to `0`, let the scaled local error `c • (endpoint - low)` of the lower output converge
to `v ≠ 0`, and let the scaled local error `c • (endpoint - high)` of the higher output converge to
`0`. Then the quotient of the norm of the indicator and the norm of the lower local error converges
to `1`. For an embedded pair whose lower output has order `p`, `c` is `(h ^ (p + 1))⁻¹`. -/
theorem embedded_asymptotically_exact {c : ι → ℝ} {v : E} (hv : v ≠ 0)
    (hlow : Tendsto (fun i ↦ c i • (endpoint i - low i)) l (𝓝 v))
    (hhigh : Tendsto (fun i ↦ c i • (endpoint i - high i)) l (𝓝 0)) :
    Tendsto (fun i ↦ ‖embeddedIndicator (low i) (high i)‖ / ‖endpoint i - low i‖) l (𝓝 1) := by
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h := (hlow.sub hhigh).norm.div hlow.norm hv'
  rw [sub_zero, div_self hv'] at h
  -- The scaling factor cancels, since it is eventually nonzero.
  refine h.congr' ?_
  filter_upwards [hlow.eventually_ne hv] with i hi
  have hc : ‖c i‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 ↦ hi (by rw [h0, zero_smul])
  rw [Pi.div_apply, ← smul_sub, sub_sub_sub_cancel_left, norm_smul, norm_smul,
    mul_div_mul_left _ _ hc, embeddedIndicator_def]

end Abstract

section HeunEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {y : ℝ → E}
  {t b : ℝ} {v : E}

private theorem tendsto_const_add_nhdsGT_zero (htb : t < b) :
    Tendsto (fun h ↦ t + h) (𝓝[>] 0) (𝓝[Icc t b] t) := by
  refine tendsto_nhdsWithin_iff.2
    ⟨(Continuous.tendsto' (by fun_prop) 0 t (add_zero t)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 htb)] with h hh
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

/-- The first order expansion of the derivative of a solution. -/
private theorem isLittleO_field (htb : t < b)
    (hv : HasDerivWithinAt (fun r ↦ f r (y r)) v (Icc t b) t) :
    (fun h ↦ f (t + h) (y (t + h)) - f t (y t) - h • v) =o[𝓝[>] 0] fun h : ℝ ↦ h := by
  simpa [Function.comp_def] using
    (hasDerivWithinAt_iff_isLittleO.1 hv).comp_tendsto (tendsto_const_add_nhdsGT_zero htb)

/-- The second order Taylor expansion of a solution whose derivative is differentiable at `t`. -/
private theorem isLittleO_solution (htb : t < b) (hy : IsIntegralCurveOn y f (Icc t b))
    (hv : HasDerivWithinAt (fun r ↦ f r (y r)) v (Icc t b) t) :
    (fun h ↦ y (t + h) - (y t + h • f t (y t)) - (h ^ 2 / 2) • v)
      =o[𝓝[>] 0] fun h : ℝ ↦ h ^ 2 := by
  refine (((convex_Icc t b).isLittleO_sub_taylor_two (left_mem_Icc.2 htb.le) hy hv).comp_tendsto
    (tendsto_const_add_nhdsGT_zero htb)).congr (fun h ↦ ?_) fun h ↦ ?_
  · simp only [Function.comp_apply, add_sub_cancel_left]
    module
  · simp

/-- **The leading error of Euler's step.** Let `y` solve `y' = f(t, y)` on `[t, b]`, and let `y'`
have the derivative `v` at `t` within `[t, b]`. Then the local error of the lower output of the
Heun–Euler pair, divided by the square of the step size, tends to `v / 2`. -/
theorem tendsto_inv_sq_smul_sub_heunEulerPair_lowOutput (htb : t < b)
    (hy : IsIntegralCurveOn y f (Icc t b))
    (hv : HasDerivWithinAt (fun r ↦ f r (y r)) v (Icc t b) t) :
    Tendsto (fun h : ℝ ↦ (h ^ 2)⁻¹ • (y (t + h) - heunEulerPair.lowOutput f t (y t) h)) (𝓝[>] 0)
      (𝓝 ((2 : ℝ)⁻¹ • v)) := by
  have h := (isLittleO_solution htb hy hv).tendsto_inv_smul_nhds_zero.add_const ((2 : ℝ)⁻¹ • v)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [heunEulerPair_lowOutput, smul_sub _ _ ((h ^ 2 / 2) • v), smul_smul, div_eq_mul_inv,
    inv_mul_cancel_left₀ (by positivity), sub_add_cancel]

/-- **Heun's step has a smaller error.** Let `y` solve `y' = f(t, y)` on `[t, b]`, let `y'` have a
derivative at `t` within `[t, b]`, and let `f r` be `L`-Lipschitz on a neighbourhood `s` of `y t`
for the times `r` shortly after `t`. Then the local error of the higher output of the
Heun–Euler pair, divided by the square of the step size, tends to `0`. -/
theorem tendsto_inv_sq_smul_sub_heunEulerPair_highOutput {L : ℝ≥0} {s : Set E} (htb : t < b)
    (hy : IsIntegralCurveOn y f (Icc t b))
    (hv : HasDerivWithinAt (fun r ↦ f r (y r)) v (Icc t b) t)
    (hs : s ∈ 𝓝 (y t)) (hf : ∀ᶠ r in 𝓝[>] t, LipschitzOnWith L (f r) s) :
    Tendsto (fun h : ℝ ↦ (h ^ 2)⁻¹ • (y (t + h) - heunEulerPair.highOutput f t (y t) h)) (𝓝[>] 0)
      (𝓝 0) := by
  have hsol := isLittleO_solution htb hy hv
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  -- Euler's predictor differs from the solution by `O(h ^ 2)`, so the field there by `O(h ^ 2)`.
  have hpred : (fun h ↦ y (t + h) - (y t + h • f t (y t))) =O[𝓝[>] 0] fun h : ℝ ↦ h ^ 2 := by
    have hv2 : (fun h : ℝ ↦ (h ^ 2 / 2) • v) =O[𝓝[>] 0] fun h : ℝ ↦ h ^ 2 :=
      IsBigO.of_bound (‖v‖ / 2) (.of_forall fun h ↦ by
        rw [norm_smul, norm_div, Real.norm_two]
        exact le_of_eq (by ring))
    simpa using hsol.isBigO.add hv2
  have hfield : (fun h ↦ f (t + h) (y (t + h)) - f (t + h) (y t + h • f t (y t)))
      =O[𝓝[>] 0] fun h : ℝ ↦ h ^ 2 := by
    refine IsBigO.trans (IsBigO.of_bound L ?_) hpred
    have hshift : Tendsto (fun h ↦ t + h) (𝓝[>] 0) (𝓝[>] t) :=
      tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 t (add_zero t)).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦
          lt_add_of_pos_right t hh⟩
    have hsol' : Tendsto (fun h ↦ y (t + h)) (𝓝[>] 0) (𝓝 (y t)) :=
      (hy t (left_mem_Icc.2 htb.le)).continuousWithinAt.tendsto.comp
        (tendsto_const_add_nhdsGT_zero htb)
    have hpred' : Tendsto (fun h : ℝ ↦ y t + h • f t (y t)) (𝓝[>] 0) (𝓝 (y t)) :=
      (Continuous.tendsto' (by fun_prop) 0 (y t) (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [hshift.eventually hf, hsol'.eventually_mem hs, hpred'.eventually_mem hs]
      with h hL h₁ h₂
    exact hL.norm_sub_le h₁ h₂
  have hhalf : (fun h : ℝ ↦ h / 2) =O[𝓝[>] 0] fun h : ℝ ↦ h := by
    simpa only [div_eq_inv_mul] using isBigO_const_mul_self (2 : ℝ)⁻¹ (fun h : ℝ ↦ h) (𝓝[>] 0)
  have h₁ : (fun h ↦ (h / 2) • (f (t + h) (y (t + h)) - f t (y t) - h • v))
      =o[𝓝[>] 0] fun h : ℝ ↦ h ^ 2 := by
    simpa only [smul_eq_mul, ← sq] using hhalf.smul_isLittleO (isLittleO_field htb hv)
  have h₂ : (fun h ↦ (h / 2) • (f (t + h) (y (t + h)) - f (t + h) (y t + h • f t (y t))))
      =o[𝓝[>] 0] fun h : ℝ ↦ h ^ 2 := by
    have := ((isLittleO_one_iff ℝ).2 hid)
    simpa only [smul_eq_mul, one_mul] using (hhalf.trans_isLittleO this).smul_isBigO hfield
  refine ((hsol.sub h₁).add h₂).tendsto_inv_smul_nhds_zero.congr fun h ↦ ?_
  congr 1
  rw [EmbeddedPair.highOutput_eq, heunEulerPair_supplier, ButcherTableau.heun_increment]
  module

/-- **The Heun–Euler indicator is asymptotically exact.** Let `y` solve `y' = f(t, y)` on `[t, b]`,
let `f r` be `L`-Lipschitz on a neighbourhood `s` of `y t` for the times `r` shortly after `t`, and
let `y'` have the derivative `v ≠ 0` at `t` within `[t, b]`. Then the norm of the difference of the
two outputs, divided by the norm of the local error of Euler's step, tends to `1` as the step size
tends to `0`. -/
theorem heunEulerPair_asymptotically_exact {L : ℝ≥0} {s : Set E} (htb : t < b)
    (hy : IsIntegralCurveOn y f (Icc t b))
    (hv : HasDerivWithinAt (fun r ↦ f r (y r)) v (Icc t b) t) (hv0 : v ≠ 0)
    (hs : s ∈ 𝓝 (y t)) (hf : ∀ᶠ r in 𝓝[>] t, LipschitzOnWith L (f r) s) :
    Tendsto (fun h ↦ ‖embeddedIndicator (heunEulerPair.lowOutput f t (y t) h)
        (heunEulerPair.highOutput f t (y t) h)‖ / ‖y (t + h) - heunEulerPair.lowOutput f t (y t) h‖)
      (𝓝[>] 0) (𝓝 1) :=
  embedded_asymptotically_exact (smul_ne_zero (by norm_num) hv0)
    (tendsto_inv_sq_smul_sub_heunEulerPair_lowOutput htb hy hv)
    (tendsto_inv_sq_smul_sub_heunEulerPair_highOutput htb hy hv hs hf)

end HeunEuler

end TauCeti
