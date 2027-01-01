/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import TauCeti.Analysis.Complex.UnitDisc.DilationContraction
import TauCeti.MeasureTheory.Function.Lp.TendstoExponentTop

/-!
# Holomorphic functions of one uniform phase

Integrals against the uniform phase law `TauCeti.Probability.phaseLaw` are averages over the
complex unit circle (`TauCeti.Probability.integral_phaseLaw_eq_circleAverage`). Estimates for
holomorphic functions on the unit disc therefore become moment estimates for functions of a uniform
phase `z`. If `f` is holomorphic on the open disc and continuous on its closure and `k ‖c‖ ^ 2 ≤ 1`
for a natural number `k ≥ 1`, then

`‖f (c z)‖_{L^(k p)} ≤ ‖f z‖_{Lᵖ}`

for every exponent `p`, including `p < 1` and `p = ∞` (`DiffContOnCl.eLpNorm_comp_mul_phaseLaw_le`).
Applied to `f z = x + z • y` this is an affine moment estimate, which tensorizes to random sums with
independent phases.

## Main results

* `DiffContOnCl.eLpNorm_comp_mul_phaseLaw_le`: contractive dilations for integer ratios of the
  exponents.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public section

open MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

/-- **Contractive dilations of holomorphic functions of a uniform phase.** Let `f` be holomorphic
on the open unit disc and continuous on its closure, with values in a complex normed space, let
`k ≥ 1` be a natural number and `k ‖c‖ ^ 2 ≤ 1`. For a uniform phase `z` and every exponent `p`,
the `L^(k p)` norm of `f (c z)` is at most the `Lᵖ` norm of `f z`. -/
theorem _root_.DiffContOnCl.eLpNorm_comp_mul_phaseLaw_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (hf : DiffContOnCl ℂ f (ball 0 1))
    {k : ℕ} (hk : k ≠ 0) {c : ℂ} (hc : k * ‖c‖ ^ 2 ≤ 1) (p : ℝ≥0∞) :
    eLpNorm (fun z ↦ f (c * z)) (k * p) phaseLaw ≤ eLpNorm f p phaseLaw := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have hc1 : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c]
  have hfc := hf.continuousOn_ball
  have hLp := (hfc.mono sphere_subset_closedBall).memLp_phaseLaw
  have hLpc := ContinuousOn.memLp_phaseLaw (f := fun z ↦ f (c * z))
    (hfc.comp (by fun_prop) fun _ hz ↦
      balanced_closedBall_zero.smul_mem hc1 (sphere_subset_closedBall hz))
  -- The estimate at positive finite exponents is the comparison of circle averages.
  have hmain (r : ℝ≥0) (hr : 0 < r) :
      eLpNorm (fun z ↦ f (c * z)) (k * r) phaseLaw ≤ eLpNorm f r phaseLaw := by
    have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
    have hA : 0 ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ (r : ℝ)) 0 1 :=
      Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ by positivity
    rw [(hLpc _).eLpNorm_eq_integral_rpow_norm (by simp [hk, hr0])
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) ENNReal.coe_ne_top),
      (hLp _).eLpNorm_eq_integral_rpow_norm hr0 ENNReal.coe_ne_top,
      integral_phaseLaw_eq_circleAverage, integral_phaseLaw_eq_circleAverage]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ (Real.circleAverage (fun z ↦ ‖f z‖ ^ (r : ℝ)) 0 1 ^ k) ^ ((k : ℝ) * r)⁻¹ := by
          gcongr
          · exact Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ by positivity
          · exact hf.circleAverage_norm_comp_mul_rpow_le_pow (by exact_mod_cast hr) hc
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA, mul_inv,
            mul_inv_cancel_left₀ (by positivity)]
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [mul_zero, eLpNorm_exponent_zero (hLpc 0).aestronglyMeasurable]
    exact zero_le
  induction p with
  | top =>
    rw [ENNReal.mul_top (by exact_mod_cast hk)]
    have htop : Tendsto (fun r : ℝ≥0 ↦ (k : ℝ≥0) * r) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    refine le_of_tendsto_of_tendsto (tendsto_eLpNorm_atTop.comp htop) tendsto_eLpNorm_atTop
      ((eventually_gt_atTop 0).mono fun r hr ↦ ?_)
    simpa using hmain r hr
  | coe r => exact hmain r (by simpa [pos_iff_ne_zero] using hp0)

end TauCeti.Probability
