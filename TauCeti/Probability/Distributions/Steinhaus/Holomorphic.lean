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
phase `z`. If `f` is holomorphic on the open disc and continuous on its closure, `p ≠ 0`, `‖c‖ ≤ 1`
and `q ‖c‖ ^ 2 ≤ p`, then

`‖f (c z)‖_{L^q} ≤ ‖f z‖_{Lᵖ}`

for all exponents `p, q ∈ [0, ∞]`, including those below `1`
(`DiffContOnCl.eLpNorm_comp_mul_phaseLaw_le`). Applied to `f z = x + z • y` this is an affine moment
estimate, which tensorizes to random sums with independent phases.

## Main results

* `DiffContOnCl.eLpNorm_comp_mul_phaseLaw_le`: contractive dilations of holomorphic functions.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public section

open MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}

/-- A dilation of a function that is continuous on the closed unit disc has all moments under a
uniform phase. -/
private theorem memLp_comp_mul_phaseLaw (hf : ContinuousOn f (closedBall 0 1)) {c : ℂ}
    (hc : ‖c‖ ≤ 1) (p : ℝ≥0∞) : MemLp (fun z ↦ f (c * z)) p phaseLaw :=
  ContinuousOn.memLp_phaseLaw (hf.comp (by fun_prop) fun _ hz ↦
    balanced_closedBall_zero.smul_mem hc (sphere_subset_closedBall hz)) p

variable [NormedSpace ℂ E]

/-- The estimate at positive finite exponents, which is the comparison of circle averages. -/
private theorem eLpNorm_comp_mul_phaseLaw_le_of_coe (hf : DiffContOnCl ℂ f (ball 0 1))
    {p q : ℝ≥0} (hp : p ≠ 0) (hq : q ≠ 0) {c : ℂ} (hc1 : ‖c‖ ≤ 1) (hc : q * ‖c‖ ^ 2 ≤ (p : ℝ)) :
    eLpNorm (fun z ↦ f (c * z)) q phaseLaw ≤ eLpNorm f p phaseLaw := by
  have hp0 : (0 : ℝ) < p := by positivity
  have hq0 : (0 : ℝ) < q := by positivity
  have hfc := hf.continuousOn_ball
  have hA : 0 ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ (p : ℝ)) 0 1 :=
    Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ by positivity
  rw [(memLp_comp_mul_phaseLaw hfc hc1 _).eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hq)
      ENNReal.coe_ne_top,
    ((hfc.mono sphere_subset_closedBall).memLp_phaseLaw _).eLpNorm_eq_integral_rpow_norm
      (by exact_mod_cast hp) ENNReal.coe_ne_top,
    integral_phaseLaw_eq_circleAverage, integral_phaseLaw_eq_circleAverage]
  simp only [ENNReal.coe_toReal]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ (Real.circleAverage (fun z ↦ ‖f z‖ ^ (p : ℝ)) 0 1 ^ ((q : ℝ) / p)) ^ (q : ℝ)⁻¹ := by
        gcongr
        · exact Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ by positivity
        · exact hf.circleAverage_norm_comp_mul_rpow_le hp0 hq0.le hc1 hc
    _ = _ := by
        rw [← Real.rpow_mul hA]
        congr 1
        field_simp

/-- **Contractive dilations of holomorphic functions of a uniform phase.** Let `f` be holomorphic
on the open unit disc and continuous on its closure, with values in a complex normed space. If
`p ≠ 0`, `‖c‖ ≤ 1` and `q ‖c‖ ^ 2 ≤ p`, then for a uniform phase `z` the `L^q` norm of `f (c z)` is
at most the `Lᵖ` norm of `f z`. For `q = ∞` and `p < ∞` the condition is `c = 0`. -/
theorem _root_.DiffContOnCl.eLpNorm_comp_mul_phaseLaw_le (hf : DiffContOnCl ℂ f (ball 0 1))
    {p q : ℝ≥0∞} (hp : p ≠ 0) {c : ℂ} (hc1 : ‖c‖ ≤ 1) (hc : q * ‖c‖ₑ ^ 2 ≤ p) :
    eLpNorm (fun z ↦ f (c * z)) q phaseLaw ≤ eLpNorm f p phaseLaw := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [eLpNorm_exponent_zero
      (memLp_comp_mul_phaseLaw hf.continuousOn_ball hc1 0).aestronglyMeasurable]
    exact zero_le
  induction p with
  | top =>
    -- Pass to the limit in the estimate at equal finite exponents.
    refine (eLpNorm_le_eLpNorm_of_exponent_le le_top).trans
      (le_of_tendsto_of_tendsto tendsto_eLpNorm_atTop tendsto_eLpNorm_atTop
        ((eventually_ne_atTop (0 : ℝ≥0)).mono fun r hr ↦
          eLpNorm_comp_mul_phaseLaw_le_of_coe hf hr hr hc1 ?_))
    exact mul_le_of_le_one_right r.coe_nonneg (pow_le_one₀ (norm_nonneg c) hc1)
  | coe r =>
    have hr : r ≠ 0 := by exact_mod_cast hp
    induction q with
    | top =>
      -- Here `c = 0`, and the norms of a constant agree at all positive exponents.
      obtain rfl : c = 0 := by
        by_contra h
        rw [ENNReal.top_mul (by simpa using h), top_le_iff] at hc
        exact ENNReal.coe_ne_top hc
      refine le_trans (le_of_eq ?_) (eLpNorm_comp_mul_phaseLaw_le_of_coe hf hr hr hc1 (by simp))
      simp only [zero_mul]
      rw [eLpNorm_const _ ENNReal.top_ne_zero (NeZero.ne _), eLpNorm_const _ hp (NeZero.ne _)]
      simp
    | coe s =>
      refine eLpNorm_comp_mul_phaseLaw_le_of_coe hf hr (by exact_mod_cast hq) hc1 ?_
      rw [eNorm_eq_nnNorm] at hc
      exact_mod_cast hc

end TauCeti.Probability
