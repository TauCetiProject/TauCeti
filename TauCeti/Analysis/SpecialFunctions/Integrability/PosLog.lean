/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.PosLog
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.Circle.Average

/-!
# Circle averages of `log⁺ ‖f‖⁻¹` and `|log ‖f‖|`, and a Fatou bound

Whenever `log g` is circle integrable on `sphere c |r|`, both `log⁺ g` and
`log⁺ g⁻¹ = log⁺ g - log g` are circle integrable there, the circle average of `log⁺ g⁻¹` is the
difference of the circle averages of `log⁺ g` and `log g`, and the circle average of `|log g|` is
twice that of `log⁺ g` minus that of `log g`. Specializing to `g = ‖f‖` for a function `f : ℂ → E`
meromorphic on `sphere c |r|` gives the local version of
`ValueDistribution.proximity_sub_proximity_inv_eq_circleAverage` for arbitrary centre and
normed-space codomain, together with the circle average of `|log ‖f‖|` and the lower Lebesgue
integral of `log⁺ ‖f‖⁻¹` over one period.

Fatou's lemma and `2π`-periodicity then show that if `log⁺ ‖f‖⁻¹` is circle integrable with
bounded circle averages along infinitely many circles of a sequence `ρ n`, then the set of all
angles along which `f (circleMap c (ρ n) θ)` tends to `0` through nonzero values is null.

## Main results

* `ContinuousOn.circleIntegrable_posLog_norm` — `log⁺ ‖f‖` is circle integrable when `f` is
  continuous on the circle.
* `DifferentiableOn.circleIntegrable_posLog_norm` — `log⁺ ‖f‖` is circle integrable on every
  circle inside a disc on which `f` is differentiable.
* `CircleIntegrable.circleAverage_posLog_norm_sub_const_le` — circle averages of `log⁺ ‖f - a‖`
  are at most those of `log⁺ ‖f‖` plus `log⁺ ‖a‖ + log 2`, provided `log⁺ ‖f‖` is circle
  integrable.
* `CircleIntegrable.posLog_of_log` and `CircleIntegrable.posLog_inv_of_log` — if `log g` is circle
  integrable, then so are `log⁺ g` and `log⁺ g⁻¹`.
* `CircleIntegrable.circleAverage_posLog_inv` — if `log g` is circle integrable, then the circle
  average of `log⁺ g⁻¹` is the difference of the circle averages of `log⁺ g` and `log g`.
* `CircleIntegrable.circleAverage_abs_log` — if `log g` is circle integrable, then the circle
  average of `|log g|` is twice that of `log⁺ g` minus that of `log g`.
* `MeromorphicOn.circleIntegrable_posLog_inv_norm` — `log⁺ ‖f‖⁻¹` is circle integrable.
* `MeromorphicOn.circleAverage_posLog_inv_norm` — the circle average of `log⁺ ‖f‖⁻¹` is the
  difference of the circle averages of `log⁺ ‖f‖` and of `log ‖f‖`.
* `MeromorphicOn.circleAverage_abs_log_norm` — the circle average of `|log ‖f‖|` is twice that of
  `log⁺ ‖f‖` minus that of `log ‖f‖`.
* `MeromorphicOn.lintegral_ofReal_posLog_inv_norm_circleMap` — the lower Lebesgue integral of
  `log⁺ ‖f‖⁻¹` over one period of the circle is `2π` times that difference.
* `Filter.Frequently.volume_setOf_tendsto_circleMap_nhdsNE_zero` — if `log⁺ ‖f‖⁻¹` is circle
  integrable with bounded circle averages for infinitely many indices, then the angles with
  nonzero radial values tending to zero form a null set.
-/

public section

open MeasureTheory Metric Set Real

variable {c : ℂ} {r : ℝ}

/-- `log⁺ ‖f‖` is circle integrable if `f` is continuous on the circle. -/
@[fun_prop]
theorem _root_.ContinuousOn.circleIntegrable_posLog_norm
    {E : Type*} [SeminormedAddGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (sphere c |r|)) :
    CircleIntegrable (fun z ↦ log⁺ ‖f z‖) c r :=
  (continuous_posLog.comp_continuousOn hf.norm).circleIntegrable'

/-- `log⁺ ‖f‖` is circle integrable over every circle inside a disc on which `f` is
differentiable. -/
theorem _root_.DifferentiableOn.circleIntegrable_posLog_norm {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [Module 𝕜 ℂ] [ContinuousSMul 𝕜 ℂ]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [ContinuousSMul 𝕜 E] {f : ℂ → E} {R : ℝ}
    (hf : DifferentiableOn 𝕜 f (ball c R)) (hr : |r| < R) :
    CircleIntegrable (fun z ↦ log⁺ ‖f z‖) c r :=
  (hf.continuousOn.mono (sphere_subset_ball hr)).circleIntegrable_posLog_norm

/-- Circle averages of `log⁺ ‖f - a‖` are at most those of `log⁺ ‖f‖` plus `log⁺ ‖a‖ + log 2`,
provided `log⁺ ‖f‖` is circle integrable. -/
theorem _root_.CircleIntegrable.circleAverage_posLog_norm_sub_const_le
    {E : Type*} [SeminormedAddGroup E] {f : ℂ → E}
    (hf : CircleIntegrable (fun z ↦ log⁺ ‖f z‖) c r) (a : E) :
    circleAverage (fun z ↦ log⁺ ‖f z - a‖) c r ≤
      circleAverage (fun z ↦ log⁺ ‖f z‖) c r + (log⁺ ‖a‖ + Real.log 2) := by
  by_cases hfa : CircleIntegrable (fun z ↦ log⁺ ‖f z - a‖) c r
  · have hadd := circleAverage_add hf (circleIntegrable_const (log⁺ ‖a‖ + Real.log 2) c r)
    rw [circleAverage_const] at hadd
    rw [← hadd]
    refine circleAverage_mono hfa (hf.add (circleIntegrable_const _ _ _)) fun z _ ↦ ?_
    calc log⁺ ‖f z - a‖
      _ ≤ log⁺ (‖f z‖ + ‖a‖) :=
          posLog_le_posLog (by linarith [norm_nonneg (f z - a)]) (norm_sub_le _ _)
      _ ≤ Real.log 2 + log⁺ ‖f z‖ + log⁺ ‖a‖ := posLog_add
      _ = log⁺ ‖f z‖ + (log⁺ ‖a‖ + Real.log 2) := by ring
  · rw [circleAverage.integral_undef hfa]
    have havg : 0 ≤ circleAverage (fun z ↦ log⁺ ‖f z‖) c r :=
      circleAverage_nonneg_of_nonneg fun _ _ ↦ posLog_nonneg
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    linarith [posLog_nonneg (x := ‖a‖)]

/-- If `log g` is circle integrable, then `log⁺ g` is circle integrable. This generalizes the
argument of Mathlib's `MeromorphicOn.circleIntegrable_posLog_norm`. -/
theorem _root_.CircleIntegrable.posLog_of_log {g : ℂ → ℝ}
    (hg : CircleIntegrable (fun z ↦ Real.log (g z)) c r) :
    CircleIntegrable (fun z ↦ log⁺ (g z)) c r := by
  simp_rw [← half_mul_log_add_log_abs, mul_add]
  exact (hg.const_mul _).add (hg.abs.const_mul _)

/-- If `log g` is circle integrable, then `log⁺ g⁻¹` is circle integrable. -/
theorem _root_.CircleIntegrable.posLog_inv_of_log {g : ℂ → ℝ}
    (hg : CircleIntegrable (fun z ↦ Real.log (g z)) c r) :
    CircleIntegrable (fun z ↦ log⁺ (g z)⁻¹) c r := by
  have h : CircleIntegrable (fun z ↦ Real.log (g z)⁻¹) c r := by
    simpa only [Real.log_inv, Pi.neg_def] using hg.neg
  exact h.posLog_of_log

/-- If `log g` is circle integrable, then the circle average of `log⁺ g⁻¹` is the difference of
the circle averages of `log⁺ g` and of `log g`. -/
theorem _root_.CircleIntegrable.circleAverage_posLog_inv {g : ℂ → ℝ}
    (hg : CircleIntegrable (fun z ↦ Real.log (g z)) c r) :
    circleAverage (fun z ↦ log⁺ (g z)⁻¹) c r =
      circleAverage (fun z ↦ log⁺ (g z)) c r - circleAverage (fun z ↦ Real.log (g z)) c r := by
  have h : (fun z ↦ log⁺ (g z)⁻¹) = fun z ↦ log⁺ (g z) - Real.log (g z) :=
    funext fun z ↦ by linarith [posLog_sub_posLog_inv (x := g z)]
  rw [h, circleAverage_fun_sub hg.posLog_of_log hg]

/-- If `log g` is circle integrable, then the circle average of `|log g|` is twice the circle
average of `log⁺ g` minus the circle average of `log g`. -/
theorem _root_.CircleIntegrable.circleAverage_abs_log {g : ℂ → ℝ}
    (hg : CircleIntegrable (fun z ↦ Real.log (g z)) c r) :
    circleAverage (fun z ↦ |Real.log (g z)|) c r =
      2 * circleAverage (fun z ↦ log⁺ (g z)) c r - circleAverage (fun z ↦ Real.log (g z)) c r := by
  have hpos : (fun z ↦ log⁺ (g z)) =
      fun z ↦ (2⁻¹ : ℝ) • (Real.log (g z) + |Real.log (g z)|) := by
    funext z
    rw [smul_eq_mul, half_mul_log_add_log_abs]
  have habs : CircleIntegrable (fun z ↦ |Real.log (g z)|) c r := hg.abs
  rw [hpos, circleAverage_fun_smul, circleAverage_fun_add hg habs, smul_eq_mul]
  ring

namespace MeromorphicOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}

/-- If `f` is meromorphic on a circle, then `log⁺ ‖f‖⁻¹` is circle integrable there. -/
@[fun_prop]
theorem circleIntegrable_posLog_inv_norm (hf : MeromorphicOn f (sphere c |r|)) :
    CircleIntegrable (fun z ↦ log⁺ ‖f z‖⁻¹) c r :=
  hf.circleIntegrable_log_norm.posLog_inv_of_log

/-- If `f` is meromorphic on a circle, then the circle average of `log⁺ ‖f‖⁻¹` is the difference
of the circle averages of `log⁺ ‖f‖` and of `log ‖f‖`. -/
theorem circleAverage_posLog_inv_norm (hf : MeromorphicOn f (sphere c |r|)) :
    circleAverage (fun z ↦ log⁺ ‖f z‖⁻¹) c r =
      circleAverage (fun z ↦ log⁺ ‖f z‖) c r - circleAverage (fun z ↦ Real.log ‖f z‖) c r :=
  hf.circleIntegrable_log_norm.circleAverage_posLog_inv

/-- If `f` is meromorphic on a circle, then the circle average of `|log ‖f‖|` is twice the circle
average of `log⁺ ‖f‖` minus the circle average of `log ‖f‖`. -/
theorem circleAverage_abs_log_norm (hf : MeromorphicOn f (sphere c |r|)) :
    circleAverage (fun z ↦ |Real.log ‖f z‖|) c r =
      2 * circleAverage (fun z ↦ log⁺ ‖f z‖) c r - circleAverage (fun z ↦ Real.log ‖f z‖) c r :=
  hf.circleIntegrable_log_norm.circleAverage_abs_log

/-- If `f` is meromorphic on a circle, then the lower Lebesgue integral of `log⁺ ‖f‖⁻¹` over one
period `(0, 2π]` of the circle is `2π` times the difference of the circle averages of `log⁺ ‖f‖`
and of `log ‖f‖`. -/
theorem lintegral_ofReal_posLog_inv_norm_circleMap (hf : MeromorphicOn f (sphere c |r|)) :
    ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (log⁺ ‖f (circleMap c r θ)‖⁻¹) =
      ENNReal.ofReal (2 * π * (circleAverage (fun z ↦ log⁺ ‖f z‖) c r -
        circleAverage (fun z ↦ Real.log ‖f z‖) c r)) := by
  rw [hf.circleIntegrable_posLog_inv_norm.lintegral_ofReal_circleMap
    (.of_forall fun _ ↦ posLog_nonneg), hf.circleAverage_posLog_inv_norm]

end MeromorphicOn

section Fatou

open Filter Topology
open scoped ENNReal

/-- **Fatou's lemma on circles.** If `log⁺ ‖f‖⁻¹` is circle integrable with circle average at most
`B` on infinitely many of the circles about `c` of radii `ρ n`, then the angles along which
`f (circleMap c (ρ n) θ)` tends to `0` through nonzero values form a null set. -/
theorem _root_.Filter.Frequently.volume_setOf_tendsto_circleMap_nhdsNE_zero {E : Type*}
    [NormedAddGroup E] {f : ℂ → E} {ρ : ℕ → ℝ} {B : ℝ}
    (hB : ∃ᶠ n in atTop, CircleIntegrable (fun z ↦ log⁺ ‖f z‖⁻¹) c (ρ n) ∧
      circleAverage (fun z ↦ log⁺ ‖f z‖⁻¹) c (ρ n) ≤ B) :
    volume {θ : ℝ | Tendsto (fun n ↦ f (circleMap c (ρ n) θ)) atTop (𝓝[≠] 0)} = 0 := by
  obtain ⟨φ, hφ, hφB⟩ := extraction_of_frequently_atTop hB
  refine (isAddFundamentalDomain_Ioc two_pi_pos 0).measure_zero_of_invariant _ (fun g ↦ ?_) ?_
  · ext θ
    have hθ (n : ℕ) := (periodic_circleMap c (ρ n)).map_vadd_zmultiples (-g) θ
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, hθ]
  · set G : ℕ → ℝ → ℝ≥0∞ := fun k θ ↦ ENNReal.ofReal (log⁺ ‖f (circleMap c (ρ (φ k)) θ)‖⁻¹)
    have hG (k : ℕ) : AEMeasurable (G k) (volume.restrict (Ioc 0 (2 * π))) :=
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le
        two_pi_pos.le).1 (hφB k).1).aemeasurable).ennreal_ofReal
    have hbound (k : ℕ) : ∫⁻ θ in Ioc 0 (2 * π), G k θ ≤ ENNReal.ofReal (2 * π * B) := by
      rw [(hφB k).1.lintegral_ofReal_circleMap (.of_forall fun _ ↦ posLog_nonneg)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hφB k).2 two_pi_pos.le)
    rw [zero_add]
    refine measure_mono_null ?_ (measure_eq_top_of_setLIntegral_ne_top
      (AEMeasurable.liminf hG) (((lintegral_liminf_le' hG).trans
        (liminf_le_of_frequently_le' (.of_forall hbound))).trans_lt ENNReal.ofReal_lt_top).ne)
    refine fun θ hθ ↦ ⟨hθ.2, ?_⟩
    exact (ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_mono
      (fun _ ↦ by rw [posLog_apply]; exact le_max_right _ _) (tendsto_log_atTop.comp
        (tendsto_inv_nhdsGT_zero.comp
          (tendsto_norm_nhdsNE_zero.comp (hθ.1.comp hφ.tendsto_atTop)))))).liminf_eq

end Fatou
