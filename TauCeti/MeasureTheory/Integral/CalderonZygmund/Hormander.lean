/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
import TauCeti.MeasureTheory.Integral.Bochner.MeanZero

/-!
# Cancellation from Hörmander's kernel condition

Let `μ` be an s-finite measure on a pseudometric space and `K` a strongly measurable
operator-valued kernel satisfying **Hörmander's condition**

`∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dμ(x) ≤ B` for all `y`, `y'`.

If `b` is integrable with integral zero and vanishes off a closed ball `closedBall y₀ r`, and
`h x = ∫ K x y (b y) dμ(y)` off that ball, then

`∫_{X \ closedBall y₀ (2 r)} ‖h‖ ≤ B ‖b‖₁`.

Since `b` has mean zero, `K x y₀` can be subtracted from the kernel, and for `y` in the ball and `x`
outside the doubled ball the difference `K x y - K x y₀` is controlled by Hörmander's condition.
This is the cancellation condition from which the Calderón–Zygmund theorem derives the weak type
`(1, 1)` bound, both on `ℝⁿ` and on doubling spaces.

## Main declarations

* `TauCeti.setLIntegral_enorm_le_of_hormander`: Hörmander's kernel condition bounds `∫_t ‖h‖` by
  `B ‖b‖₁` if `b` is integrable with integral zero and vanishes off a set `s`, `h` is given by the
  kernel on `t`, and `2 dist y y₀ < dist x y₀` for `y ∈ s` and `x ∈ t`.
* `TauCeti.setLIntegral_compl_closedBall_enorm_le_of_hormander`: Hörmander's kernel condition
  implies the cancellation condition, for an s-finite measure on a pseudometric space and functions
  with values in a complete space.

## References

* L. Hörmander, *Estimates for translation invariant operators in Lᵖ spaces*, Acta Math. **104**
  (1960), 93–140.
* E. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter II, §2.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

variable {X E F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Cancellation from Hörmander's kernel condition, for general sets.** Let `μ` be s-finite and
`K` a strongly measurable kernel with values in the operators on a complete space, whose differences
satisfy `∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dx ≤ B` for all `y`, `y'`. Let `s` and `t` be
sets with `2 dist y y₀ < dist x y₀` for all `y ∈ s` and `x ∈ t`. If `b` is integrable, vanishes
almost everywhere off `s` and has integral zero, and `h x = ∫ K x y (b y) dy` for almost every
`x ∈ t`, then the integral of `‖h‖` over `t` is at most `B ‖b‖₁`. -/
theorem setLIntegral_enorm_le_of_hormander {K : X → X → E →L[ℝ] F}
    (hK : StronglyMeasurable (Function.uncurry K)) {B : ℝ≥0∞}
    (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤ B)
    {b : X → E} (hb : Integrable b μ) {y₀ : X} {s t : Set X}
    (hst : ∀ y ∈ s, ∀ x ∈ t, 2 * dist y y₀ < dist x y₀)
    (hsupp : ∀ᵐ y ∂μ, y ∉ s → b y = 0) (hmean : ∫ y, b y ∂μ = 0) {h : X → F}
    (hrep : ∀ᵐ x ∂μ, x ∈ t → h x = ∫ y, K x y (b y) ∂μ) :
    ∫⁻ x in t, ‖h x‖ₑ ∂μ ≤ B * ∫⁻ y, ‖b y‖ₑ ∂μ := by
  have hKb : AEStronglyMeasurable (fun x ↦ ∫ y, K x y (b y) ∂μ) μ :=
    aestronglyMeasurable_integral_apply hK.aestronglyMeasurable hb.1
  have hKd := hK.sub (hK.comp_measurable (measurable_fst.prodMk (measurable_const (a := y₀))))
  calc ∫⁻ x in t, ‖h x‖ₑ ∂μ ≤ ∫⁻ x in t, ‖∫ y, K x y (b y) ∂μ‖ₑ ∂μ :=
        setLIntegral_mono_ae hKb.restrict.eNorm <| hrep.mono fun x hx hxt ↦ by rw [hx hxt]
    _ ≤ B * ∫⁻ y, ‖b y‖ₑ ∂μ := by
        refine hb.lintegral_eNorm_integral_le_mul_of_integral_eq_zero hmean (L := (K · y₀))
          hKd.aestronglyMeasurable (hsupp.mono fun y hy hby ↦ ?_)
        refine (lintegral_mono_set fun x hx ↦ ?_).trans (hB y y₀)
        exact hst y (of_not_not (mt hy hby)) x hx

/-- **Hörmander's kernel condition implies the cancellation condition.** Let `μ` be s-finite and `K`
a strongly measurable kernel with values in the operators on a complete space, whose differences
satisfy `∫_{dist x y' > 2 dist y y'} ‖K x y - K x y'‖ dx ≤ B` for all `y`, `y'`. If `b` is
integrable, vanishes almost everywhere off `closedBall y₀ r` and has integral zero, and
`h x = ∫ K x y (b y) dy` for almost every `x` off that ball, then the integral of `‖h‖` off
`closedBall y₀ (2 r)` is at most `B ‖b‖₁`. -/
theorem setLIntegral_compl_closedBall_enorm_le_of_hormander {K : X → X → E →L[ℝ] F}
    (hK : StronglyMeasurable (Function.uncurry K)) {B : ℝ≥0∞}
    (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤ B)
    {b : X → E} (hb : Integrable b μ) {y₀ : X} {r : ℝ}
    (hsupp : ∀ᵐ y ∂μ, y ∉ closedBall y₀ r → b y = 0) (hmean : ∫ y, b y ∂μ = 0) {h : X → F}
    (hrep : ∀ᵐ x ∂μ, x ∉ closedBall y₀ r → h x = ∫ y, K x y (b y) ∂μ) :
    ∫⁻ x in (closedBall y₀ (2 * r))ᶜ, ‖h x‖ₑ ∂μ ≤ B * ∫⁻ y, ‖b y‖ₑ ∂μ := by
  refine setLIntegral_enorm_le_of_hormander hK hB hb (y₀ := y₀) (s := closedBall y₀ r)
    (t := (closedBall y₀ (2 * r))ᶜ) (fun y hy x hx ↦ ?_) hsupp hmean
    (hrep.mono fun x hx hx2 ↦ hx fun hxr ↦ hx2 ?_)
  · rw [mem_compl_iff, mem_closedBall, not_le] at hx
    exact (mul_le_mul_of_nonneg_left (mem_closedBall.1 hy) zero_le_two).trans_lt hx
  · simp only [mem_closedBall] at hxr ⊢
    linarith [dist_nonneg (x := x) (y := y₀)]

end TauCeti
