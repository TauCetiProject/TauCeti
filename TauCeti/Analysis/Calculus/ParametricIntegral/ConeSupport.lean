/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport

/-!
# Parametric integrals with support in a forward cone

Let `w : ℝ → E → F` vanish outside the forward cone `{‖x‖ ≤ R + t}` for all `t ≥ 0`. Then its
time derivative vanishes outside the same cone, its spatial integral is continuous on `[0, T]`
when `w` is jointly continuous, and when `w` is jointly `C¹` the integral has derivative at every
positive time equal to the integral of its time derivative.

## Main statements

* `TauCeti.deriv_eq_zero_of_cone_support`: the time derivative vanishes outside the forward cone.
* `TauCeti.hasDerivAt_integral_of_cone_support`: differentiation under the integral sign at
  positive times for a jointly `C¹` function supported in a forward cone.
* `TauCeti.continuousOn_integral_of_cone_support`: continuity of the spatial integral on `[0, T]`
  for a jointly continuous function supported in a forward cone.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff

/-- If `w` vanishes outside the forward cone `{‖x‖ ≤ R + t}` for `t ≥ 0`, so does its time
derivative. -/
theorem deriv_eq_zero_of_cone_support {E F : Type*} [Norm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ℝ → E → F} {R : ℝ}
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → w t x = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : R + t < ‖x‖) :
    deriv (fun s ↦ w s x) t = 0 :=
  ((hasDerivWithinAt_const t (Ici t) (0 : F)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ico_mem_nhdsGE (by linarith : t < ‖x‖ - R)) fun s hs' ↦
      hs s (ht.trans hs'.1) x (by linarith [hs'.2])) (hs t ht x hx)).deriv_eq_zero
    (uniqueDiffOn_Ici t t self_mem_Ici)

/-- The spatial integral of a jointly `C¹` function supported in a forward cone `{‖x‖ ≤ R + t}`
(`t ≥ 0`) has derivative equal to the integral of its time derivative at every positive time. -/
theorem hasDerivAt_integral_of_cone_support {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ → E → F} {R : ℝ} (hw : ContDiff ℝ 1 (uncurry w))
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → w t x = 0) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t ↦ ∫ x, w t x ∂μ) (∫ x, deriv (fun s ↦ w s x) t₀ ∂μ) t₀ := by
  have hsupp : ∀ t ∈ Ioo 0 (t₀ + 1), ∀ x ∉ closedBall (0 : E) (R + (t₀ + 1)), w t x = 0 :=
    fun t ht x hx ↦ hs t ht.1.le x ((by linarith [ht.2] : R + t < R + (t₀ + 1)).trans
      (not_le.1 (mt mem_closedBall_zero_iff.2 hx)))
  have hderiv_cont : Continuous (uncurry fun t x ↦ deriv (fun s ↦ w s x) t) :=
    (contDiff_iff_contDiffAt.2 fun _ ↦ hw.contDiffAt.contDiffAt_deriv_fst (m := 0)
      (by simp)).continuous
  exact hasDerivAt_integral_of_compact_support (Ioo_mem_nhds ht₀ (by linarith))
    (isCompact_closedBall _ _) (fun t _ ↦ (hw.uncurry_left t).continuous)
    hderiv_cont.continuousOn
    (fun t _ x ↦ ((hw.comp (contDiff_prodMk_left x)).differentiable one_ne_zero t).hasDerivAt)
    hsupp

/-- The spatial integral of a jointly continuous function supported in a forward cone
`{‖x‖ ≤ R + t}` (`t ≥ 0`) is continuous on `[0, T]`. -/
theorem continuousOn_integral_of_cone_support {E F : Type*}
    [SeminormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ → E → F} {R : ℝ} (hw : Continuous (uncurry w))
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → w t x = 0) (T : ℝ) :
    ContinuousOn (fun t ↦ ∫ x, w t x ∂μ) (Icc 0 T) :=
  continuousOn_integral_of_compact_support (isCompact_closedBall (0 : E) (R + T))
    hw.continuousOn fun t x ht hx ↦ hs t ht.1 x
      ((by linarith [ht.2] : R + t ≤ R + T).trans_lt
        (not_le.1 (mt mem_closedBall_zero_iff.2 hx)))

end TauCeti
