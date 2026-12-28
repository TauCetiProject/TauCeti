/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DeGrootInfo.Fun
import TauCeti.Analysis.Convex.Deriv

/-!
# Every convex function is an average of hockey-stick functions

Let `f` be a real function convex on a set `S` that has `1` as an interior point, and let `γ` be
its curvature measure, that is, a measure which gives to `(x, y]` the increment between `x` and `y`
of the right derivative of `f`. Then for `t ∈ S`,

`f t = f 1 + f'(1) (t - 1) + ∫ deGrootInfoFun 1 y t γ(dy)`.

This is Taylor's formula at `1`, in a form that has the same integrand on both sides of `1`. The
hockey-stick function `deGrootInfoFun 1 y` is the one that gives the statistical information of
DeGroot for the prior weights `(1, y)`. Integrated along a likelihood ratio, the formula therefore
writes an `f`-divergence as an average of statistical informations (Liese and Vajda).

## Main results

* `ConvexOn.lintegral_ofReal_deGrootInfoFun`: the integral of the hockey-stick functions, as a lower
  integral.
* `ConvexOn.integrable_deGrootInfoFun`: `y ↦ deGrootInfoFun 1 y t` is integrable for the curvature
  measure.
* `ConvexOn.eq_add_integral_deGrootInfoFun`: the representation of `f`.

## References

* F. Liese, I. Vajda, *On divergences and informations in statistics and information theory*, IEEE
  Trans. Inform. Theory 52 (2006), 4394–4412.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/Divergence/FDiv/IntegralRepresentation.lean` by Rémy Degenne and Lorenzo Luccioli,
declarations `lintegral_statInfoFun_curvatureMeasureReal_add` and
`DivFunction.realFun_eq_integral_statInfoFun`; that file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds). There the function is a divergence function.
-/

public section

open MeasureTheory Set TauCeti

namespace ConvexOn

variable {S : Set ℝ} {f : ℝ → ℝ} {t : ℝ} {γ : Measure ℝ}

/-- The integral of the hockey-stick functions `deGrootInfoFun 1 y` at `t`, against the curvature
measure of a convex function `f`, is the difference between `f t` and the value at `t` of the
tangent line of `f` at `1`. -/
theorem lintegral_ofReal_deGrootInfoFun (hf : ConvexOn ℝ S f) (h1 : 1 ∈ interior S) (ht : t ∈ S)
    (hft : ContinuousWithinAt f S t)
    (hγ : ∀ x ∈ interior S, ∀ y ∈ interior S, x ≤ y →
      γ (Ioc x y) = ENNReal.ofReal (derivWithin f (Ioi y) y - derivWithin f (Ioi x) x)) :
    ∫⁻ y, ENNReal.ofReal (deGrootInfoFun 1 y t) ∂γ =
      ENNReal.ofReal (f t - (f 1 + derivWithin f (Ioi 1) 1 * (t - 1))) := by
  have hind (s : Set ℝ) (g : ℝ → ℝ) (y : ℝ) :
      ENNReal.ofReal (s.indicator g y) = s.indicator (fun y ↦ ENNReal.ofReal (g y)) y :=
    (indicator_comp_of_zero (g := ENNReal.ofReal) ENNReal.ofReal_zero).symm ▸ rfl
  rcases le_total 1 t with h | h
  · simp_rw [deGrootInfoFun_one_left_of_one_le h, hind]
    rw [lintegral_indicator measurableSet_Ioc]
    refine hf.setLIntegral_Ioc_ofReal_const_sub h1 ht h hft fun s hs ↦ hγ 1 h1 s ?_ hs.1.le
    exact hf.1.openSegment_interior_self_subset_interior h1 ht
      (by rwa [openSegment_eq_Ioo (hs.1.trans hs.2)])
  · simp_rw [deGrootInfoFun_one_left_of_le_one h, hind]
    rw [lintegral_indicator measurableSet_Ioc]
    refine hf.setLIntegral_Ioc_ofReal_sub_const ht h1 h hft fun s hs ↦ hγ s ?_ 1 h1 hs.2.le
    exact hf.1.openSegment_self_interior_subset_interior ht h1
      (by rwa [openSegment_eq_Ioo (hs.1.trans hs.2)])

/-- The hockey-stick functions `deGrootInfoFun 1 y` at `t` are integrable in `y` against the
curvature measure of a convex function. -/
theorem integrable_deGrootInfoFun (hf : ConvexOn ℝ S f) (h1 : 1 ∈ interior S) (ht : t ∈ S)
    (hft : ContinuousWithinAt f S t)
    (hγ : ∀ x ∈ interior S, ∀ y ∈ interior S, x ≤ y →
      γ (Ioc x y) = ENNReal.ofReal (derivWithin f (Ioi y) y - derivWithin f (Ioi x) x)) :
    Integrable (fun y ↦ deGrootInfoFun 1 y t) γ := by
  refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (ae_of_all _ fun y ↦ deGrootInfoFun_nonneg 1 y t)).1 ?_
  rw [hf.lintegral_ofReal_deGrootInfoFun h1 ht hft hγ]
  exact ENNReal.ofReal_ne_top

/-- **Every convex function is an average of hockey-stick functions.** Let `f` be convex on `S`,
with `1` in the interior of `S`, and let `t ∈ S` be a point at which `f` is continuous. If `γ` is
the curvature measure of `f`, then `f t` is the value at `t` of the tangent line of `f` at `1`, plus
the integral of `deGrootInfoFun 1 y t` against `γ(dy)`. -/
theorem eq_add_integral_deGrootInfoFun (hf : ConvexOn ℝ S f) (h1 : 1 ∈ interior S) (ht : t ∈ S)
    (hft : ContinuousWithinAt f S t)
    (hγ : ∀ x ∈ interior S, ∀ y ∈ interior S, x ≤ y →
      γ (Ioc x y) = ENNReal.ofReal (derivWithin f (Ioi y) y - derivWithin f (Ioi x) x)) :
    f t = f 1 + derivWithin f (Ioi 1) 1 * (t - 1) + ∫ y, deGrootInfoFun 1 y t ∂γ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ deGrootInfoFun_nonneg 1 y t)
      (by fun_prop), hf.lintegral_ofReal_deGrootInfoFun h1 ht hft hγ,
    ENNReal.toReal_ofReal (sub_nonneg.2 (hf.add_rightDeriv_mul_sub_le h1 ht))]
  ring

end ConvexOn
