/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DeGrootInfo.Fun
import TauCeti.Analysis.Convex.Deriv
import TauCeti.Topology.Order.Interval.Interior

/-!
# Convex functions as averages of hockey-stick functions

Up to an affine function, every convex function is an average of hockey-stick functions. Let `f` be
a real function convex on a set `S` that has `1` as an interior point, and let `γ` be its curvature
measure, that is, a measure which gives to `(x, y]`, for `x ≤ y` in the interior of `S`, the
increment between `x` and `y` of the right derivative of `f`. Then for every `t ∈ S` at which `f` is
continuous within `S` (automatic in the interior of `S`),

`f t = f 1 + f'(1) (t - 1) + ∫ deGrootInfoFun 1 y t γ(dy)`,

where `f'(1)` is the right derivative `derivWithin f (Ioi 1) 1`.

This is Taylor's formula at `1`, in a form that has the same integrand on both sides of `1`. The
hockey-stick function `deGrootInfoFun 1 y` is the one that gives the statistical information of
DeGroot for the prior weights `(1, y)`. This is the pointwise half of the theorem of Liese and
Vajda, which writes the `f`-divergence of two finite measures `μ` and `ν` of the same mass, for
`f 1 = 0`, as an average of statistical informations. That theorem integrates the formula along the
likelihood ratio `dμ/dν` and adds, on both sides, the slope at infinity times the mass of the part
of `μ` singular to `ν`; the affine term then contributes `0`, because the masses are equal.

## Main results

* `ConvexOn.lintegral_ofReal_deGrootInfoFun`: the integral of the hockey-stick functions, as a lower
  integral.
* `ConvexOn.integrable_deGrootInfoFun`: `y ↦ deGrootInfoFun 1 y t` is integrable for the curvature
  measure.
* `ConvexOn.eq_add_integral_deGrootInfoFun`: the representation of `f`.

All three assume that `f` is continuous within `S` at `t`.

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

/-- Let `f` be convex on `S`, with `1` in the interior of `S`, and let `t ∈ S` be a point at which
`f` is continuous within `S`. If `γ` is the curvature measure of `f` on the interior of `S`, then
the integral of `deGrootInfoFun 1 y t` against `γ(dy)` is the difference between `f t` and the value
at `t` of the tangent line of `f` at `1`, whose slope is the right derivative. -/
theorem lintegral_ofReal_deGrootInfoFun (hf : ConvexOn ℝ S f) (h1 : 1 ∈ interior S) (ht : t ∈ S)
    (hft : ContinuousWithinAt f S t)
    (hγ : ∀ x ∈ interior S, ∀ y ∈ interior S, x ≤ y →
      γ (Ioc x y) = ENNReal.ofReal (derivWithin f (Ioi y) y - derivWithin f (Ioi x) x)) :
    ∫⁻ y, ENNReal.ofReal (deGrootInfoFun 1 y t) ∂γ =
      ENNReal.ofReal (f t - (f 1 + derivWithin f (Ioi 1) 1 * (t - 1))) := by
  have hind (s : Set ℝ) (g : ℝ → ℝ) (y : ℝ) :
      ENNReal.ofReal (s.indicator g y) = s.indicator (fun y ↦ ENNReal.ofReal (g y)) y :=
    congr($((indicator_comp_of_zero ENNReal.ofReal_zero).symm) y)
  rcases le_total 1 t with h | h
  · simp_rw [deGrootInfoFun_one_left_of_one_le h, hind]
    rw [lintegral_indicator measurableSet_Ioc]
    refine hf.setLIntegral_Ioc_ofReal_const_sub h1 ht h hft fun s hs ↦ hγ 1 h1 s ?_ hs.1.le
    exact hf.1.ordConnected.Ico_subset_interior h1 ht (Ioo_subset_Ico_self hs)
  · simp_rw [deGrootInfoFun_one_left_of_le_one h, hind]
    rw [lintegral_indicator measurableSet_Ioc]
    refine hf.setLIntegral_Ioc_ofReal_sub_const ht h1 h hft fun s hs ↦ hγ s ?_ 1 h1 hs.2.le
    exact hf.1.ordConnected.Ioc_subset_interior ht h1 (Ioo_subset_Ioc_self hs)

/-- The hockey-stick functions `deGrootInfoFun 1 y` at `t` are integrable in `y` against the
curvature measure of a function convex on `S`, for `t ∈ S` a point at which the function is
continuous within `S` and `1` an interior point of `S`. -/
theorem integrable_deGrootInfoFun (hf : ConvexOn ℝ S f) (h1 : 1 ∈ interior S) (ht : t ∈ S)
    (hft : ContinuousWithinAt f S t)
    (hγ : ∀ x ∈ interior S, ∀ y ∈ interior S, x ≤ y →
      γ (Ioc x y) = ENNReal.ofReal (derivWithin f (Ioi y) y - derivWithin f (Ioi x) x)) :
    Integrable (fun y ↦ deGrootInfoFun 1 y t) γ := by
  refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (ae_of_all _ fun y ↦ deGrootInfoFun_nonneg 1 y t)).1 ?_
  rw [hf.lintegral_ofReal_deGrootInfoFun h1 ht hft hγ]
  exact ENNReal.ofReal_ne_top

/-- **Up to an affine function, every convex function is an average of hockey-stick functions.** Let
`f` be convex on `S`, with `1` in the interior of `S`, and let `t ∈ S` be a point at which `f` is
continuous within `S`. If `γ` is the curvature measure of `f` on the interior of `S`, then `f t` is
the value at `t` of the tangent line of `f` at `1`, whose slope is the right derivative, plus the
integral of `deGrootInfoFun 1 y t` against `γ(dy)`. -/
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
