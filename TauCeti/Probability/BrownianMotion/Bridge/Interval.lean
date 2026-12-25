/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Standard
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Brownian bridges between two space-time points

The Brownian bridge of rate `θ` from `(a, x)` to `(b, y)` is the affine interpolation of the end
values plus a standard Brownian bridge run on `[a, b]` and scaled by `√(θ (b - a))`. This file
defines the map `TauCeti.bridgePath` that carries a path on `[0, 1]` to such a path, so that the
law of the bridge is the image of `TauCeti.standardBrownianBridgeMeasure`, and computes its mean
and variance. The rate is the variance of the increments of the underlying Brownian motion per
unit time: the variance at time `t` is `θ (t - a) (b - t) / (b - a)`.

Conversely, `TauCeti.standardBrownianBridgePathOn r s` cuts a path on `[0, 1]` out of a path `ω` on
`[0, ∞)`: the part of `ω` on `[r, r + s]` minus the interpolation of its end values, scaled to
`[0, 1]`. Under Wiener measure it is a standard Brownian bridge, and it is independent of all values
of `ω` outside the open interval `(r, r + s)`. So, given its values outside `(r, r + s)`, a Brownian
motion is on `[r, r + s]` a Brownian bridge between its values at `r` and `r + s`.

## Main definitions

* `TauCeti.bridgePath`: the path from `(a, x)` to `(b, y)` built from a path on `[0, 1]`.
* `TauCeti.standardBrownianBridgePathOn`: the path on `[0, 1]` cut out of a path on `[0, ∞)`.

## Main results

* `TauCeti.bridgePath_left`, `TauCeti.bridgePath_right`: the end values.
* `TauCeti.integral_bridgePath`, `TauCeti.variance_bridgePath`: mean and variance at each time.
* `TauCeti.bridgePath_standardBrownianBridgePathOn`: a path is on `[r, r + s]` made of its end
  values and the path cut out of it.
* `TauCeti.hasLaw_standardBrownianBridgePathOn`: under Wiener measure the path cut out is a standard
  Brownian bridge.
* `TauCeti.indepFun_standardBrownianBridgePathOn`: it is independent of the values outside
  `(r, r + s)`.

## References

* I. Corwin, A. Hammond, *Brownian Gibbs property for Airy line ensembles*, Invent. Math. 195
  (2014), Definition 2.1.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped NNReal

namespace TauCeti

/-- The path from `(a, x)` to `(b, y)` that a path `X` on `[0, 1]` gives by affine interpolation of
the end values and diffusive scaling at rate `θ`: at time `t` it is
`x + ((t - a) / (b - a)) * (y - x) + √(θ * (b - a)) * X ((t - a) / (b - a))`, with the argument of
`X` clamped to `[0, 1]`. When `X` is a standard Brownian bridge and `a < b`, `0 ≤ θ`, its
restriction to `[a, b]` is the Brownian bridge of rate `θ` from `(a, x)` to `(b, y)`. -/
noncomputable def bridgePath (a b θ x y : ℝ) (X : C(I, ℝ)) : C(ℝ, ℝ) where
  toFun t := x + (t - a) / (b - a) * (y - x) +
    √(θ * (b - a)) * X (projIcc 0 1 zero_le_one ((t - a) / (b - a)))
  continuous_toFun := by fun_prop

/-- The value of `bridgePath` at time `t`. -/
theorem bridgePath_apply (a b θ x y : ℝ) (X : C(I, ℝ)) (t : ℝ) :
    bridgePath a b θ x y X t = x + (t - a) / (b - a) * (y - x) +
      √(θ * (b - a)) * X (projIcc 0 1 zero_le_one ((t - a) / (b - a))) := (rfl)

/-- The path starts at `x` when `X` starts at `0`. -/
theorem bridgePath_left (a b θ x y : ℝ) {X : C(I, ℝ)} (hX : X 0 = 0) :
    bridgePath a b θ x y X a = x := by
  simp [bridgePath_apply, hX]

/-- The path ends at `y` when `X` ends at `0`. -/
theorem bridgePath_right {a b : ℝ} (hab : a ≠ b) (θ x y : ℝ) {X : C(I, ℝ)} (hX : X 1 = 0) :
    bridgePath a b θ x y X b = y := by
  simp [bridgePath_apply, hX, div_self (sub_ne_zero.2 hab.symm)]

/-- `bridgePath` is jointly continuous in the end values, the path on `[0, 1]` and the time. -/
@[fun_prop]
theorem continuous_uncurry_bridgePath (a b θ : ℝ) :
    Continuous fun p : (ℝ × ℝ) × C(I, ℝ) × ℝ ↦ bridgePath a b θ p.1.1 p.1.2 p.2.1 p.2.2 := by
  simp only [bridgePath_apply]
  fun_prop

/-- The mean of the bridge from `(a, x)` to `(b, y)` interpolates its end values. -/
theorem integral_bridgePath (a b θ x y t : ℝ) :
    ∫ X, bridgePath a b θ x y X t ∂standardBrownianBridgeMeasure =
      x + (t - a) / (b - a) * (y - x) := by
  have hint (u : I) : Integrable (fun X : C(I, ℝ) ↦ X u) standardBrownianBridgeMeasure :=
    (isGaussianProcess_eval_standardBrownianBridgeMeasure.hasGaussianLaw_eval u).integrable
  simp only [bridgePath_apply]
  rw [integral_add (integrable_const _) ((hint _).const_mul _), integral_const_mul,
    integral_eval_standardBrownianBridgeMeasure]
  simp

/-- The variance of the rate-`θ` bridge on `[a, b]` at time `t` is
`θ * (t - a) * (b - t) / (b - a)`. -/
theorem variance_bridgePath {a b θ : ℝ} (hθ : 0 ≤ θ) (x y : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    Var[fun X ↦ bridgePath a b θ x y X t; standardBrownianBridgeMeasure] =
      θ * (t - a) * (b - t) / (b - a) := by
  have hba : 0 ≤ b - a := sub_nonneg.2 (ht.1.trans ht.2)
  have hu : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 ht.1) hba, div_le_one_of_le₀ (sub_le_sub_right ht.2 a) hba⟩
  simp only [bridgePath_apply]
  rw [variance_const_add
    ((ContinuousMap.measurable_eval _).const_mul _).aestronglyMeasurable, variance_const_mul,
    variance_eval_standardBrownianBridgeMeasure, projIcc_of_mem _ hu,
    Real.sq_sqrt (mul_nonneg hθ hba)]
  rcases hba.eq_or_lt with h | h
  · simp [← h]
  · field_simp
    ring

section CutOut

/-- The path on `[0, 1]` cut out of a path `ω` on the time interval `[r, r + s]`: the increment of
`ω` from time `r`, scaled diffusively to `[0, 1]`, minus the linear interpolation of its end
values. For a Brownian motion `ω` and `s ≠ 0` it is a standard Brownian bridge. -/
noncomputable def standardBrownianBridgePathOn (r s : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : C(I, ℝ) :=
  standardBrownianBridgePath ⟨fun t ↦ (√(s : ℝ))⁻¹ * (ω (r + s * t) - ω r), by fun_prop⟩

/-- The values of the path cut out of `ω`. -/
@[simp]
theorem standardBrownianBridgePathOn_apply (r s : ℝ≥0) (ω : C(ℝ≥0, ℝ)) (u : I) :
    standardBrownianBridgePathOn r s ω u =
      (√(s : ℝ))⁻¹ * (ω (r + s * toNNReal u) - (1 - u) * ω r - u * ω (r + s)) := by
  simp [standardBrownianBridgePathOn, brownianBridge_apply]
  ring

/-- The path cut out of `ω` depends measurably on `ω`. -/
@[fun_prop]
theorem measurable_standardBrownianBridgePathOn (r s : ℝ≥0) :
    Measurable (standardBrownianBridgePathOn r s) := by
  refine ContinuousMap.measurable_iff_eval.2 fun u ↦ ?_
  simp only [standardBrownianBridgePathOn_apply]
  exact (((ContinuousMap.measurable_eval _).sub ((ContinuousMap.measurable_eval _).const_mul
    _)).sub ((ContinuousMap.measurable_eval _).const_mul _)).const_mul _

/-- On `[r, r + s]` the path `√θ * ω` is made of its end values and the path cut out of `ω`. -/
theorem bridgePath_standardBrownianBridgePathOn (θ : ℝ) {r s t : ℝ≥0} (ht : t ∈ Icc r (r + s))
    (ω : C(ℝ≥0, ℝ)) :
    bridgePath r (r + s) θ (√θ * ω r) (√θ * ω (r + s)) (standardBrownianBridgePathOn r s ω) t =
      √θ * ω t := by
  rcases eq_or_ne s 0 with rfl | hs
  · obtain rfl : t = r := by simpa using ht
    simp [bridgePath_apply]
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  have hu : ((t : ℝ) - r) / s ∈ Icc (0 : ℝ) 1 :=
    unitInterval.div_mem (sub_nonneg.2 ht.1) hs'.le (sub_le_iff_le_add'.2 (by exact_mod_cast ht.2))
  have htime : r + s * toNNReal ⟨((t : ℝ) - r) / s, hu⟩ = t := by
    refine NNReal.coe_injective ?_
    rw [NNReal.coe_add, NNReal.coe_mul, coe_toNNReal, mul_div_cancel₀ _ hs'.ne', add_sub_cancel]
  simp only [bridgePath_apply, add_sub_cancel_left, projIcc_of_mem _ hu,
    standardBrownianBridgePathOn_apply, htime, Real.sqrt_mul' θ hs'.le]
  have := (Real.sqrt_pos.2 hs').ne'
  field_simp
  ring

/-- Under Wiener measure the path cut out of `[r, r + s]` is a standard Brownian bridge. -/
theorem hasLaw_standardBrownianBridgePathOn (r : ℝ≥0) {s : ℝ≥0} (hs : s ≠ 0) :
    HasLaw (standardBrownianBridgePathOn r s) standardBrownianBridgeMeasure wienerMeasure := by
  let shift (ω : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun t ↦ ω (r + t) - ω r, by fun_prop⟩
  let scale (ω : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun t ↦ (√(s : ℝ))⁻¹ * ω (s * t), by fun_prop⟩
  have hshift : Measurable shift := ContinuousMap.measurable_iff_eval.2 fun t ↦
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hscale : Measurable scale := ContinuousMap.measurable_iff_eval.2 fun t ↦
    (ContinuousMap.measurable_eval _).const_mul _
  have hcomp : standardBrownianBridgePathOn r s = standardBrownianBridgePath ∘ scale ∘ shift := by
    ext ω u
    simp [shift, scale]
    ring
  rw [hcomp]
  exact hasLaw_standardBrownianBridgePath.comp
    (HasLaw.comp ⟨hscale.aemeasurable, map_scale_wienerMeasure hs⟩
      ⟨hshift.aemeasurable, map_shift_wienerMeasure r⟩)

/-- Under Wiener measure the path cut out of `[r, r + s]` is uncorrelated with the values outside
the open interval `(r, r + s)`. -/
private lemma covariance_standardBrownianBridgePathOn_eval (r s : ℝ≥0) (u : I) {t : ℝ≥0}
    (ht : t ∉ Ioo r (r + s)) :
    cov[fun ω ↦ standardBrownianBridgePathOn r s ω u, fun ω ↦ ω t; wienerMeasure] = 0 := by
  have hL (t : ℝ≥0) : MemLp (fun ω : C(ℝ≥0, ℝ) ↦ ω t) 2 wienerMeasure :=
    (isPreBrownianReal_eval_wienerMeasure.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hsub : MemLp (fun ω : C(ℝ≥0, ℝ) ↦ ω (r + s * toNNReal u) - (1 - u) * ω r) 2
      wienerMeasure := (hL _).sub ((hL _).const_mul _)
  have hu : (s * u : ℝ) ≤ s := mul_le_of_le_one_right s.coe_nonneg u.property.2
  have hu₀ : (0 : ℝ) ≤ s * u := mul_nonneg s.coe_nonneg u.property.1
  simp only [standardBrownianBridgePathOn_apply, covariance_const_mul_left,
    covariance_fun_sub_left, hsub, hL, MemLp.const_mul, covariance_eval_wienerMeasure,
    NNReal.coe_add, NNReal.coe_mul, coe_toNNReal]
  rcases le_or_gt t r with htr | htr
  · have htr' : (t : ℝ) ≤ r := htr
    simp only [min_eq_right htr', min_eq_right (htr'.trans (le_add_of_nonneg_right hu₀)),
      min_eq_right (htr'.trans (le_add_of_nonneg_right s.coe_nonneg))]
    ring
  · have hst : (r + s : ℝ) ≤ t := by exact_mod_cast not_lt.1 fun h ↦ ht ⟨htr, h⟩
    have hrt : (r : ℝ) ≤ t := htr.le
    simp only [min_eq_left hrt, min_eq_left hst, min_eq_left ((add_le_add_right hu _).trans hst)]
    ring

/-- Under Wiener measure the path cut out of `[r, r + s]` is independent of the values outside the
open interval `(r, r + s)`. -/
theorem indepFun_standardBrownianBridgePathOn (r s : ℝ≥0) :
    IndepFun (standardBrownianBridgePathOn r s)
      (fun ω (t : {t : ℝ≥0 // t ∉ Ioo r (r + s)}) ↦ ω t) wienerMeasure := by
  classical
  have h : IndepFun (fun ω (u : I) ↦ standardBrownianBridgePathOn r s ω u)
      (fun ω (t : {t : ℝ≥0 // t ∉ Ioo r (r + s)}) ↦ ω t) wienerMeasure := by
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero
      (X := fun (u : I) ω ↦ standardBrownianBridgePathOn r s ω u)
      (Y := fun (t : {t : ℝ≥0 // t ∉ Ioo r (r + s)}) (ω : C(ℝ≥0, ℝ)) ↦ ω t) ?_
      (fun u ↦ ((ContinuousMap.measurable_eval u).comp
        (measurable_standardBrownianBridgePathOn r s)).aemeasurable)
      (fun t ↦ (ContinuousMap.measurable_eval _).aemeasurable)
      fun u t ↦ covariance_standardBrownianBridgePathOn_eval r s u t.property
    refine isPreBrownianReal_eval_wienerMeasure.isGaussianProcess.of_isGaussianProcess ?_
    rintro (u | t)
    · exact ⟨{r + s * toNNReal u, r, r + s},
        { toFun x := (√(s : ℝ))⁻¹ * (x ⟨r + s * toNNReal u, by simp⟩ -
            (1 - u) * x ⟨r, by simp⟩ - u * x ⟨r + s, by simp⟩)
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring },
        fun ω ↦ by simp⟩
    · exact ⟨{(t : ℝ≥0)}, .proj ⟨t, by simp⟩, by simp⟩
  -- The evaluations generate the Borel σ-algebra of the space of continuous paths.
  refine (IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).1 h) ?_)
  let _ : MeasurableSpace C(ℝ≥0, ℝ) :=
    .comap (fun ω u ↦ standardBrownianBridgePathOn r s ω u) .pi
  exact measurable_iff_comap_le.1 (ContinuousMap.measurable_iff_eval.2 fun u ↦
    (measurable_pi_apply u).comp (comap_measurable fun ω u ↦ standardBrownianBridgePathOn r s ω u))

end CutOut

end TauCeti
