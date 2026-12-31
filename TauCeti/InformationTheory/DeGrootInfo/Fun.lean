/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import TauCeti.Analysis.Convex.CurvatureMeasure
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps

/-!
# The hockey-stick functions of the statistical information

For real weights `β` and `γ`, the function `deGrootInfoFun β γ` is `x ↦ (γ - β x)⁺` if `γ ≤ β` and
`x ↦ (β x - γ)⁺` if `β < γ`. In both cases it vanishes at `1`, and it is convex and piecewise
affine, with one kink, at `γ / β`, if `β ≠ 0`. If `β = 0` it is zero.

For nonnegative weights, these functions are related to the test between two measures `μ` and `ν`
with prior weights `β` and `γ`. If `μ` and `ν` are finite and have the same mass, the integral of
`deGrootInfoFun β γ` along the likelihood ratio `dμ/dν`, completed by the slope at infinity times
the mass of the singular part of `μ`, is the statistical information of DeGroot: the amount by which
an observation decreases the Bayes risk of the test. The two cases of the definition are the two
decisions that can be optimal without an observation.

## Main definitions

* `TauCeti.deGrootInfoFun`: the hockey-stick function with weights `β` and `γ`.

## Main results

* `TauCeti.convexOn_deGrootInfoFun`, `TauCeti.continuous_deGrootInfoFun`,
  `TauCeti.measurable_deGrootInfoFun`: regularity, with joint measurability in the weights and the
  variable.
* `TauCeti.hasDerivWithinAt_deGrootInfoFun_Ioi`: the right derivative, for `0 ≤ β`.
* `TauCeti.tendsto_deGrootInfoFun_div_atTop`: the slope at infinity.
* `TauCeti.measure_rightDerivStieltjes_deGrootInfoFun`: for `0 ≤ β`, the curvature measure is
  `β δ_{γ/β}`.
* `TauCeti.deGrootInfoFun_one_left_of_one_le`, `TauCeti.deGrootInfoFun_one_left_of_le_one`: as a
  function of `γ`, `deGrootInfoFun 1 γ x` is supported on the interval between `1` and `x`.

## References

* M. H. DeGroot, *Uncertainty, information, and sequential experiments*, Ann. Math. Statist. 33
  (1962), 404–419.
* F. Liese, I. Vajda, *On divergences and informations in statistics and information theory*, IEEE
  Trans. Inform. Theory 52 (2006), 4394–4412.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0: file
`Statlib/Divergence/StatInfo/StatInfoFun.lean` (Copyright (c) 2024 Lorenzo Luccioli) by Rémy
Degenne and Lorenzo Luccioli, where the function is called `statInfoFun`, and, for the curvature
measure, `Statlib/Divergence/StatInfo/CurvatureMeasure.lean` (Copyright (c) 2026 Rémy Degenne) by
Rémy Degenne. The first file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {β γ x : ℝ}

/-- The hockey-stick function with weights `β` and `γ`: `(γ - β x)⁺` if `γ ≤ β`, and `(β x - γ)⁺`
otherwise. -/
noncomputable def deGrootInfoFun (β γ x : ℝ) : ℝ :=
  if γ ≤ β then max 0 (γ - β * x) else max 0 (β * x - γ)

/-- The defining equation of the hockey-stick function, for weights in any order. -/
theorem deGrootInfoFun_def (β γ x : ℝ) :
    deGrootInfoFun β γ x = if γ ≤ β then max 0 (γ - β * x) else max 0 (β * x - γ) := (rfl)

theorem deGrootInfoFun_of_le (h : γ ≤ β) (x : ℝ) :
    deGrootInfoFun β γ x = max 0 (γ - β * x) := ite_eq_left h

theorem deGrootInfoFun_of_lt (h : β < γ) (x : ℝ) :
    deGrootInfoFun β γ x = max 0 (β * x - γ) := ite_eq_right h.not_ge

theorem deGrootInfoFun_nonneg (β γ x : ℝ) : 0 ≤ deGrootInfoFun β γ x := by
  unfold deGrootInfoFun
  split_ifs <;> exact le_max_left _ _

@[simp]
theorem deGrootInfoFun_one (β γ : ℝ) : deGrootInfoFun β γ 1 = 0 := by
  rcases le_or_gt γ β with h | h
  · simp [deGrootInfoFun_of_le h, h]
  · simp [deGrootInfoFun_of_lt h, h.le]

@[simp]
theorem deGrootInfoFun_zero_left (γ x : ℝ) : deGrootInfoFun 0 γ x = 0 := by
  rcases le_or_gt γ 0 with h | h
  · simp [deGrootInfoFun_of_le h, h]
  · simp [deGrootInfoFun_of_lt h, h.le]

/-- The hockey-stick functions are positively homogeneous in the weights: a factor `c ≥ 0` common to
both weights factors out. -/
theorem deGrootInfoFun_mul_mul {c : ℝ} (hc : 0 ≤ c) (β γ x : ℝ) :
    deGrootInfoFun (c * β) (c * γ) x = c * deGrootInfoFun β γ x := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  simp only [deGrootInfoFun, mul_le_mul_iff_right₀ hc, mul_ite, mul_max_of_nonneg _ _ hc.le,
    mul_zero, mul_sub, mul_assoc]

/-! ### Regularity -/

/-- The hockey-stick functions are jointly measurable in the weights and the variable. -/
@[fun_prop]
theorem measurable_deGrootInfoFun :
    Measurable fun p : ℝ × ℝ × ℝ ↦ deGrootInfoFun p.1 p.2.1 p.2.2 :=
  Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

/-- For all real weights `β` and `γ`, the hockey-stick function `deGrootInfoFun β γ` is continuous
on `ℝ`, as a function of the variable. (It is not jointly continuous in the weights and the
variable, only jointly measurable.) -/
@[fun_prop]
theorem continuous_deGrootInfoFun (β γ : ℝ) : Continuous (deGrootInfoFun β γ) := by
  unfold deGrootInfoFun
  split_ifs <;> fun_prop

/-- For all real weights `β` and `γ`, the hockey-stick function `deGrootInfoFun β γ` is convex on
`ℝ`, as a function of the variable. -/
theorem convexOn_deGrootInfoFun (β γ : ℝ) : ConvexOn ℝ univ (deGrootInfoFun β γ) := by
  have h (c d : ℝ) : ConvexOn ℝ univ fun x ↦ max 0 (c * x + d) :=
    (convexOn_const 0 convex_univ).sup
      (((LinearMap.mulLeft ℝ c).convexOn convex_univ).add_const d)
  rcases le_or_gt γ β with hγ | hγ
  · convert h (-β) γ using 2 with x
    rw [deGrootInfoFun_of_le hγ]
    ring_nf
  · convert h β (-γ) using 2 with x
    rw [deGrootInfoFun_of_lt hγ, sub_eq_add_neg]

/-! ### Derivative and slope at infinity -/

/-- The right derivative of `deGrootInfoFun β γ` for `0 ≤ β`. If `0 < β`, it is `-β` (if `γ ≤ β`) or
`0` (if `β < γ`) before `γ / β`, and increases by `β` at the kink `γ / β`. If `β = 0`, the function
and its derivative are zero. -/
theorem hasDerivWithinAt_deGrootInfoFun_Ioi (hβ : 0 ≤ β) (γ x : ℝ) :
    HasDerivWithinAt (deGrootInfoFun β γ)
      ((if γ ≤ β then -β else 0) + if γ / β ≤ x then β else 0) (Ioi x) x := by
  rcases hβ.eq_or_lt with rfl | hβ
  · simpa [funext (deGrootInfoFun_zero_left γ)] using hasDerivWithinAt_const x (Ioi x) (0 : ℝ)
  have hlin (c d : ℝ) : HasDerivWithinAt (fun y ↦ c * y + d) c (Ioi x) x := by
    simpa only [id_eq, mul_one] using
      HasDerivWithinAt.add_const d <| (hasDerivWithinAt_id x (Ioi x)).const_mul c
  -- It is enough to know the function on a right neighbourhood of `x`.
  have key {c d : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝[≥] x)
      (h : ∀ y ∈ s, deGrootInfoFun β γ y = c * y + d) :
      HasDerivWithinAt (deGrootInfoFun β γ) c (Ioi x) x :=
    (hlin c d).congr_of_eventuallyEq
      (mem_of_superset (nhdsWithin_mono x Ioi_subset_Ici_self hs) h)
      (h x (mem_of_mem_nhdsWithin self_mem_Ici hs))
  rcases le_or_gt (γ / β) x with hx | hx <;> rcases le_or_gt γ β with hγ | hγ
  · rw [ite_eq_left hγ, ite_eq_left hx, neg_add_cancel]
    refine key (d := 0) self_mem_nhdsWithin fun y hy ↦ ?_
    have := (div_le_iff₀' hβ).1 (hx.trans hy)
    rw [deGrootInfoFun_of_le hγ, max_eq_left (by linarith)]
    ring
  · rw [ite_eq_right hγ.not_ge, ite_eq_left hx, zero_add]
    refine key (d := -γ) self_mem_nhdsWithin fun y hy ↦ ?_
    have := (div_le_iff₀' hβ).1 (hx.trans hy)
    rw [deGrootInfoFun_of_lt hγ, max_eq_right (by linarith)]
    ring
  · rw [ite_eq_left hγ, ite_eq_right hx.not_ge, add_zero]
    refine key (d := γ) (Ico_mem_nhdsGE hx) fun y hy ↦ ?_
    have := (lt_div_iff₀' hβ).1 hy.2
    rw [deGrootInfoFun_of_le hγ, max_eq_right (by linarith)]
    ring
  · rw [ite_eq_right hγ.not_ge, ite_eq_right hx.not_ge, add_zero]
    refine key (d := 0) (Ico_mem_nhdsGE hx) fun y hy ↦ ?_
    have := (lt_div_iff₀' hβ).1 hy.2
    rw [deGrootInfoFun_of_lt hγ, max_eq_left (by linarith)]
    ring

/-- The slope at infinity of `deGrootInfoFun β γ`. For `0 ≤ β` it is `0` if `γ ≤ β`, and `β` if
`β < γ`. -/
theorem tendsto_deGrootInfoFun_div_atTop (β γ : ℝ) :
    Tendsto (fun x ↦ deGrootInfoFun β γ x / x) atTop
      (𝓝 (if γ ≤ β then max 0 (-β) else max 0 β)) := by
  have hγ0 : Tendsto (fun x : ℝ ↦ γ / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  rcases le_or_gt γ β with hγ | hγ
  · have h : Tendsto (fun x ↦ max 0 (γ / x - β)) atTop (𝓝 (max 0 (-β))) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max (hγ0.sub_const β)
    rw [ite_eq_left hγ]
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [deGrootInfoFun_of_le hγ, ← max_div_div_right hx.le, zero_div, sub_div,
      mul_div_cancel_right₀ _ hx.ne']
  · have h : Tendsto (fun x ↦ max 0 (β - γ / x)) atTop (𝓝 (max 0 β)) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max (hγ0.const_sub β)
    rw [ite_eq_right hγ.not_ge]
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [deGrootInfoFun_of_lt hγ, ← max_div_div_right hx.le, zero_div, sub_div,
      mul_div_cancel_right₀ _ hx.ne']

/-- **The curvature measure of a hockey-stick function.** For `0 < β`, the only curvature of
`deGrootInfoFun β γ` is at the kink `γ / β`, where it has mass `β`. For `β = 0` the function is
zero, and so is its curvature measure. -/
theorem measure_rightDerivStieltjes_deGrootInfoFun (hβ : 0 ≤ β) (γ : ℝ) :
    (convexOn_deGrootInfoFun β γ).rightDerivStieltjes.measure =
      ENNReal.ofReal β • Measure.dirac (γ / β) := by
  have hd : ((convexOn_deGrootInfoFun β γ).rightDerivStieltjes : ℝ → ℝ) =
      fun x ↦ (Ici (γ / β)).indicator (fun _ ↦ β) x - if γ ≤ β then β else 0 := by
    ext x
    rw [ConvexOn.rightDerivStieltjes_apply, (hasDerivWithinAt_deGrootInfoFun_Ioi hβ γ x).derivWithin
      (uniqueDiffWithinAt_Ioi x), indicator_apply]
    simp only [mem_Ici]
    split_ifs <;> ring
  rw [← StieltjesFunction.toMeasure_eq_measure, ← StieltjesFunction.stieltjesMeasureOfMono_eq, hd,
    stieltjesMeasureOfMono_sub_const, stieltjesMeasureOfMono_indicator_Ici (not_isBot _) hβ]

/-! ### Dependence on the second weight -/

/-- For `1 ≤ x`, the function `γ ↦ deGrootInfoFun 1 γ x` is `x - γ` on `(1, x]` and `0`
elsewhere. -/
theorem deGrootInfoFun_one_left_of_one_le (hx : 1 ≤ x) (γ : ℝ) :
    deGrootInfoFun 1 γ x = (Ioc 1 x).indicator (fun y ↦ x - y) γ := by
  rcases le_or_gt γ 1 with hγ | hγ
  · rw [deGrootInfoFun_of_le hγ, indicator_of_notMem (notMem_Ioc_of_le hγ),
      max_eq_left (by linarith)]
  · rw [deGrootInfoFun_of_lt hγ, one_mul]
    by_cases h : γ ≤ x
    · rw [indicator_of_mem (mem_Ioc.2 ⟨hγ, h⟩), max_eq_right (sub_nonneg.2 h)]
    · rw [indicator_of_notMem (notMem_Ioc_of_gt (not_le.1 h)), max_eq_left (by linarith)]

/-- For `x ≤ 1`, the function `γ ↦ deGrootInfoFun 1 γ x` is `γ - x` on `(x, 1]` and `0`
elsewhere. -/
theorem deGrootInfoFun_one_left_of_le_one (hx : x ≤ 1) (γ : ℝ) :
    deGrootInfoFun 1 γ x = (Ioc x 1).indicator (fun y ↦ y - x) γ := by
  rcases le_or_gt γ 1 with hγ | hγ
  · rw [deGrootInfoFun_of_le hγ, one_mul]
    by_cases h : x < γ
    · rw [indicator_of_mem (mem_Ioc.2 ⟨h, hγ⟩), max_eq_right (sub_nonneg.2 h.le)]
    · rw [indicator_of_notMem (notMem_Ioc_of_le (not_lt.1 h)), max_eq_left (by linarith)]
  · rw [deGrootInfoFun_of_lt hγ, indicator_of_notMem (notMem_Ioc_of_gt hγ),
      max_eq_left (by linarith)]

end TauCeti
