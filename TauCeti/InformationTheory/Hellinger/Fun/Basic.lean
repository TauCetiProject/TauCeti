/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Analysis.Calculus.DSlope

/-!
# The functions of the Hellinger divergences

For a real order `a ≠ 1`, the *Hellinger function* of order `a` is

`hellingerFun a x = (x ^ a - 1 - a * (x - 1)) / (a - 1)`,

and at order `1` it is its limit `klFun x = x * log x + 1 - x`. The `f`-divergence of
`hellingerFun a` is the Hellinger divergence of order `a`. The orders `1 / 2`, `1` and `2` give the
squared Hellinger distance, the Kullback–Leibler divergence and the chi-squared divergence. The
affine term `a * (x - 1)` makes the function nonnegative on `[0, ∞)` for `0 ≤ a`, with minimum `0`
at `1`; it does not change the divergence between two measures of the same mass.

This file studies the real function. Its integral along a density is computed in
`TauCeti.InformationTheory.Hellinger.Fun.Integral`.

## Main definitions

* `TauCeti.hellingerFun a`: the Hellinger function of order `a`.

## Main results

* `TauCeti.hellingerFun_one_half`, `TauCeti.hellingerFun_two`: the function is `(√x - 1) ^ 2` at
  order `1 / 2`, for `0 ≤ x`, and `(x - 1) ^ 2` at order `2`.
* `TauCeti.hasDerivAt_deriv_hellingerFun`: at every order, the second derivative at `x` is
  `a * x ^ (a - 2)`, where `x ≠ 0` or `2 ≤ a`.
* `TauCeti.strictConvexOn_hellingerFun`: it is strictly convex on `[0, ∞)` for `0 < a`.
* `TauCeti.hellingerFun_nonneg`, `TauCeti.hellingerFun_eq_zero_iff`: on `[0, ∞)`, it is nonnegative
  for `0 ≤ a`, and it vanishes only at `1` for `0 < a`.
* `TauCeti.tendsto_hellingerFun_div_atTop_of_lt_one`,
  `TauCeti.tendsto_hellingerFun_div_atTop_of_one_le`: its slope at infinity is `a / (1 - a)` for
  `a < 1` and `∞` for `1 ≤ a`.
* `TauCeti.mul_hellingerFun_inv`: `x * hellingerFun a x⁻¹ = a / (1 - a) * hellingerFun (1 - a) x`
  for `0 < x` and `a ≠ 1`, the identity behind the skew symmetry of the Hellinger divergences.
* `TauCeti.continuous_hellingerFun_left`: for `0 < x`, the value at `x` is continuous in the order,
  also at order `1`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/Divergence/Hellinger/HellingerFun.lean` by Rémy Degenne and Lorenzo Luccioli, declarations
`hellingerFun`, `continuous_hellingerFun`, `convexOn_hellingerFun`, `hasDerivAt_hellingerFun`,
`hasDerivAt_deriv_hellingerFun`, `hellingerFun_nonneg` and `derivAtTop_hellingerFun_of_lt_one`; that
file is adapted from testing-lower-bounds (https://github.com/RemyDegenne/testing-lower-bounds).
Here the formula of the other orders is also used at order `0`.
-/

public section

open Filter InformationTheory Real Set
open scoped Topology

namespace TauCeti

variable {a x : ℝ}

/-- The Hellinger function of order `a`: `(x ^ a - 1 - a * (x - 1)) / (a - 1)` for `a ≠ 1`, and
`x * log x + 1 - x` for `a = 1`. -/
noncomputable def hellingerFun (a x : ℝ) : ℝ :=
  if a = 1 then klFun x else (x ^ a - 1 - a * (x - 1)) / (a - 1)

/-- The defining formula of the Hellinger function, at every order. -/
theorem hellingerFun_def (a x : ℝ) :
    hellingerFun a x = if a = 1 then klFun x else (x ^ a - 1 - a * (x - 1)) / (a - 1) :=
  (rfl)

/-! ### Values -/

/-- The formula of the Hellinger function at the orders `a ≠ 1`. -/
theorem hellingerFun_of_ne_one (ha : a ≠ 1) (x : ℝ) :
    hellingerFun a x = (x ^ a - 1 - a * (x - 1)) / (a - 1) := by
  simp [hellingerFun, ha]

/-- At order `1` the Hellinger function is the function of the Kullback–Leibler divergence. -/
@[simp]
theorem hellingerFun_one_left : hellingerFun 1 = klFun := by
  ext x
  simp [hellingerFun]

/-- At order `0` the Hellinger function is `0`. -/
@[simp]
theorem hellingerFun_zero_left : hellingerFun 0 = 0 := by
  ext x
  simp [hellingerFun_of_ne_one]

/-- The Hellinger function vanishes at `1`. -/
@[simp]
theorem hellingerFun_one_right (a : ℝ) : hellingerFun a 1 = 0 := by
  rcases eq_or_ne a 1 with rfl | ha
  · simp [klFun_one]
  · simp [hellingerFun_of_ne_one ha]

/-- The value of the Hellinger function at `0` is `1`, at every order `a ≠ 0`. -/
@[simp]
theorem hellingerFun_zero_right (ha : a ≠ 0) : hellingerFun a 0 = 1 := by
  rcases eq_or_ne a 1 with rfl | ha1
  · simp [klFun_zero]
  · rw [hellingerFun_of_ne_one ha1, zero_rpow ha, div_eq_one_iff_eq (sub_ne_zero.2 ha1)]
    ring

/-- At order `1 / 2` the Hellinger function is `(√x - 1) ^ 2` for `0 ≤ x`, the function of the
squared Hellinger distance. -/
theorem hellingerFun_one_half (hx : 0 ≤ x) : hellingerFun (1 / 2) x = (√x - 1) ^ 2 := by
  rw [hellingerFun_of_ne_one (by norm_num), ← sqrt_eq_rpow, sub_sq, sq_sqrt hx]
  ring

/-- At order `2` the Hellinger function is `(x - 1) ^ 2`, the function of the chi-squared
divergence. -/
theorem hellingerFun_two (x : ℝ) : hellingerFun 2 x = (x - 1) ^ 2 := by
  rw [hellingerFun_of_ne_one (by norm_num), rpow_two]
  ring

/-- Exchanging the two measures replaces the order `a` by `1 - a`: for `0 < x` and `a ≠ 1`,
`x * hellingerFun a x⁻¹ = a / (1 - a) * hellingerFun (1 - a) x`. -/
theorem mul_hellingerFun_inv (ha : a ≠ 1) (hx : 0 < x) :
    x * hellingerFun a x⁻¹ = a / (1 - a) * hellingerFun (1 - a) x := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have h1 : a - 1 ≠ 0 := sub_ne_zero.2 ha
  have h2 : 1 - a ≠ 0 := sub_ne_zero.2 ha.symm
  have h3 : 1 - a - 1 ≠ 0 := by simpa
  rw [hellingerFun_of_ne_one ha, hellingerFun_of_ne_one (by simpa), inv_rpow hx.le,
    rpow_sub hx, rpow_one]
  have hxa : x ^ a ≠ 0 := (rpow_pos_of_pos hx a).ne'
  field_simp
  ring

/-! ### Continuity -/

/-- The Hellinger function of order `0 ≤ a` is continuous. -/
theorem continuous_hellingerFun (ha : 0 ≤ a) : Continuous (hellingerFun a) := by
  rcases eq_or_ne a 1 with rfl | ha1
  · simpa using continuous_klFun
  · simp only [funext (hellingerFun_of_ne_one ha1)]
    have := continuous_rpow_const ha
    fun_prop

/-- The Hellinger function is measurable. -/
@[fun_prop]
theorem measurable_hellingerFun (a : ℝ) : Measurable (hellingerFun a) := by
  rcases eq_or_ne a 1 with rfl | ha
  · simpa using measurable_klFun
  · simp only [funext (hellingerFun_of_ne_one ha)]
    fun_prop

/-- For `0 < x`, the value at `x` of the Hellinger function is continuous in the order. In
particular `klFun x` is the limit of `hellingerFun a x` as `a` tends to `1`. -/
theorem continuous_hellingerFun_left (hx : 0 < x) : Continuous fun a ↦ hellingerFun a x := by
  have hd (b : ℝ) : HasDerivAt (fun b : ℝ ↦ x ^ b) (x ^ b * log x) b :=
    (hasStrictDerivAt_const_rpow hx b).hasDerivAt
  -- `hellingerFun a x` is the slope of `b ↦ x ^ b` between `1` and `a`, up to a constant.
  have h : (fun a ↦ hellingerFun a x) = fun a ↦ dslope (fun b : ℝ ↦ x ^ b) 1 a - (x - 1) := by
    ext a
    rcases eq_or_ne a 1 with rfl | ha
    · rw [dslope_same, (hd 1).deriv, hellingerFun_one_left, klFun_apply, rpow_one]
      ring
    · have h1 : a - 1 ≠ 0 := sub_ne_zero.2 ha
      rw [dslope_of_ne _ ha, slope_def_field, hellingerFun_of_ne_one ha, rpow_one]
      field_simp
      ring
  rw [h]
  refine Continuous.sub ?_ continuous_const
  rw [← continuousOn_univ, continuousOn_dslope univ_mem]
  exact ⟨(continuous_const_rpow hx.ne').continuousOn, (hd 1).differentiableAt⟩

/-! ### Derivatives -/

/-- The derivative of the Hellinger function of order `a ≠ 1` at `x`, where `x ≠ 0` or `1 ≤ a`. At
order `1` and `x ≠ 0` the derivative is `log x`, by `InformationTheory.hasDerivAt_klFun`. -/
theorem hasDerivAt_hellingerFun (ha : a ≠ 1) (hx : x ≠ 0 ∨ 1 ≤ a) :
    HasDerivAt (hellingerFun a) (a * (x ^ (a - 1) - 1) / (a - 1)) x := by
  rw [funext (hellingerFun_of_ne_one ha)]
  refine ((((hasDerivAt_rpow_const hx).sub_const 1).fun_sub
    (((hasDerivAt_id' x).sub_const 1).const_mul a)).div_const (a - 1)).congr_deriv ?_
  ring

/-- The derivative of the Hellinger function vanishes at `1`. -/
theorem hasDerivAt_hellingerFun_one (a : ℝ) : HasDerivAt (hellingerFun a) 0 1 := by
  rcases eq_or_ne a 1 with rfl | ha
  · simpa using hasDerivAt_klFun one_ne_zero
  · simpa using hasDerivAt_hellingerFun ha (.inl one_ne_zero)

/-- At every order `a`, the second derivative of the Hellinger function at `x` is `a * x ^ (a - 2)`,
where `x ≠ 0` or `2 ≤ a`. -/
theorem hasDerivAt_deriv_hellingerFun (a : ℝ) (hx : x ≠ 0 ∨ 2 ≤ a) :
    HasDerivAt (deriv (hellingerFun a)) (a * x ^ (a - 2)) x := by
  rcases eq_or_ne a 1 with rfl | ha
  · rw [hellingerFun_one_left, deriv_klFun, show (1 : ℝ) - 2 = -1 by norm_num, rpow_neg_one,
      one_mul]
    exact hasDerivAt_log (hx.resolve_right (by norm_num))
  have h1 : a - 1 ≠ 0 := sub_ne_zero.2 ha
  have h : deriv (hellingerFun a) =ᶠ[𝓝 x] fun y ↦ a * (y ^ (a - 1) - 1) / (a - 1) := by
    have hy : ∀ᶠ y in 𝓝 x, y ≠ 0 ∨ 1 ≤ a := hx.elim
      (fun hx ↦ (eventually_ne_nhds hx).mono fun _ ↦ .inl)
      fun h2 ↦ .of_forall fun _ ↦ .inr (one_le_two.trans h2)
    exact hy.mono fun y hy ↦ (hasDerivAt_hellingerFun ha hy).deriv
  refine (((((hasDerivAt_rpow_const (hx.imp_right fun h2 ↦ by linarith)).sub_const 1).const_mul
    a).div_const (a - 1)).congr_deriv ?_).congr_of_eventuallyEq h
  rw [show a - 1 - 1 = a - 2 by ring]
  field_simp

/-! ### Convexity and sign -/

/-- The Hellinger function of order `0 < a` is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_hellingerFun (ha : 0 < a) :
    StrictConvexOn ℝ (Ici 0) (hellingerFun a) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) (continuous_hellingerFun ha.le).continuousOn
    fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [Function.iterate_succ_apply, Function.iterate_one,
    (hasDerivAt_deriv_hellingerFun a (.inl hx.ne')).deriv]
  exact mul_pos ha (rpow_pos_of_pos hx _)

/-- The Hellinger function of order `0 ≤ a` is convex on `[0, ∞)`. -/
theorem convexOn_hellingerFun (ha : 0 ≤ a) : ConvexOn ℝ (Ici 0) (hellingerFun a) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [hellingerFun_zero_left]
    exact convexOn_const 0 (convex_Ici 0)
  · exact (strictConvexOn_hellingerFun ha).convexOn

/-- The Hellinger function of order `0 ≤ a` is minimal at `1` on `[0, ∞)`. -/
theorem isMinOn_hellingerFun (ha : 0 ≤ a) : IsMinOn (hellingerFun a) (Ici 0) 1 :=
  (convexOn_hellingerFun ha).isMinOn_of_rightDeriv_eq_zero (by simp)
    ((hasDerivAt_hellingerFun_one a).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 1))

/-- The Hellinger function of order `0 ≤ a` is nonnegative on `[0, ∞)`. -/
theorem hellingerFun_nonneg (ha : 0 ≤ a) (hx : 0 ≤ x) : 0 ≤ hellingerFun a x :=
  hellingerFun_one_right a ▸ isMinOn_hellingerFun ha hx

/-- On `[0, ∞)`, the Hellinger function of order `0 < a` vanishes only at `1`. -/
theorem hellingerFun_eq_zero_iff (ha : 0 < a) (hx : 0 ≤ x) : hellingerFun a x = 0 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  exact (strictConvexOn_hellingerFun ha).eq_of_isMinOn
    (isMinOn_iff.2 fun y hy ↦ h ▸ hellingerFun_nonneg ha.le hy) (isMinOn_hellingerFun ha.le) hx
    (mem_Ici.2 zero_le_one)

/-! ### Slope at infinity -/

private theorem hellingerFun_div_eq (ha : a ≠ 1) (hx : 0 < x) :
    hellingerFun a x / x = (x ^ (a - 1) + (a - 1) * x⁻¹ - a) / (a - 1) := by
  have h1 : a - 1 ≠ 0 := sub_ne_zero.2 ha
  rw [hellingerFun_of_ne_one ha, rpow_sub_one hx.ne']
  field_simp
  ring

/-- For `a < 1`, the slope at infinity of the Hellinger function of order `a` is `a / (1 - a)`. -/
theorem tendsto_hellingerFun_div_atTop_of_lt_one (ha : a < 1) :
    Tendsto (fun x ↦ hellingerFun a x / x) atTop (𝓝 (a / (1 - a))) := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (a - 1)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (sub_pos.2 ha)
  have h := ((hpow.add (tendsto_inv_atTop_zero.const_mul (a - 1))).sub_const a).div_const (a - 1)
  have hlim : (0 + (a - 1) * 0 - a) / (a - 1) = a / (1 - a) := by
    rw [mul_zero, add_zero, zero_sub, ← neg_sub 1 a, neg_div_neg_eq]
  rw [hlim] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun x hx ↦ (hellingerFun_div_eq ha.ne hx).symm)

/-- For `1 ≤ a`, the slope at infinity of the Hellinger function of order `a` is infinite. -/
theorem tendsto_hellingerFun_div_atTop_of_one_le (ha : 1 ≤ a) :
    Tendsto (fun x ↦ hellingerFun a x / x) atTop atTop := by
  rcases ha.eq_or_lt with rfl | ha
  · have h : Tendsto (fun x : ℝ ↦ log x + (x⁻¹ - 1)) atTop atTop :=
      tendsto_log_atTop.atTop_add (tendsto_inv_atTop_zero.sub_const 1)
    refine h.congr' ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)
    simp only [hellingerFun_one_left, klFun_apply]
    field_simp
    ring
  · have h1 : 0 < a - 1 := sub_pos.2 ha
    have h := (((tendsto_rpow_atTop h1).atTop_add
      (tendsto_inv_atTop_zero.const_mul (a - 1))).atTop_add
        (tendsto_const_nhds (x := -a))).atTop_div_const h1
    refine h.congr' ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)
    simp only [hellingerFun_div_eq ha.ne' hx, sub_eq_add_neg _ a]

end TauCeti
