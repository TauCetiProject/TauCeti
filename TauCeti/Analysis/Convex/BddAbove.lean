/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convex functions bounded above on a whole space are constant

A convex function `f : E → ℝ` on a real vector space which is bounded above on one ray
`x + σ • d`, `σ ≥ 0`, does not increase along the direction `d` from any point
(`ConvexOn.map_add_smul_le_of_forall_le`, stated over any ordered field): it is then bounded
above, by `B` say, on the parallel ray from `y`, and `y + σ • d` lies on the segment from `y` to
`y + (m σ) • d` at the fraction `1 / m`, so `f (y + σ • d) - f y ≤ (B - f y) / m` for every
`m ≥ 1`. In particular a convex function which is bounded above on the whole space is constant
(`ConvexOn.eq_of_bddAbove`).

This is the elementary form of the maximum principle used for convexity arguments on a whole
line. A nonnegative function with `f'' ≥ κ f` for some `κ > 0` is convex, so if it is bounded it
is constant; then `f'' = 0`, and `κ f ≤ 0` forces `f = 0`
(`TauCeti.eq_zero_of_hasDerivAt_of_mul_le_of_bddAbove`).
-/

public section

open Set

/-- **Directions of non-increase.** Let `f : E → 𝕜` be convex on a whole vector space over an
ordered field `𝕜`. If `f` is bounded above on the ray `x + σ • d`, `σ ≥ 0`, from one point `x`,
then `f` does not increase along `d` from any point: `f (y + σ • d) ≤ f y` for every `y` and
`σ ≥ 0`. -/
theorem ConvexOn.map_add_smul_le_of_forall_le {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {f : E → 𝕜} (hf : ConvexOn 𝕜 univ f) {x d : E} {C : 𝕜}
    (h : ∀ σ : 𝕜, 0 ≤ σ → f (x + σ • d) ≤ C) (y : E) {σ : 𝕜} (hσ : 0 ≤ σ) :
    f (y + σ • d) ≤ f y := by
  -- `f` is bounded above on the ray from `y`: the point `y + ρ • d` is the midpoint of
  -- `2 • y - x` and `x + (2 * ρ) • d`.
  obtain ⟨B, hB⟩ : ∃ B : 𝕜, ∀ ρ : 𝕜, 0 ≤ ρ → f (y + ρ • d) ≤ B := by
    refine ⟨2⁻¹ * f ((2 : 𝕜) • y - x) + 2⁻¹ * C, fun ρ hρ ↦ ?_⟩
    have hc := hf.2 (mem_univ ((2 : 𝕜) • y - x)) (mem_univ (x + (2 * ρ) • d))
      (inv_nonneg.mpr zero_le_two) (inv_nonneg.mpr zero_le_two) (by norm_num)
    have heq : (2⁻¹ : 𝕜) • ((2 : 𝕜) • y - x) + (2⁻¹ : 𝕜) • (x + (2 * ρ) • d) = y + ρ • d := by
      module
    rw [heq, smul_eq_mul, smul_eq_mul] at hc
    linarith [h (2 * ρ) (by positivity)]
  by_contra! hlt
  have hΔ : 0 < f (y + σ • d) - f y := sub_pos.mpr hlt
  have hB0 : f y ≤ B := by simpa only [zero_smul, add_zero] using hB 0 le_rfl
  -- Choose `m ≥ 1` with `B - f y < m * (f (y + σ • d) - f y)`. The point `y + σ • d` lies on the
  -- segment from `y` to `y + (m * σ) • d` at the fraction `m⁻¹`, which gives the reverse
  -- inequality.
  obtain ⟨m, hm1, hmΔ⟩ : ∃ m : 𝕜, 1 ≤ m ∧ B - f y < m * (f (y + σ • d) - f y) := by
    refine ⟨(B - f y) / (f (y + σ • d) - f y) + 1,
      le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hB0) hΔ.le), ?_⟩
    rw [add_mul, div_mul_cancel₀ _ hΔ.ne', one_mul]
    exact lt_add_of_pos_right _ hΔ
  have hm : 0 < m := zero_lt_one.trans_le hm1
  have hc := hf.2 (mem_univ y) (mem_univ (y + (m * σ) • d))
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hm1)) (inv_nonneg.mpr hm.le) (sub_add_cancel 1 m⁻¹)
  have heq : (1 - m⁻¹) • y + m⁻¹ • (y + (m * σ) • d) = y + σ • d := by
    rw [smul_add, smul_smul, inv_mul_cancel_left₀ hm.ne']
    module
  rw [heq, smul_eq_mul, smul_eq_mul] at hc
  have hle := mul_le_mul_of_nonneg_left (hB (m * σ) (mul_nonneg hm.le hσ)) (inv_nonneg.mpr hm.le)
  have h2 : f (y + σ • d) - f y ≤ m⁻¹ * (B - f y) := by linarith
  have hmul : m * (f (y + σ • d) - f y) ≤ m * (m⁻¹ * (B - f y)) :=
    mul_le_mul_of_nonneg_left h2 hm.le
  rw [mul_inv_cancel_left₀ hm.ne'] at hmul
  exact hmΔ.not_ge hmul

/-- **A convex function bounded above is constant.** A convex function on a whole real vector
space whose values are bounded above takes the same value at any two points. -/
theorem ConvexOn.eq_of_bddAbove {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) (hb : BddAbove (range f)) (x y : E) : f x = f y := by
  obtain ⟨C, hC⟩ := hb
  -- `f` is bounded above on the ray from `y` through `x`, so it does not increase along it.
  have hline (x y : E) : f x ≤ f y := by
    simpa only [one_smul, add_sub_cancel] using
      hf.map_add_smul_le_of_forall_le (x := y) (d := x - y)
        (fun σ _ ↦ hC (mem_range_self _)) y zero_le_one
  exact (hline x y).antisymm (hline y x)

namespace TauCeti

/-- **A bounded nonnegative function with `f'' ≥ κ f` vanishes.** Let `f : ℝ → ℝ` be twice
differentiable, nonnegative and bounded above, with `κ f ≤ f''` for some `κ > 0`. Then `f = 0`. -/
theorem eq_zero_of_hasDerivAt_of_mul_le_of_bddAbove {f f' f'' : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hle : ∀ x, κ * f x ≤ f'' x) (h0 : ∀ x, 0 ≤ f x) (hb : BddAbove (range f)) (x : ℝ) :
    f x = 0 := by
  have hderiv : deriv f = f' := funext fun x ↦ (hf x).deriv
  -- `f'' ≥ κ f ≥ 0`, so `f` is convex, hence constant.
  have hconv : ConvexOn ℝ univ f := by
    refine convexOn_univ_of_deriv2_nonneg (fun x ↦ (hf x).differentiableAt)
      (hderiv ▸ fun x ↦ (hf' x).differentiableAt) fun x ↦ ?_
    rw [Function.iterate_succ_apply, Function.iterate_one, hderiv, (hf' x).deriv]
    exact (mul_nonneg hκ.le (h0 x)).trans (hle x)
  have hconst : f = fun _ ↦ f 0 := funext fun y ↦ hconv.eq_of_bddAbove hb y 0
  -- A constant function has vanishing first and second derivatives.
  have hf'0 : f' = fun _ ↦ 0 := funext fun y ↦ by
    rw [← (hf y).deriv, hconst, deriv_const]
  have hf''0 : f'' x = 0 := by
    rw [← (hf' x).deriv, hf'0, deriv_const]
  have := hle x
  rw [hf''0] at this
  exact le_antisymm (nonpos_of_mul_nonpos_right this hκ) (h0 x)

end TauCeti
