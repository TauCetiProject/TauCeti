/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NonlinearEquations.RadialLipschitz
import TauCeti.Analysis.SpecialFunctions.Pow.Regularity

/-!
# Examples: the radii of local Newton convergence are sharp

Under the radial Lipschitz condition with constant `K`,
`TauCeti.newtonSeq_local_quadratic` gives convergence of the Newton iterates from every point
within `2 / (3 K)` of the zero `x⋆` (when `2 / (3 K) ≤ κ`), with the error bound
`‖x_(k+1) - x⋆‖ ≤ K ‖x_k - x⋆‖² / (2 (1 - K ‖x_k - x⋆‖))`, and
`TauCeti.eq_of_mem_ball_of_eq_zero` makes `x⋆` the only zero within `2 / K`. This file shows,
with the scalar map `f x = x - (K / 2) x |x|` and `x⋆ = 0`, that neither radius can be enlarged
and that the error bound cannot be improved.

The derivative of `f` is `1 - K |x|`, so the radial Lipschitz condition holds with equality on
all of `ℝ`. Writing `R` for the namespace `TauCeti.Examples.RadialLipschitz`, which holds all
declarations of this file:

* the condition holds with equality (`R.radialLipschitz_sub_mul_mul_abs`);
* for `K |x| < 1` the Newton map is `-K x |x| / (2 (1 - K |x|))`
  (`R.newtonMap_sub_mul_mul_abs`), so the one-step error bound is an equality
  (`R.abs_newtonMap_sub_mul_mul_abs`);
* at `|x| = 2 / (3 K)` the Newton map is `x ↦ -x`, so from such a point the iterates alternate
  between `x₀` and `-x₀` (`R.newtonSeq_sub_mul_mul_abs_of_abs_eq`) and do not converge
  (`R.not_tendsto_newtonSeq_sub_mul_mul_abs`), although they converge to `0` from every point
  closer to `0` (`R.tendsto_newtonSeq_sub_mul_mul_abs`);
* the zeros of `f` are `0` and `±2 / K` (`R.sub_mul_mul_abs_eq_zero_iff`), on the boundary of the
  ball of uniqueness.

## References

* O. P. Ferreira, *Local convergence of Newton's method under majorant condition*,
  arXiv:1002.4534, version 1 (2010): Theorem 13 and Remark 3 (pp. 8–9), on the optimality of the
  radius `2 / (3 K)`.
-/

public section

open ContinuousLinearMap Filter Metric Set
open scoped Topology

namespace TauCeti.Examples.RadialLipschitz

variable {K : ℝ}

/-- The map `x ↦ x - (K / 2) x |x|` has derivative `1 - K |x|` everywhere. -/
theorem hasDerivAt_sub_mul_mul_abs (K x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y - K / 2 * (y * |y|)) (1 - K * |x|) x :=
  ((hasDerivAt_id' x).fun_sub ((hasDerivAt_mul_abs x).const_mul (K / 2))).congr_deriv (by ring)

/-- The derivative of `x ↦ x - (K / 2) x |x|` at `x` is `1 - K |x|`. -/
theorem deriv_sub_mul_mul_abs (K x : ℝ) :
    deriv (fun y : ℝ ↦ y - K / 2 * (y * |y|)) x = 1 - K * |x| :=
  (hasDerivAt_sub_mul_mul_abs K x).deriv

/-- The zeros of `x ↦ x - (K / 2) x |x|` are `0` and, for `K > 0`, `±2 / K`. These lie on the
boundary of the ball `B(0, 2 / K)` in which `TauCeti.eq_of_mem_ball_of_eq_zero` makes `0` the only
zero, so that radius cannot be enlarged. -/
theorem sub_mul_mul_abs_eq_zero_iff {x : ℝ} :
    x - K / 2 * (x * |x|) = 0 ↔ x = 0 ∨ |x| = 2 / K := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp only [zero_div, zero_mul, sub_zero, div_zero, abs_eq_zero, or_self]
  have hfac : x - K / 2 * (x * |x|) = x * (1 - K * |x| / 2) := by ring
  rw [hfac, mul_eq_zero, eq_div_iff hK, sub_eq_zero]
  -- Both sides now say `x = 0` or `K |x| = 2`, written differently.
  exact or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The Newton map of `x ↦ x - (K / 2) x |x|` at a point with `K |x| ≠ 1`, where the derivative
does not vanish, is `-K x |x| / (2 (1 - K |x|))`. -/
theorem newtonMap_sub_mul_mul_abs {x : ℝ} (hx : K * |x| ≠ 1) :
    newtonMap (fun y : ℝ ↦ y - K / 2 * (y * |y|)) x = -(K * x * |x|) / (2 * (1 - K * |x|)) := by
  have hden : 1 - K * |x| ≠ 0 := sub_ne_zero.2 hx.symm
  rw [newtonMap_eq_sub_div_deriv, deriv_sub_mul_mul_abs]
  field_simp
  ring

/-- **The one-step error bound of local quadratic convergence is attained.** For `K ≥ 0` and
`K |x| < 1`, the Newton map of `x ↦ x - (K / 2) x |x|`, whose zero is `0`, satisfies
`|newtonMap f x| = K |x|² / (2 (1 - K |x|))`: equality holds in
`TauCeti.norm_newtonMap_sub_le_of_radialLipschitz`. -/
theorem abs_newtonMap_sub_mul_mul_abs (hK : 0 ≤ K) {x : ℝ} (hx : K * |x| < 1) :
    |newtonMap (fun y : ℝ ↦ y - K / 2 * (y * |y|)) x| = K * |x| ^ 2 / (2 * (1 - K * |x|)) := by
  have hden : 0 < 2 * (1 - K * |x|) := by linarith
  rw [newtonMap_sub_mul_mul_abs hx.ne]
  simp [abs_div, abs_mul, abs_of_nonneg hK, abs_of_pos hden, sq, mul_assoc]

/-- At a point with `|x| = 2 / (3 K)`, the Newton map of `x ↦ x - (K / 2) x |x|` is `x ↦ -x`. -/
theorem newtonMap_sub_mul_mul_abs_of_abs_eq {x : ℝ} (hx : |x| = 2 / (3 * K)) :
    newtonMap (fun y : ℝ ↦ y - K / 2 * (y * |y|)) x = -x := by
  rcases eq_or_ne K 0 with rfl | hK
  · -- For `K = 0` the hypothesis forces `x = 0`, which the Newton map fixes.
    rw [mul_zero, div_zero, abs_eq_zero] at hx
    subst hx
    rw [neg_zero]
    exact newtonMap_eq_self_of_eq_zero (by simp)
  · have hKx : K * |x| = 2 / 3 := by
      rw [hx]
      field_simp
    rw [newtonMap_sub_mul_mul_abs (by rw [hKx]; norm_num),
      show K * x * |x| = x * (K * |x|) by ring, hKx]
    ring

/-- From a point with `|x₀| = 2 / (3 K)`, the Newton iterates of `x ↦ x - (K / 2) x |x|`
alternate: `x_k = (-1) ^ k x₀`. -/
theorem newtonSeq_sub_mul_mul_abs_of_abs_eq {x₀ : ℝ} (hx₀ : |x₀| = 2 / (3 * K)) (k : ℕ) :
    newtonSeq (fun y : ℝ ↦ y - K / 2 * (y * |y|)) x₀ k = (-1) ^ k * x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [newtonSeq_succ, ih, newtonMap_sub_mul_mul_abs_of_abs_eq (by simp [hx₀]), pow_succ]
    ring

/-- **The radius `2 / (3 K)` of local quadratic convergence cannot be enlarged.** For `K > 0` the
map `x ↦ x - (K / 2) x |x|` satisfies the radial Lipschitz condition of
`TauCeti.newtonSeq_local_quadratic` with constant `K` about its zero `0`, on every ball
(`radialLipschitz_sub_mul_mul_abs`), yet from each of the points
`±2 / (3 K)` its Newton iterates converge to no limit. (For `K < 0` no `x₀` satisfies the
hypothesis.) -/
theorem not_tendsto_newtonSeq_sub_mul_mul_abs (hK : K ≠ 0) {x₀ : ℝ} (hx₀ : |x₀| = 2 / (3 * K))
    (l : ℝ) : ¬ Tendsto (newtonSeq (fun y : ℝ ↦ y - K / 2 * (y * |y|)) x₀) atTop (𝓝 l) := by
  intro h
  have hx : ∀ k, newtonSeq (fun y : ℝ ↦ y - K / 2 * (y * |y|)) x₀ k = (-1) ^ k * x₀ :=
    newtonSeq_sub_mul_mul_abs_of_abs_eq hx₀
  -- Each iterate is the negative of the previous one, so the limit satisfies `l = -l`.
  have hshift : Tendsto (fun k ↦ -newtonSeq (fun y : ℝ ↦ y - K / 2 * (y * |y|)) x₀ k) atTop
      (𝓝 l) := by
    refine (h.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
    rw [Function.comp_apply, hx, hx, pow_succ]
    ring
  have hl : l = 0 := by linarith [tendsto_nhds_unique hshift h.neg]
  -- But every iterate has absolute value `|x₀| = 2 / (3 K) > 0`.
  have habs : Tendsto (fun _ : ℕ ↦ |x₀|) atTop (𝓝 |l|) :=
    h.abs.congr fun k ↦ by rw [hx, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [tendsto_const_nhds_iff, hl, abs_zero, hx₀] at habs
  exact div_ne_zero two_ne_zero (mul_ne_zero three_ne_zero hK) habs

/-- For `K ≥ 0` the map `x ↦ x - (K / 2) x |x|`, with derivative `f' x = 1 - K |x|`, satisfies the
radial Lipschitz condition of `TauCeti.newtonSeq_local_quadratic` about its zero `0` with constant
`K` and `A` the identity, with equality, at every `x ∈ ℝ`: it is written here exactly as that
hypothesis with `x⋆ = 0`. -/
theorem radialLipschitz_sub_mul_mul_abs (hK : 0 ≤ K) (x : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖((ContinuousLinearEquiv.refl ℝ ℝ).symm : ℝ →L[ℝ] ℝ) ∘L
        (toSpanSingleton ℝ (1 - K * |x|) - toSpanSingleton ℝ (1 - K * |0 + τ • (x - 0)|))‖ =
      K * (1 - τ) * ‖x - 0‖ := by
  simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl, id_comp,
    ← toSpanSingleton_sub, norm_toSpanSingleton, Real.norm_eq_abs, smul_eq_mul, zero_add, sub_zero]
  -- The scalar goal: `|1 - K |x| - (1 - K |τ x|)| = K (1 - τ) |x|`, with `τ ≥ 0`.
  have hprod : 0 ≤ K * (1 - τ) * |x| :=
    mul_nonneg (mul_nonneg hK (sub_nonneg.2 hτ.2)) (abs_nonneg x)
  rw [abs_mul, abs_of_nonneg hτ.1, abs_of_nonpos (by linarith)]
  ring

/-- Inside the radius `2 / (3 K)` the Newton iterates of `x ↦ x - (K / 2) x |x|` converge to `0`,
by `TauCeti.newtonSeq_local_quadratic`; by `not_tendsto_newtonSeq_sub_mul_mul_abs` they do not on
the boundary of that ball. -/
theorem tendsto_newtonSeq_sub_mul_mul_abs {x₀ : ℝ} (hx₀ : |x₀| < 2 / (3 * K)) :
    Tendsto (newtonSeq (fun y : ℝ ↦ y - K / 2 * (y * |y|)) x₀) atTop (𝓝 0) := by
  have hK : 0 < K := by
    have h3 : 0 < 3 * K := (div_pos_iff_of_pos_left two_pos).1 ((abs_nonneg _).trans_lt hx₀)
    linarith
  refine (newtonSeq_local_quadratic (κ := 2 / (3 * K)) (A := ContinuousLinearEquiv.refl ℝ ℝ)
    (f' := fun x ↦ toSpanSingleton ℝ (1 - K * |x|))
    (fun x _ ↦ (hasDerivAt_sub_mul_mul_abs K x).hasFDerivAt)
    ?_ (fun x _ τ hτ ↦ (radialLipschitz_sub_mul_mul_abs hK.le x hτ).le) (by simp) ?_).2.2
  · ext
    simp
  · rwa [min_self, mem_ball_zero_iff, Real.norm_eq_abs]

end TauCeti.Examples.RadialLipschitz
