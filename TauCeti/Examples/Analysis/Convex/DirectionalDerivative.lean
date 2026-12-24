/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Convex.DirectionalDerivative

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Checks: one-sided directional derivatives on the line

Four functions on `ℝ` test the definition of `TauCeti.dirDeriv` and the hypotheses of the theorems
about it.

* The directional derivative of `|·|` at `0` in the direction `d` is `|d|` (`dirDeriv_abs_zero`),
  and that of `x²` at `1` is `2 d` (`dirDeriv_sq_one`).
* For `√|·|`, which is not convex, the directional derivative at `0` is `0`
  (`dirDeriv_sqrt_abs_zero`), while the difference quotients in a direction `d ≠ 0` tend to `⊤` as
  `t ↓ 0` (`tendsto_slope_sqrt_abs_zero`). So `Convex.tendsto_dirDeriv` needs convexity.
* The function `negSqrt`, equal to `-√x` for `x ≥ 0` and to `⊤` for `x < 0`, is convex and finite
  at `0`, a boundary point of its effective domain. Its directional derivative there is `⊥` in the
  direction `1` and `⊤` in the direction `-1` (`dirDeriv_negSqrt_one`, `dirDeriv_negSqrt_neg_one`).
  Hence the directional derivative is not subadditive (`not_dirDeriv_negSqrt_add_le`), which shows
  that `Convex.dirDeriv_add_le` needs its hypotheses, and `negSqrt` has no subgradient at `0`
  (`subdifferential_negSqrt_zero`).
-/

public section

open Filter Set Topology

namespace TauCeti.Examples.DirectionalDerivative

/-- The directional derivative of the absolute value at `0` is the absolute value. -/
theorem dirDeriv_abs_zero (d : ℝ) : dirDeriv (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 d = (|d| : ℝ) := by
  have hq (t : ℝ) (ht : 0 < t) :
      ((t⁻¹ : ℝ) : EReal) * (((|0 + t • d| : ℝ) : EReal) - ((|0| : ℝ) : EReal)) = (|d| : ℝ) := by
    rw [← EReal.coe_sub, ← EReal.coe_mul, zero_add, abs_zero, sub_zero, smul_eq_mul, abs_mul,
      abs_of_pos ht, inv_mul_cancel_left₀ ht.ne']
  exact le_antisymm ((dirDeriv_le one_pos).trans_eq (hq 1 one_pos))
    (le_dirDeriv_iff.2 fun t ht ↦ (hq t ht).ge)

/-- The directional derivative of `x²` at `1` in the direction `d` is `2 d`. -/
theorem dirDeriv_sq_one (d : ℝ) :
    dirDeriv (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) 1 d = ((2 * d : ℝ) : EReal) := by
  have hconv : ConvexOn ℝ univ fun x : ℝ ↦ x ^ 2 := Even.convexOn_pow even_two
  refine tendsto_nhds_unique (hconv.tendsto_slope_dirDeriv 1 d)
    ((continuous_coe_real_ereal.tendsto _).comp ?_)
  -- The difference quotient at `t` is `2 d + t d²`.
  have hlim : Tendsto (fun t : ℝ ↦ 2 * d + t * d ^ 2) (𝓝[>] 0) (𝓝 (2 * d)) :=
    tendsto_nhdsWithin_of_tendsto_nhds <| Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [smul_eq_mul]
  field_simp
  ring

/-- The difference quotient of `√|·|` at `0` in the direction `d` is `√|d| / √t`. -/
private theorem slope_sqrt_abs_zero (d : ℝ) {t : ℝ} (ht : 0 < t) :
    ((t⁻¹ : ℝ) : EReal) * (((√|0 + t • d| : ℝ) : EReal) - ((√|0| : ℝ) : EReal)) =
      ((√|d| / √t : ℝ) : EReal) := by
  rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_eq_coe_iff, zero_add, abs_zero, Real.sqrt_zero,
    sub_zero, smul_eq_mul, abs_mul, abs_of_pos ht, Real.sqrt_mul ht.le]
  have hs : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  field_simp
  rw [Real.sq_sqrt ht.le]

/-- The directional derivative of the nonconvex function `√|·|` at `0` is `0` in every
direction. -/
theorem dirDeriv_sqrt_abs_zero (d : ℝ) :
    dirDeriv (fun x : ℝ ↦ ((√|x| : ℝ) : EReal)) 0 d = 0 := by
  refine le_antisymm ?_ (le_dirDeriv_iff.2 fun t ht ↦ ?_)
  · -- The difference quotients tend to `0` as `t → ∞`.
    have hlim : Tendsto (fun t : ℝ ↦ √|d| / √t) atTop (𝓝 0) :=
      Real.tendsto_sqrt_atTop.const_div_atTop _
    refine ge_of_tendsto ((continuous_coe_real_ereal.tendsto 0).comp hlim) ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (dirDeriv_le ht).trans_eq (slope_sqrt_abs_zero d ht)
  · rw [slope_sqrt_abs_zero d ht]
    exact EReal.coe_nonneg.2 (by positivity)

/-- The difference quotients of `√|·|` at `0` in a direction `d ≠ 0` tend to `⊤` as `t ↓ 0`, not to
the directional derivative `0`. -/
theorem tendsto_slope_sqrt_abs_zero {d : ℝ} (hd : d ≠ 0) :
    Tendsto (fun t : ℝ ↦
      ((t⁻¹ : ℝ) : EReal) * (((√|0 + t • d| : ℝ) : EReal) - ((√|0| : ℝ) : EReal)))
      (𝓝[>] 0) (𝓝 ⊤) := by
  have hs : Tendsto (fun t : ℝ ↦ √t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero),
      eventually_mem_nhdsWithin.mono fun _ ht ↦ Real.sqrt_pos.2 ht⟩
  have hlim : Tendsto (fun t : ℝ ↦ √|d| / √t) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hs).const_mul_atTop (Real.sqrt_pos.2 (abs_pos.2 hd))
  refine (EReal.tendsto_coe_nhds_top_iff.2 hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (slope_sqrt_abs_zero d ht).symm

/-- The function equal to `-√x` for `x ≥ 0` and to `⊤` for `x < 0`. -/
noncomputable def negSqrt (x : ℝ) : EReal :=
  if x ∈ Ici (0 : ℝ) then ((-√x : ℝ) : EReal) else ⊤

theorem negSqrt_of_nonneg {x : ℝ} (hx : 0 ≤ x) : negSqrt x = ((-√x : ℝ) : EReal) :=
  ite_eq_left hx

theorem negSqrt_of_neg {x : ℝ} (hx : x < 0) : negSqrt x = ⊤ :=
  ite_eq_right (notMem_Ici.2 hx)

@[simp]
theorem negSqrt_zero : negSqrt 0 = 0 := by
  simp [negSqrt_of_nonneg le_rfl]

/-- The function `negSqrt` is convex. -/
theorem convex_epigraph_negSqrt : Convex ℝ {p : ℝ × ℝ | negSqrt p.1 ≤ p.2} :=
  convexOn_iff_convex_epigraph_ite.1 Real.strictConcaveOn_sqrt.concaveOn.neg

/-- The directional derivative of `negSqrt` at `0` in the direction `1` is `⊥`. -/
theorem dirDeriv_negSqrt_one : dirDeriv negSqrt 0 1 = ⊥ := by
  refine (EReal.eq_bot_iff_forall_lt _).2 fun y ↦ ?_
  -- At `t = s⁻²` the difference quotient is `-s`.
  set s : ℝ := |y| + 1
  have hs : 0 < s := by positivity
  have ht : 0 < (s⁻¹) ^ 2 := by positivity
  refine (dirDeriv_le ht).trans_lt ?_
  rw [zero_add, smul_eq_mul, mul_one, negSqrt_zero, sub_zero, negSqrt_of_nonneg ht.le,
    Real.sqrt_sq (inv_pos.2 hs).le, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
  have h : ((s⁻¹) ^ 2)⁻¹ * -s⁻¹ = -s := by field_simp
  rw [h]
  linarith [neg_abs_le y, show s = |y| + 1 from rfl]

/-- The directional derivative of `negSqrt` at `0` in the direction `-1` is `⊤`: the ray misses the
effective domain. -/
theorem dirDeriv_negSqrt_neg_one : dirDeriv negSqrt 0 (-1) = ⊤ := by
  by_contra h
  obtain ⟨t, ht, htop⟩ := (dirDeriv_ne_top_iff_exists (by simp) (by simp)).1 h
  exact htop (negSqrt_of_neg (by simpa using ht))

/-- The directional derivative of the convex function `negSqrt` at `0` is not subadditive: it is
`0` in the direction `1 + -1`, but the sum of its values at `1` and `-1` is `⊥`. -/
theorem not_dirDeriv_negSqrt_add_le :
    ¬ dirDeriv negSqrt 0 (1 + -1) ≤ dirDeriv negSqrt 0 1 + dirDeriv negSqrt 0 (-1) := by
  rw [dirDeriv_negSqrt_one, EReal.bot_add, add_neg_cancel, dirDeriv_zero (by simp) (by simp)]
  simp

/-- The convex function `negSqrt` is finite at `0` but has no subgradient there. -/
theorem subdifferential_negSqrt_zero :
    subdifferential (LinearMap.mul ℝ ℝ) negSqrt 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy ↦ ?_
  have h := (mem_subdifferential_iff_forall_le_dirDeriv _).1 hy 1
  rw [dirDeriv_negSqrt_one, le_bot_iff] at h
  exact EReal.coe_ne_bot _ h

end TauCeti.Examples.DirectionalDerivative
