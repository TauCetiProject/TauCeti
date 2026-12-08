/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Bounds.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Balancing a decreasing and an increasing power

For `A, B ≥ 0` and exponents `u, w > 0`, the function `x ↦ A x ^ (-u) + B x ^ w` on `(0, ∞)` has
infimum

`(u + w) (A / w) ^ (w / (u + w)) (B / u) ^ (u / (u + w))`.

This is the optimal choice of a scale parameter in estimates that trade a negative power of the
scale against a positive one, such as the splitting height in Marcinkiewicz interpolation.

The lower bound is the weighted inequality of arithmetic and geometric means with weights
`w / (u + w)` and `u / (u + w)`, applied to `(u + w) (A / w) x ^ (-u)` and `(u + w) (B / u) x ^ w`:
in the weighted geometric mean the powers of `x` cancel. For `A, B > 0` the bound is attained
at `x = ((A / w) / (B / u)) ^ (1 / (u + w))`. If `A = 0` or `B = 0` the infimum is `0`, approached
as `x → 0` or `x → ∞`.

## Main results

* `Real.mul_rpow_mul_rpow_le_mul_rpow_neg_add_mul_rpow`: the lower bound at every `x > 0`.
* `Real.exists_mul_rpow_neg_add_mul_rpow_eq`: for `A, B > 0` the lower bound is attained.
* `Real.isGLB_mul_rpow_neg_add_mul_rpow`, `Real.iInf_mul_rpow_neg_add_mul_rpow`: the value is the
  infimum over `x > 0`.
-/

public section

namespace Real

open Set Filter Topology

variable {A B u w x : ℝ}

/-- **Balancing two powers, lower bound.** For `A, B ≥ 0`, `u, w > 0` and `x > 0`,
`(u + w) (A / w) ^ (w / (u + w)) (B / u) ^ (u / (u + w)) ≤ A x ^ (-u) + B x ^ w`. -/
theorem mul_rpow_mul_rpow_le_mul_rpow_neg_add_mul_rpow (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 < u)
    (hw : 0 < w) (hx : 0 < x) :
    (u + w) * (A / w) ^ (w / (u + w)) * (B / u) ^ (u / (u + w)) ≤ A * x ^ (-u) + B * x ^ w := by
  have huw : 0 < u + w := add_pos hu hw
  have hαβ : w / (u + w) + u / (u + w) = 1 := by field_simp; ring
  -- The weighted AM-GM inequality for `(u + w) (A / w) x ^ (-u)` and `(u + w) (B / u) x ^ w`.
  have h := geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
    (by positivity : 0 ≤ (u + w) * (A / w) * x ^ (-u))
    (by positivity : 0 ≤ (u + w) * (B / u) * x ^ w) hαβ
  -- In the geometric mean the powers of `u + w` combine to `u + w` and those of `x` cancel.
  have hgeom : ((u + w) * (A / w) * x ^ (-u)) ^ (w / (u + w)) *
      ((u + w) * (B / u) * x ^ w) ^ (u / (u + w)) =
        (u + w) ^ (w / (u + w) + u / (u + w)) * (A / w) ^ (w / (u + w)) *
          (B / u) ^ (u / (u + w)) * x ^ (-u * (w / (u + w)) + w * (u / (u + w))) := by
    rw [mul_rpow (by positivity) (by positivity), mul_rpow huw.le (by positivity),
      mul_rpow (by positivity) (by positivity), mul_rpow huw.le (by positivity),
      ← rpow_mul hx.le, ← rpow_mul hx.le, rpow_add huw, rpow_add hx]
    ring
  have hx0 : -u * (w / (u + w)) + w * (u / (u + w)) = 0 := by ring
  rw [hgeom, hαβ, hx0, rpow_one, rpow_zero, mul_one] at h
  refine h.trans_eq ?_
  field_simp

/-- **Balancing two powers, attainment.** For `A, B > 0` and `u, w > 0` some `x > 0` attains
`A x ^ (-u) + B x ^ w = (u + w) (A / w) ^ (w / (u + w)) (B / u) ^ (u / (u + w))`, namely
`x = ((A / w) / (B / u)) ^ (1 / (u + w))`. -/
theorem exists_mul_rpow_neg_add_mul_rpow_eq (hA : 0 < A) (hB : 0 < B) (hu : 0 < u)
    (hw : 0 < w) : ∃ x, 0 < x ∧
      A * x ^ (-u) + B * x ^ w = (u + w) * (A / w) ^ (w / (u + w)) * (B / u) ^ (u / (u + w)) := by
  set a := A / w
  set b := B / u
  have ha : 0 < a := div_pos hA hw
  have hb : 0 < b := div_pos hB hu
  set α := w / (u + w)
  set β := u / (u + w)
  have hαβ : α + β = 1 := by simp only [α, β]; field_simp; ring
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  refine ⟨(a / b) ^ (1 / (u + w)), by positivity, ?_⟩
  have hxu : ((a / b) ^ (1 / (u + w))) ^ (-u) = a ^ (-β) * b ^ β := by
    rw [← rpow_mul (div_pos ha hb).le, show 1 / (u + w) * -u = -β by simp only [β]; ring,
      div_rpow ha.le hb.le, rpow_neg hb.le, div_inv_eq_mul]
  have hxw : ((a / b) ^ (1 / (u + w))) ^ w = a ^ α * b ^ (-α) := by
    rw [← rpow_mul (div_pos ha hb).le, show 1 / (u + w) * w = α by simp only [α]; ring,
      div_rpow ha.le hb.le, rpow_neg hb.le, div_eq_mul_inv]
  -- `a · a ^ (-β) = a ^ α` and `b · b ^ (-α) = b ^ β`, since `α + β = 1`.
  have haα : a * a ^ (-β) = a ^ α := by
    rw [← rpow_one_add' ha.le (by linarith), show 1 + -β = α by linarith]
  have hbβ : b * b ^ (-α) = b ^ β := by
    rw [← rpow_one_add' hb.le (by linarith), show 1 + -α = β by linarith]
  calc A * ((a / b) ^ (1 / (u + w))) ^ (-u) + B * ((a / b) ^ (1 / (u + w))) ^ w
      = w * (a * a ^ (-β)) * b ^ β + u * (b * b ^ (-α)) * a ^ α := by
        rw [hxu, hxw, show A = w * a by simp only [a]; field_simp,
          show B = u * b by simp only [b]; field_simp]
        ring
    _ = (u + w) * a ^ α * b ^ β := by rw [haα, hbβ]; ring

/-- **Balancing two powers.** For `A, B ≥ 0` and `u, w > 0`, the greatest lower bound of
`A x ^ (-u) + B x ^ w` over `x > 0` is `(u + w) (A / w) ^ (w / (u + w)) (B / u) ^ (u / (u + w))`.
It is attained when `A, B > 0` (`Real.exists_mul_rpow_neg_add_mul_rpow_eq`); if `A = 0` or `B = 0`
it is `0`. -/
theorem isGLB_mul_rpow_neg_add_mul_rpow (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 < u) (hw : 0 < w) :
    IsGLB ((fun x ↦ A * x ^ (-u) + B * x ^ w) '' Ioi 0)
      ((u + w) * (A / w) ^ (w / (u + w)) * (B / u) ^ (u / (u + w))) := by
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mul_rpow_mul_rpow_le_mul_rpow_neg_add_mul_rpow hA hB hu hw hx
  have hle : ∀ x, 0 < x → m ≤ A * x ^ (-u) + B * x ^ w := fun x hx ↦ hm ⟨x, hx, rfl⟩
  rcases hA.eq_or_lt with rfl | hA'
  · -- For `A = 0` the value is `0`, the limit of `B x ^ w` as `x → 0⁺`.
    rw [zero_div, zero_rpow (by positivity), mul_zero, zero_mul]
    have ht : Tendsto (fun x : ℝ ↦ 0 * x ^ (-u) + B * x ^ w) (𝓝[>] 0) (𝓝 0) := by
      have h0 := ((continuousAt_rpow_const 0 w (Or.inr hw.le)).tendsto.const_mul B).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [zero_rpow hw.ne'] using h0
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall hle)
  rcases hB.eq_or_lt with rfl | hB'
  · -- For `B = 0` the value is `0`, the limit of `A x ^ (-u)` as `x → ∞`.
    rw [zero_div, zero_rpow (by positivity), mul_zero]
    have ht : Tendsto (fun x : ℝ ↦ A * x ^ (-u) + 0 * x ^ w) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hu).const_mul A
    exact ge_of_tendsto ht ((eventually_gt_atTop 0).mono hle)
  obtain ⟨x, hx, hxeq⟩ := exists_mul_rpow_neg_add_mul_rpow_eq hA' hB' hu hw
  exact hxeq ▸ hle x hx

/-- **Balancing two powers, infimum form.** For `A, B ≥ 0` and `u, w > 0`,
`⨅ x > 0, (A x ^ (-u) + B x ^ w) = (u + w) (A / w) ^ (w / (u + w)) (B / u) ^ (u / (u + w))`. -/
theorem iInf_mul_rpow_neg_add_mul_rpow (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 < u) (hw : 0 < w) :
    ⨅ x : Ioi (0 : ℝ), (A * (x : ℝ) ^ (-u) + B * (x : ℝ) ^ w) =
      (u + w) * (A / w) ^ (w / (u + w)) * (B / u) ^ (u / (u + w)) :=
  (isGLB_mul_rpow_neg_add_mul_rpow hA hB hu hw).ciInf_set_eq nonempty_Ioi

end Real
