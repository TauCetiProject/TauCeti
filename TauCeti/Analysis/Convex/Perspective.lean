/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Monotonicity of a convex perspective

For a convex function vanishing at zero, the perspective `s ↦ s * Φ (P / s)` is
nonincreasing on the positive half-line when `P ≥ 0`. This scalar comparison allows an
upper bound on a reciprocal-gradient integral to be substituted into a level-set Jensen
inequality.

For a convex function `L` on a real vector space, the action `s L (s⁻¹ v)` of crossing a
displacement `v` in time `s` is subadditive along a constant velocity.

## Main statements

* `ConvexOn.antitoneOn_mul_map_div`: monotonicity of the perspective in its denominator.
* `ConvexOn.add_mul_inv_smul_add_smul_le`: subadditivity of the action along a constant velocity.

## References

* G. Bianchi, R. J. Gardner, P. Gronchi, M. Kiderlen,
  *The Pólya–Szegő inequality for smoothing rearrangements*, Theorem 5.8.
-/

public section

open Set

namespace ConvexOn

/-- The perspective of a convex function vanishing at zero is nonincreasing in its
positive denominator, for a fixed nonnegative numerator. No monotonicity of `Φ` is needed. -/
theorem antitoneOn_mul_map_div {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Ici 0) Φ)
    (hΦ0 : Φ 0 = 0) {P : ℝ} (hP : 0 ≤ P) :
    AntitoneOn (fun s : ℝ ↦ s * Φ (P / s)) (Ioi 0) := by
  intro s hs t ht hst
  have hzero : (0 : ℝ) ∈ Ici 0 := le_rfl
  have hdiv : P / s ∈ Ici 0 := div_nonneg hP hs.le
  have hcoeff : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one₀ ht).mpr hst)
  have h := hΦ.2 hzero hdiv hcoeff
    (div_nonneg hs.le ht.le) (sub_add_cancel 1 (s / t))
  simp only [smul_eq_mul, mul_zero, zero_add, hΦ0] at h
  have heq : s / t * (P / s) = P / t := by field_simp [ne_of_gt hs]
  rw [heq] at h
  calc
    t * Φ (P / t) ≤ t * (s / t * Φ (P / s)) := mul_le_mul_of_nonneg_left h ht.le
    _ = s * Φ (P / s) := by field_simp [ne_of_gt ht]

/-- For a convex function `L`, the action `s L (s⁻¹ v)` of crossing a displacement `v` in time `s`
is subadditive along a constant velocity: crossing `v + h w` in time `t + h` costs at most crossing
`v` in time `t` and then moving at velocity `w` for time `h ≥ 0`. -/
theorem add_mul_inv_smul_add_smul_le {E : Type*} [AddCommGroup E] [Module ℝ E] {L : E → ℝ}
    (hLc : ConvexOn ℝ univ L) {t h : ℝ} (ht : 0 < t) (hh : 0 ≤ h) (v w : E) :
    (t + h) * L ((t + h)⁻¹ • (v + h • w)) ≤ t * L (t⁻¹ • v) + h * L w := by
  have hth : 0 < t + h := add_pos_of_pos_of_nonneg ht hh
  -- The velocity `(t + h)⁻¹ (v + h w)` is the convex combination of the velocity `t⁻¹ v`, with
  -- weight `t / (t + h)`, and of `w`.
  have hcomb : (t + h)⁻¹ • (v + h • w) = (t / (t + h)) • (t⁻¹ • v) + (h / (t + h)) • w := by
    match_scalars <;> field_simp
  have hconv := hLc.2 (mem_univ (t⁻¹ • v)) (mem_univ w) (div_nonneg ht.le hth.le)
    (div_nonneg hh hth.le) (by rw [← add_div, div_self hth.ne'])
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv
  exact (mul_le_mul_of_nonneg_left hconv hth.le).trans_eq (by field_simp)

end ConvexOn
