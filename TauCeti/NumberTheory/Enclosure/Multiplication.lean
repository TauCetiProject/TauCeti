/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Enclosure.Padic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Analysis.Normed.Group.Ultra

/-!
# Products of rational-centred p-adic enclosures

To read a valuation from an approximation one needs the absolute precision to exceed the
valuation. For an enclosure with centre `c` and precision `N`, the normalized valuation `v`
is the least order allowed by the ball, even when the ball contains zero. Thus `N - v`
counts the available digits of the unit part, with zero digits in the latter case.

`TauCeti.PadicEnclosure.mul` multiplies centres, adds normalized valuations and retains the
smaller number of digits. The resulting ball is exactly the set of products of independent
choices from the two balls (`TauCeti.PadicEnclosure.closedBall_mul_closedBall`). In particular,
a product certifies its valuation precisely when both factors do.

For the use of such valuations in Thue–Mahler equations see N. Tzanakis and B. M. M. de Weger,
*How to explicitly solve a Thue–Mahler equation*, Compositio Math. 84 (1992), §4, pp. 227–228.
-/

public section

open Metric
open scoped Pointwise

namespace TauCeti.PadicEnclosure

variable {p : ℕ} [hp : Fact p.Prime] {x y : ℚ_[p]}

/-- The norm bound from the normalized record is attained somewhere in the ball, even when
the centre is zero. -/
theorem exists_mem_closedBall_norm_eq (E : PadicEnclosure p x) :
    ∃ u ∈ closedBall (E.center : ℚ_[p]) ((p : ℝ) ^ (-E.prec)),
      ‖u‖ = (p : ℝ) ^ (-E.normalizedVal) := by
  rw [E.zpow_neg_normalizedVal]
  rcases le_total ‖(E.center : ℚ_[p])‖ ((p : ℝ) ^ (-E.prec)) with h | h
  · have h0 : (0 : ℚ_[p]) ∈ closedBall (E.center : ℚ_[p]) ((p : ℝ) ^ (-E.prec)) := by
      simpa [Metric.mem_closedBall] using h
    rw [IsUltrametricDist.closedBall_eq_of_mem h0, max_eq_right h]
    exact ⟨(p : ℚ_[p]) ^ E.prec, mem_closedBall_zero_iff.mpr (Padic.norm_p_zpow _).le,
      Padic.norm_p_zpow _⟩
  · exact ⟨_, mem_closedBall_self (zpow_nonneg (Nat.cast_nonneg p) _), (max_eq_left h).symm⟩

private theorem mul_mem_closedBall (E : PadicEnclosure p x) (F : PadicEnclosure p y)
    {u w : ℚ_[p]} (hu : u ∈ closedBall (E.center : ℚ_[p]) ((p : ℝ) ^ (-E.prec)))
    (hw : w ∈ closedBall (F.center : ℚ_[p]) ((p : ℝ) ^ (-F.prec))) :
    u * w ∈ closedBall ((E.center : ℚ_[p]) * F.center)
      ((p : ℝ) ^ (-min (E.normalizedVal + F.prec) (E.prec + F.normalizedVal))) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp0 := (zero_lt_one.trans hp1).ne'
  rw [Metric.mem_closedBall, dist_eq_norm] at hu hw
  have hu' : ‖u‖ ≤ (p : ℝ) ^ (-E.normalizedVal) := by
    rw [E.zpow_neg_normalizedVal, ← IsUltrametricDist.max_norm_eq_of_norm_sub_le hu]
    exact le_max_left _ _
  have hd : ‖(F.center : ℚ_[p])‖ ≤ (p : ℝ) ^ (-F.normalizedVal) := by
    rw [F.zpow_neg_normalizedVal]
    exact le_max_left _ _
  rw [Metric.mem_closedBall, ← max_neg_neg, (zpow_right_mono₀ hp1.le).map_max]
  refine (IsUltrametricDist.dist_triangle_max _ (u * F.center) _).trans (max_le_max ?_ ?_)
  · rw [dist_eq_norm, ← mul_sub, norm_mul, neg_add, zpow_add₀ hp0]
    exact mul_le_mul hu' hw (norm_nonneg _) (zpow_nonneg (Nat.cast_nonneg p) _)
  · rw [dist_eq_norm, ← sub_mul, norm_mul, neg_add, zpow_add₀ hp0]
    exact mul_le_mul hu hd (norm_nonneg _) (zpow_nonneg (Nat.cast_nonneg p) _)

-- When the second factor has at most as many relative digits as the first, multiplying
-- its ball by a single first factor of maximal norm gives the entire product ball.
private theorem closedBall_subset_mul (E : PadicEnclosure p x) (F : PadicEnclosure p y)
    (h : E.normalizedVal + F.prec ≤ E.prec + F.normalizedVal) :
    closedBall ((E.center : ℚ_[p]) * F.center) ((p : ℝ) ^ (-(E.normalizedVal + F.prec))) ⊆
      closedBall (E.center : ℚ_[p]) ((p : ℝ) ^ (-E.prec)) *
        closedBall (F.center : ℚ_[p]) ((p : ℝ) ^ (-F.prec)) := by
  obtain ⟨u, hu, hnorm⟩ := E.exists_mem_closedBall_norm_eq
  have hr := zpow_nonneg (Nat.cast_nonneg (α := ℝ) p) (-F.prec)
  have hmem := E.mul_mem_closedBall F hu (mem_closedBall_self hr)
  rw [min_eq_left h] at hmem
  have heq := smul_closedBall u (F.center : ℚ_[p]) hr
  rw [smul_eq_mul, hnorm, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), ← neg_add] at heq
  rw [IsUltrametricDist.closedBall_eq_of_mem hmem, ← heq]
  exact Set.smul_set_subset_smul hu

/-- The pointwise product of the two closed balls has centre the product of the centres.
Its precision is the minimum of the two input precisions shifted by the other ball's
normalized valuation. -/
theorem closedBall_mul_closedBall (E : PadicEnclosure p x) (F : PadicEnclosure p y) :
    closedBall (E.center : ℚ_[p]) ((p : ℝ) ^ (-E.prec)) *
        closedBall (F.center : ℚ_[p]) ((p : ℝ) ^ (-F.prec)) =
      closedBall ((E.center : ℚ_[p]) * F.center)
        ((p : ℝ) ^ (-min (E.normalizedVal + F.prec) (E.prec + F.normalizedVal))) := by
  refine Set.Subset.antisymm (Set.mul_subset_iff.mpr fun _ hu _ hw =>
    E.mul_mem_closedBall F hu hw) ?_
  rcases le_total (E.normalizedVal + F.prec) (E.prec + F.normalizedVal) with h | h
  · rw [min_eq_left h]
    exact E.closedBall_subset_mul F h
  · rw [min_eq_right h, mul_comm, mul_comm (closedBall _ _), add_comm]
    exact F.closedBall_subset_mul E (by omega)

/-- The enclosure of a product given by the exact product of the input balls. -/
noncomputable def mul (E : PadicEnclosure p x) (F : PadicEnclosure p y) :
    PadicEnclosure p (x * y) where
  center := E.center * F.center
  prec := min (E.normalizedVal + F.prec) (E.prec + F.normalizedVal)
  norm_sub_le := by
    rw [Rat.cast_mul, ← dist_eq_norm, ← Metric.mem_closedBall, ← E.closedBall_mul_closedBall F]
    exact Set.mul_mem_mul E.mem_closedBall F.mem_closedBall

@[simp]
theorem mul_center (E : PadicEnclosure p x) (F : PadicEnclosure p y) :
    (E.mul F).center = E.center * F.center :=
  (rfl)

@[simp]
theorem mul_prec (E : PadicEnclosure p x) (F : PadicEnclosure p y) :
    (E.mul F).prec = min (E.normalizedVal + F.prec) (E.prec + F.normalizedVal) :=
  (rfl)

/-- Normalized valuations add under multiplication, including for balls containing zero. -/
@[simp]
theorem normalizedVal_mul (E : PadicEnclosure p x) (F : PadicEnclosure p y) :
    (E.mul F).normalizedVal = E.normalizedVal + F.normalizedVal := by
  have hE := E.normalizedVal_le_prec
  have hF := F.normalizedVal_le_prec
  by_cases hc : E.center = 0
  · rw [normalizedVal_of_center_eq_zero _ (by simp [hc]), mul_prec]
    have := E.normalizedVal_of_center_eq_zero hc
    omega
  by_cases hd : F.center = 0
  · rw [normalizedVal_of_center_eq_zero _ (by simp [hd]), mul_prec]
    have := F.normalizedVal_of_center_eq_zero hd
    omega
  rw [normalizedVal_of_center_ne_zero _ (by simp [hc, hd])]
  simp only [mul_center, padicValRat.mul hc hd, mul_prec,
    E.normalizedVal_of_center_ne_zero hc, F.normalizedVal_of_center_ne_zero hd]
  omega

/-- A product enclosure certifies a valuation if and only if both inputs do. -/
theorem normalizedVal_mul_lt_prec_iff (E : PadicEnclosure p x) (F : PadicEnclosure p y) :
    (E.mul F).normalizedVal < (E.mul F).prec ↔
      E.normalizedVal < E.prec ∧ F.normalizedVal < F.prec := by
  simp [lt_min_iff, and_comm]

end TauCeti.PadicEnclosure
