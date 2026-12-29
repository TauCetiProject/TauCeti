/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Group.Quotient

/-!
# Lipschitz maps and multiples of small points of the circle

On `AddCircle p` the norm is the distance to the nearest multiple of the period, so for `p ≠ 0` it
is at most `|p| / 2`. Multiplying a point `x` by `n` multiplies its norm by `n` as long as
`n * ‖x‖` stays at most `|p| / 2`. Consequently, if `x ≠ 0` and `2 ^ n • x = 0`, the repeated
doublings of `x` cannot all stay small: some `2 ^ k • x` with `k < n` has norm at least `|p| / 4`.
This is the expansion estimate behind the topological entropy of the doubling map. Conversely,
every point `x` is `n` times a point of norm `‖x‖ / n`, so a step of length at most `n t` on the
circle is `n` times a step of length at most `t`. The norm lifts to a `1`-Lipschitz function on
`ℝ`, and the circle has diameter `|p| / 2`.

## Main results

* `AddCircle.exists_coe_eq_and_abs_eq_norm`: every point has a real representative whose
  absolute value equals the circle norm, by Mathlib's `AddCircle.norm_eq`.
* `AddCircle.dist_coe_eq_abs_sub_iff`: for `p ≠ 0`, the distance of two reals on the circle is
  `|x - y|` exactly when `|x - y| ≤ |p| / 2`.
* `AddCircle.diam_univ`: the diameter of `AddCircle p` is `|p| / 2`.
* `AddCircle.lipschitzWith_coe`: the projection of `ℝ` onto the circle is `1`-Lipschitz.
* `AddCircle.lipschitzWith_comp_coe_iff`: a function on the circle is `C`-Lipschitz exactly when
  its lift to `ℝ` is.
* `AddCircle.lipschitzWith_of_lift`: a Lipschitz lift gives a map between additive circles
  with the same Lipschitz constant.
* `AddCircle.lipschitzWith_norm_coe`: `x ↦ ‖(x : AddCircle p)‖` is `1`-Lipschitz on `ℝ`.
* `AddCircle.exists_nsmul_eq_and_norm_eq_div`: every point `x` is `n • y` with `‖y‖ = ‖x‖ / n`.
* `AddCircle.exists_abs_lt_and_eq_add_of_dist_lt`: a point within distance `ε` of `y` is `y + e`
  for a real `e` with `|e| < ε`.
* `AddCircle.norm_nsmul_of_mul_norm_le`: `‖n • x‖ = n * ‖x‖` when `n * ‖x‖ ≤ |p| / 2`.
* `AddCircle.norm_two_pow_nsmul_of_forall_le`: `‖2 ^ k • x‖ = 2 ^ k * ‖x‖` when all `‖2 ^ j • x‖`
  with `j < k` are at most `|p| / 4`.
* `AddCircle.exists_le_norm_two_pow_nsmul`: a nonzero point killed by `2 ^ n` has a multiple
  `2 ^ k • x`, `k < n`, of norm at least `|p| / 4`.
-/

public section

namespace AddCircle

variable {p : ℝ}

/-- Every point on the circle has a real representative of minimal absolute value. -/
theorem exists_coe_eq_and_abs_eq_norm (x : AddCircle p) :
    ∃ t : ℝ, (t : AddCircle p) = x ∧ |t| = ‖x‖ := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨y - round (p⁻¹ * y) * p, ?_, (norm_eq p).symm⟩
  rw [coe_sub, sub_eq_self, coe_eq_zero_iff]
  exact ⟨round (p⁻¹ * y), zsmul_eq_mul _ _⟩

/-- For `p ≠ 0`, the distance between the classes of two reals `x` and `y` on the circle of period
`p` is `|x - y|` exactly when `|x - y| ≤ |p| / 2`. For `p = 0` the distance is always `|x - y|`. -/
theorem dist_coe_eq_abs_sub_iff (hp : p ≠ 0) {x y : ℝ} :
    dist (x : AddCircle p) y = |x - y| ↔ |x - y| ≤ |p| / 2 := by
  rw [dist_eq_norm, ← coe_sub, norm_coe_eq_abs_iff p hp]

/-- The circle of period `p` has diameter `|p| / 2`. For `p = 0` it is a copy of `ℝ`, which is
unbounded, and both sides are `0`. -/
@[simp]
theorem diam_univ (p : ℝ) : Metric.diam (Set.univ : Set (AddCircle p)) = |p| / 2 := by
  rcases eq_or_ne p 0 with rfl | hp
  · have h : Isometry ((↑) : ℝ → AddCircle (0 : ℝ)) := Isometry.of_dist_eq fun x y ↦ by
      rw [dist_eq_norm, ← coe_sub, norm_eq_of_zero, Real.dist_eq]
    rw [← QuotientAddGroup.mk_surjective.range_eq, h.diam_range, Metric.diam_univ_of_noncompact,
      abs_zero, zero_div]
  · have hle (x : AddCircle p) : ‖x‖ ≤ |p| / 2 := norm_le_half_period p hp
    refine le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ ↦ ?_) ?_
    · exact dist_eq_norm x y ▸ hle (x - y)
    · rw [← norm_half_period_eq p, ← dist_zero_right]
      exact Metric.dist_le_diam_of_mem (isBounded_iff_forall_norm_le.2 ⟨_, fun x _ ↦ hle x⟩)
        (Set.mem_univ _) (Set.mem_univ _)

/-- The projection of `ℝ` onto the circle of period `p` is `1`-Lipschitz. -/
theorem lipschitzWith_coe : LipschitzWith 1 ((↑) : ℝ → AddCircle p) :=
  QuotientAddGroup.lipschitzWith_mk

/-- A function on the circle of period `p` is `C`-Lipschitz for the quotient metric exactly when its
lift to `ℝ` is `C`-Lipschitz. -/
theorem lipschitzWith_comp_coe_iff {X : Type*} [PseudoEMetricSpace X] {φ : AddCircle p → X}
    {C : NNReal} : LipschitzWith C (fun x : ℝ ↦ φ x) ↔ LipschitzWith C φ := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ mul_one C ▸ h.comp lipschitzWith_coe⟩
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  -- Lift the difference by a shortest representative, so the distance is preserved.
  obtain ⟨t, ht, hnorm⟩ := (x - (y : AddCircle p)).exists_coe_eq_and_abs_eq_norm
  have hx : ((t + y : ℝ) : AddCircle p) = x := by rw [coe_add, ht, sub_add_cancel]
  have hd : edist (t + y) y = edist x (y : AddCircle p) := by
    rw [edist_dist, edist_dist, dist_eq_norm x, ← hnorm, dist_eq_norm, add_sub_cancel_right,
      Real.norm_eq_abs]
  have h' : edist (φ (t + y : ℝ)) (φ y) ≤ C * edist (t + y) y := h (t + y) y
  rwa [hx, hd] at h'

/-- A map between additive circles with a `C`-Lipschitz lift is `C`-Lipschitz for the quotient
metrics. The source and target periods may differ or vanish. -/
theorem lipschitzWith_of_lift {q : ℝ} {φ : AddCircle p → AddCircle q} {F : ℝ → ℝ} {C : NNReal}
    (hL : LipschitzWith C F) (hφ : ∀ x : ℝ, φ x = F x) : LipschitzWith C φ :=
  lipschitzWith_comp_coe_iff.1 <| by
    rw [funext hφ, ← one_mul C]
    exact lipschitzWith_coe.comp hL

/-- The norm of `AddCircle p` lifts to a `1`-Lipschitz function on `ℝ`. -/
theorem lipschitzWith_norm_coe : LipschitzWith 1 fun x : ℝ ↦ ‖(x : AddCircle p)‖ := by
  rw [← one_mul (1 : NNReal)]
  exact lipschitzWith_one_norm.comp lipschitzWith_coe

/-- A point of the circle within distance `ε` of `y` is `y + e` for a real `e` with `|e| < ε`. -/
theorem exists_abs_lt_and_eq_add_of_dist_lt {x y : AddCircle p} {ε : ℝ} (h : dist x y < ε) :
    ∃ e : ℝ, |e| < ε ∧ x = y + e := by
  obtain ⟨e, he, hn⟩ := (x - y).exists_coe_eq_and_abs_eq_norm
  exact ⟨e, by rwa [hn, ← dist_eq_norm], by rw [he, add_sub_cancel]⟩

/-- Every point `x` of the circle is `n` times a point of norm `‖x‖ / n`, for `n ≠ 0`: divide a
representative of minimal absolute value by `n`. -/
theorem exists_nsmul_eq_and_norm_eq_div (x : AddCircle p) {n : ℕ} (hn : n ≠ 0) :
    ∃ y : AddCircle p, n • y = x ∧ ‖y‖ = ‖x‖ / n := by
  obtain ⟨t, rfl, ht⟩ := x.exists_coe_eq_and_abs_eq_norm
  have hmul : n • ((t / n : ℝ) : AddCircle p) = t := by
    rw [← coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]
  refine ⟨_, hmul, le_antisymm ?_ (TauCeti.norm_div_le_of_nsmul_eq hmul)⟩
  refine QuotientAddGroup.norm_mk_le_norm.trans_eq ?_
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, ht]

/-- Multiplying a point `x` of the circle by `n` multiplies its norm by `n`, as long as
`n * ‖x‖` is at most half the period. -/
theorem norm_nsmul_of_mul_norm_le {x : AddCircle p} {n : ℕ} (h : n * ‖x‖ ≤ |p| / 2) :
    ‖n • x‖ = n * ‖x‖ := by
  obtain ⟨s, hs, hnorm⟩ := x.exists_coe_eq_and_abs_eq_norm
  have habs : |(n : ℝ) * s| = n * |s| := by rw [abs_mul, Nat.abs_cast]
  rw [← hnorm, ← habs] at h
  rw [← hnorm, ← habs, ← hs, ← coe_nsmul, nsmul_eq_mul]
  rcases eq_or_ne p 0 with rfl | hp
  · exact norm_eq_of_zero
  · exact (norm_coe_eq_abs_iff p hp).mpr h

/-- Doubling a point `x` of the circle `k` times multiplies its norm by `2 ^ k`, as long as the
norms before the last doubling are at most a quarter of the period. -/
theorem norm_two_pow_nsmul_of_forall_le {x : AddCircle p} {k : ℕ}
    (h : ∀ j < k, ‖2 ^ j • x‖ ≤ |p| / 4) : ‖2 ^ k • x‖ = 2 ^ k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_nsmul, norm_nsmul_of_mul_norm_le (by push_cast; linarith [h k (by omega)]),
      ih fun j hj ↦ h j (by omega)]
    push_cast
    ring

/-- If `x ≠ 0` and `2 ^ n • x = 0`, then some `2 ^ k • x` with `k < n` has norm at least a
quarter of the period. -/
theorem exists_le_norm_two_pow_nsmul {x : AddCircle p} (hx : x ≠ 0) {n : ℕ}
    (hn : 2 ^ n • x = 0) : ∃ k < n, |p| / 4 ≤ ‖2 ^ k • x‖ := by
  by_contra! h
  have := norm_two_pow_nsmul_of_forall_le fun j hj ↦ (h j hj).le
  rw [hn, norm_zero] at this
  exact hx (norm_eq_zero.mp
    ((mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero n two_ne_zero)))

end AddCircle
