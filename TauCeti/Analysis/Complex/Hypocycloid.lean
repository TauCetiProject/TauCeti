/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.JordanCurve.Basic
import TauCeti.Analysis.RCLike.UnitBall
import TauCeti.Analysis.Normed.Field.Lipschitz
import Mathlib.Tactic.Ring

/-!
# Hypocycloids

For `3 ≤ n`, the hypocycloid map is injective on the closed exterior of the unit disc
and maps the unit circle to a Jordan curve.

On this exterior the inverse power term strictly decreases distances.
The strict inequality already holds for the normalized
square map on the closed disc, by the parallelogram law.
-/

public section

namespace TauCeti

/-- The exterior map whose boundary values trace the standard hypocycloid
with `n` cusps when `3 ≤ n`. -/
noncomputable def hypocycloidMap (n : ℕ) (z : ℂ) : ℂ :=
  z + z ^ ((1 : ℤ) - n) / ((n : ℂ) - 1)

/-- The formula for the exterior map. -/
theorem hypocycloidMap_def (n : ℕ) (z : ℂ) :
    hypocycloidMap n z = z + z ^ ((1 : ℤ) - n) / ((n : ℂ) - 1) := by
  rw [hypocycloidMap]

/-- The boundary image, a hypocycloid with `n` cusps when `3 ≤ n`. -/
noncomputable def hypocycloid (n : ℕ) : Set ℂ :=
  hypocycloidMap n '' Metric.sphere 0 1

/-- The hypocycloid is the image of the unit circle. -/
theorem hypocycloid_def (n : ℕ) :
    hypocycloid n = hypocycloidMap n '' Metric.sphere 0 1 := by
  rw [hypocycloid]

/-- Membership amounts to having a unit-norm preimage. -/
theorem mem_hypocycloid_iff {n : ℕ} {w : ℂ} :
    w ∈ hypocycloid n ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ hypocycloidMap n z = w := by
  simp only [hypocycloid_def, Set.mem_image, Metric.mem_sphere, dist_zero_right]

/-- For `3 ≤ n`, the exterior map is injective up to and including the unit circle. -/
theorem hypocycloidMap_injOn {n : ℕ} (hn : 3 ≤ n) :
    Set.InjOn (hypocycloidMap n) {z | 1 ≤ ‖z‖} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro z hz w hw he
  simp only [Set.mem_ofPred_eq] at hz hw
  by_contra hne
  have hi : ‖z⁻¹ - w⁻¹‖ ≤ ‖z - w‖ := by
    simpa only [one_pow, one_div] using norm_sq_div_sub_sq_div_le
      (c := (1 : ℂ)) (x := z) (y := w) (by simpa using hz) (by simpa using hw)
  have h := RCLike.norm_pow_sub_pow_lt (x := z⁻¹) (y := w⁻¹)
    (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz)
    (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw)
    (inv_injective.ne hne) (by omega : 2 ≤ m)
  have he' : z⁻¹ ^ m - w⁻¹ ^ m = (w - z) * m := by
    rw [← div_eq_iff (by exact_mod_cast (by omega : m ≠ 0) : (m : ℂ) ≠ 0), sub_div]
    simp only [hypocycloidMap_def, Nat.cast_succ, add_sub_cancel_right,
      show (1 : ℤ) - (m + 1) = -m by ring, zpow_neg, zpow_natCast, inv_pow] at he ⊢
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ z]
    exact he
  rw [he', norm_mul, norm_sub_rev w z, Complex.norm_natCast, mul_comm] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))

/-- For at least three cusps the standard hypocycloid is a Jordan curve. -/
theorem hypocycloid_isJordanCurve {n : ℕ} (hn : 3 ≤ n) : IsJordanCurve (hypocycloid n) := by
  rw [hypocycloid_def]
  apply (isJordanCurve_sphere (0 : ℂ) zero_lt_one).image
  · refine continuousOn_id.add ((continuousOn_id.zpow₀ _ ?_).div_const _)
    exact fun _ hz => Or.inl (Metric.ne_of_mem_sphere hz one_ne_zero)
  · exact (hypocycloidMap_injOn hn).mono fun z hz =>
      le_of_eq (by simpa only [dist_zero_right] using (Metric.mem_sphere.mp hz).symm)

end TauCeti
