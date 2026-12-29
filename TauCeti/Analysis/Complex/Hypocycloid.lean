/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.JordanCurve.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hypocycloids

On the closed exterior of the unit disc the inverse power term of the hypocycloid map
strictly decreases distances. The strict inequality already holds for the normalized
square map on the closed disc, by the parallelogram law.
-/

public section

namespace TauCeti

/-- The exterior map whose boundary values trace the standard hypocycloid with `n` cusps. -/
noncomputable def hypocycloidMap (n : ℕ) (z : ℂ) : ℂ :=
  z + z ^ ((1 : ℤ) - n) / ((n : ℂ) - 1)

/-- The standard hypocycloid with `n` cusps. -/
noncomputable def hypocycloid (n : ℕ) : Set ℂ :=
  hypocycloidMap n '' Metric.sphere 0 1

private theorem norm_pow_sub_pow_lt {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hne : x ≠ y) {m : ℕ} (hm : 2 ≤ m) :
    ‖x ^ m - y ^ m‖ < m * ‖x - y‖ := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hp := norm_sub_pos_iff.mpr hne
    have h : ‖x + y‖ < 2 := by
      nlinarith [parallelogram_law_with_norm ℝ x y, norm_nonneg x, norm_nonneg y]
    rw [sq_sub_sq, norm_mul, Nat.cast_ofNat]
    exact mul_lt_mul_of_pos_right h hp
  | succ k _ ih =>
    calc
      _ = ‖(x ^ k - y ^ k) * x + y ^ k * (x - y)‖ := by
        rw [pow_succ, pow_succ, sub_mul, mul_sub]
        congr 1
        ring
      _ ≤ ‖x ^ k - y ^ k‖ * ‖x‖ + ‖y‖ ^ k * ‖x - y‖ := by
        simpa only [norm_mul, norm_pow] using
          norm_add_le ((x ^ k - y ^ k) * x) (y ^ k * (x - y))
      _ ≤ ‖x ^ k - y ^ k‖ + ‖x - y‖ :=
        add_le_add (mul_le_of_le_one_right (norm_nonneg _) hx)
          (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy))
      _ < _ := by rw [Nat.cast_succ, add_mul, one_mul]; exact add_lt_add_left ih _

/-- The standard hypocycloid map is injective even on the boundary of its exterior domain. -/
theorem hypocycloidMap_injOn {n : ℕ} (hn : 3 ≤ n) :
    Set.InjOn (hypocycloidMap n) {z | 1 ≤ ‖z‖} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro z hz w hw he
  change 1 ≤ ‖z‖ at hz
  change 1 ≤ ‖w‖ at hw
  by_contra hne
  have hi : ‖z⁻¹ - w⁻¹‖ ≤ ‖z - w‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_inv_inv₀
      (norm_pos_iff.mp (zero_lt_one.trans_le hz)) (norm_pos_iff.mp (zero_lt_one.trans_le hw))]
    exact div_le_self dist_nonneg (one_le_mul_of_one_le_of_one_le hz hw)
  have h := norm_pow_sub_pow_lt (x := z⁻¹) (y := w⁻¹)
    (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz)
    (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw)
    (inv_injective.ne hne) (by omega : 2 ≤ m)
  have he' : z⁻¹ ^ m - w⁻¹ ^ m = (w - z) * m := by
    rw [← div_eq_iff (by exact_mod_cast (by omega : m ≠ 0) : (m : ℂ) ≠ 0), sub_div]
    simp only [hypocycloidMap, Nat.cast_succ, add_sub_cancel_right,
      show (1 : ℤ) - (m + 1) = -m by ring, zpow_neg, zpow_natCast, inv_pow] at he ⊢
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ z]
    exact he
  rw [he', norm_mul, norm_sub_rev w z, Complex.norm_natCast, mul_comm] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))

/-- For at least three cusps the standard hypocycloid is a Jordan curve. -/
theorem hypocycloid_isJordanCurve {n : ℕ} (hn : 3 ≤ n) : IsJordanCurve (hypocycloid n) := by
  apply (isJordanCurve_sphere (0 : ℂ) zero_lt_one).image
  · refine continuousOn_id.add ((continuousOn_id.zpow₀ _ ?_).div_const _)
    exact fun _ hz => Or.inl (Metric.ne_of_mem_sphere hz one_ne_zero)
  · exact (hypocycloidMap_injOn hn).mono fun z hz =>
      le_of_eq (by simpa only [dist_zero_right] using (Metric.mem_sphere.mp hz).symm)

end TauCeti
