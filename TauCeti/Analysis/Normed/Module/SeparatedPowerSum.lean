/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Inverse-power sums over separated points

Volumetric packing bounds and dyadic shells give quantitative summability of inverse powers
of the norms of separated points. With a distinguished point near the origin and a large
separation scale, this bounds the contribution from all other points in a Poincaré period
indexed by last columns.

The last-column application is the packing step of `New.Exchange.norm_poincare_period_sub_le`
in `New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src).
-/

public section

namespace TauCeti

open Metric Module

variable {ι E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On the `j`-th dyadic shell the volume bound pays for the dimension's worth of powers,
leaving at least one inverse power of the dyadic radius. -/
private theorem sum_div_norm_pow_le_dyadicShell {v : ι → E} {r : ℝ} {A j : ℕ} (T : Finset ι)
    (hsep : (T : Set ι).Pairwise fun i j ↦ r ≤ dist (v i) (v j)) (hA : finrank ℝ E < A)
    (hlo : ∀ i ∈ T, (2 : ℝ) ^ j ≤ ‖v i‖ / r) (hhi : ∀ i ∈ T, ‖v i‖ / r < 2 ^ (j + 1)) :
    ∑ i ∈ T, (r / ‖v i‖) ^ A ≤ (5 : ℝ) ^ finrank ℝ E * (1 / 2 : ℝ) ^ j := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp only [Finset.sum_empty]; positivity
  let n := finrank ℝ E
  let b : ℝ := (2 : ℝ) ^ j
  have hb : 1 ≤ b := one_le_pow₀ (by norm_num)
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hr : 0 < r := not_le.mp fun hr ↦
    hb₀.not_ge ((hlo i hi).trans (div_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hr))
  have hinj : Set.InjOn v T := fun _ hi _ hk hik ↦ not_ne_iff.mp fun h ↦
    hr.not_ge (by simpa only [hik, dist_self] using hsep hi hk h)
  have hcard : (T.card : ℝ) ≤ (5 * b) ^ n := by
    rw [← Finset.card_image_of_injOn hinj]
    refine (card_le_of_le_dist_of_subset_closedBall (x := (0 : E))
      (C := r * (2 * b)) (by positivity) hr ?_ ?_).trans ?_
    · intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      exact hsep hi hk (fun h ↦ hxy (congrArg v h))
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hu := (div_lt_iff₀ hr).mp (hhi i hi)
      rw [pow_succ', mul_comm _ r] at hu
      exact mem_closedBall_zero_iff.mpr hu.le
    · gcongr
      calc
        1 + 2 * (r * (2 * b)) / r = 1 + 4 * b := by field_simp; ring
        _ ≤ 5 * b := by linarith
  calc
    _ ≤ ∑ _i ∈ T, (b⁻¹) ^ (n + 1) := Finset.sum_le_sum fun i hi ↦ by
      have hratio : r / ‖v i‖ ≤ b⁻¹ := by
        rw [← inv_div]
        exact inv_anti₀ hb₀ (hlo i hi)
      exact (pow_le_pow_left₀ (by positivity) hratio _).trans
        (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hb) hA)
    _ ≤ (5 * b) ^ n * (b⁻¹) ^ (n + 1) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (b⁻¹) ^ (n + 1))
    _ = (5 : ℝ) ^ n * (1 / 2 : ℝ) ^ j := by
      rw [pow_succ (b⁻¹), mul_pow, ← mul_assoc, mul_assoc ((5 : ℝ) ^ n), ← mul_pow,
        mul_inv_cancel₀ hb₀.ne', one_pow, mul_one, one_div, inv_pow]

/-- The sum of `(r / ‖v i‖)^A` over an `r`-separated family outside the open ball of radius `r`
converges and is at most `2 * 5^n`, where `n` is the real dimension and `A > n`.
The estimate is independent of the index type and the scale `r`. -/
theorem summable_and_tsum_div_norm_pow_le {v : ι → E} {r : ℝ} {A : ℕ}
    (hr : 0 < r) (hsep : Pairwise fun i j ↦ r ≤ dist (v i) (v j))
    (hout : ∀ i, r ≤ ‖v i‖) (hA : finrank ℝ E < A) :
    Summable (fun i ↦ (r / ‖v i‖) ^ A) ∧
      (∑' i, (r / ‖v i‖) ^ A) ≤ 2 * (5 : ℝ) ^ finrank ℝ E := by
  classical
  have hshell (i : ι) : ∃ j : ℕ, (2 : ℝ) ^ j ≤ ‖v i‖ / r ∧ ‖v i‖ / r < 2 ^ (j + 1) :=
    exists_nat_pow_near ((one_le_div hr).mpr (hout i)) (by norm_num)
  choose shell hlo hhi using hshell
  have hgeom : Summable (fun j : ℕ ↦ (5 : ℝ) ^ finrank ℝ E * (1 / 2 : ℝ) ^ j) :=
    summable_geometric_two.mul_left _
  refine (summable_and_tsum_le_of_shell_bounds shell (fun i ↦ by positivity) hgeom ?_).imp
    id (fun h ↦ h.trans_eq (by rw [tsum_mul_left, tsum_geometric_two, mul_comm]))
  intro t j
  refine sum_div_norm_pow_le_dyadicShell _ (fun _ _ _ _ hij ↦ hsep hij) hA
    (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · simpa only [(Finset.mem_filter.mp hi).2] using hlo i
  · simpa only [(Finset.mem_filter.mp hi).2] using hhi i

/-- If the points are separated by at least `d²` and the base point has norm at most `d`,
then the sum of `(d / ‖v i‖)^A` away from that point converges and is at most `10 / d`
for `d ≥ 10` and `A` greater than the real dimension. -/
theorem summable_and_tsum_div_norm_pow_le_of_separated {v : ι → E} (base : ι) {d : ℝ} {A : ℕ}
    (hd : 10 ≤ d) (hsep : Pairwise fun i j ↦ d ^ 2 ≤ dist (v i) (v j))
    (hbase : ‖v base‖ ≤ d) (hA : finrank ℝ E < A) :
    Summable (fun i : {i : ι // i ≠ base} ↦ (d / ‖v i‖) ^ A) ∧
      (∑' i : {i : ι // i ≠ base}, (d / ‖v i‖) ^ A) ≤ 10 / d := by
  have hd₀ : 0 < d := by linarith
  let r := d ^ 2 / 2
  have hr : 0 < r := by positivity
  have hout (i : {i : ι // i ≠ base}) : r ≤ ‖v i‖ := by
    have h : d ^ 2 ≤ ‖v i - v base‖ := by simpa only [dist_eq_norm] using hsep i.property
    have hd' : d ≤ d ^ 2 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2 ≤ d) hd₀.le]
    dsimp only [r]
    linarith only [h, norm_sub_le (v i) (v base), hbase, hd']
  obtain ⟨hs, hsum⟩ := summable_and_tsum_div_norm_pow_le (v := fun i ↦ v i.val) hr
    (fun i j hij ↦ (half_le_self (sq_nonneg d)).trans (hsep (Subtype.val_injective.ne hij))) hout hA
  have hscale (i : {i : ι // i ≠ base}) : d / ‖v i‖ = 2 / d * (r / ‖v i‖) := by
    have h : 2 / d * r = d := by dsimp [r]; field_simp
    rw [← mul_div_assoc, h]
  simp_rw [hscale, mul_pow]
  refine ⟨hs.mul_left _, ?_⟩
  have hA₀ : 0 < A := Nat.zero_lt_of_lt hA
  rw [tsum_mul_left]
  calc
    _ ≤ (2 / d) ^ A * (2 * (5 : ℝ) ^ finrank ℝ E) := by gcongr
    _ ≤ (2 / d) ^ A * (5 : ℝ) ^ A := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        _ ≤ (5 : ℝ) ^ finrank ℝ E * 5 := by
          rw [mul_comm (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        _ ≤ 5 ^ A := by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hA
    _ = (10 / d) ^ A := by rw [← mul_pow, div_mul_eq_mul_div]; norm_num
    _ ≤ 10 / d := pow_le_of_le_one (by positivity) ((div_le_one hd₀).mpr hd) hA₀.ne'

end TauCeti
