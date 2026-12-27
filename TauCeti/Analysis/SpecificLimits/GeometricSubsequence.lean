/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Geometric sampling of an unbounded sequence

An unbounded real sequence need not hit prescribed geometric levels.
If consecutive terms have ratio tending to one, however, its first crossings of these levels
have negligible relative overshoot. This gives deterministic block endpoints for arguments
in which accumulated variance, rather than the number of summands, is the natural clock.

The selected indices are monotone and tend to infinity. They need not be strictly increasing
at the first few levels, and zero terms in the original sequence are allowed. Conversely, a
sequence asymptotic to the levels `θ ^ j` has consecutive ratio tending to `θ⁻¹`
(`TauCeti.tendsto_div_succ_of_tendsto_div_pow`), the ratio of the accumulated variances at
consecutive block endpoints.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

/-- A real sequence unbounded above with consecutive ratio tending to one admits first
crossings of every geometric sequence of levels, with asymptotically negligible overshoot.
The last condition characterizes the indices as the first crossings. -/
theorem exists_monotone_tendsto_div_pow {u : ℕ → ℝ}
    (hu : ¬ BddAbove (Set.range u))
    (hu_ratio : Tendsto (fun n ↦ u n / u (n + 1)) atTop (𝓝 1))
    {q : ℝ} (hq : 1 < q) :
    ∃ n : ℕ → ℕ, Monotone n ∧ Tendsto n atTop atTop ∧
      Tendsto (fun k ↦ u (n k) / q ^ k) atTop (𝓝 1) ∧
      (∀ k, q ^ k ≤ u (n k)) ∧ (∀ k i, i < n k → u i < q ^ k) := by
  classical
  have hex (k : ℕ) : ∃ i, q ^ k ≤ u i := by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.1 hu (q ^ k)
    exact ⟨i, hi.le⟩
  let n : ℕ → ℕ := fun k ↦ Nat.find (hex k)
  have hn_ge (k : ℕ) : q ^ k ≤ u (n k) := Nat.find_spec (hex k)
  have hn_lt (k i : ℕ) (hi : i < n k) : u i < q ^ k :=
    lt_of_not_ge (Nat.find_min (hex k) hi)
  have hn_mono : Monotone n := by
    intro j k hjk
    exact Nat.find_min' (hex j) ((pow_le_pow_right₀ hq.le hjk).trans (hn_ge k))
  have hn_top : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 fun i ↦ ?_
    let C := ∑ j ∈ Finset.range (i + 1), |u j|
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop C]
      with k hk
    refine le_of_lt (lt_of_not_ge fun h ↦ (not_le.2 hk) ((hn_ge k).trans ?_))
    exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (u j))
      (Finset.mem_range.2 (by omega)))
  have hn_pred : Tendsto (fun k ↦ n k - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hn_top
  have hprev : Tendsto (fun k ↦ u (n k - 1) / u (n k)) atTop (𝓝 1) := by
    refine (hu_ratio.comp hn_pred).congr' ?_
    filter_upwards [hn_top.eventually_ge_atTop 1] with k hk
    simp only [Function.comp_apply, Nat.sub_add_cancel hk]
  have hinv : Tendsto (fun k ↦ q ^ k / u (n k)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hprev tendsto_const_nhds ?_ ?_
    · filter_upwards [hn_top.eventually_ge_atTop 1] with k hk
      exact div_le_div_of_nonneg_right (hn_lt k (n k - 1) (by omega)).le
        ((pow_pos (by linarith : 0 < q) k).trans_le (hn_ge k)).le
    · exact .of_forall fun k ↦ (div_le_one
        ((pow_pos (by linarith : 0 < q) k).trans_le (hn_ge k))).2 (hn_ge k)
  refine ⟨n, hn_mono, hn_top, ?_, hn_ge, hn_lt⟩
  simpa only [inv_div, inv_one] using hinv.inv₀ (by norm_num : (1 : ℝ) ≠ 0)

/-- A sequence asymptotic to the geometric levels `θ ^ j` has consecutive ratio tending to `θ⁻¹`:
if `f j / θ ^ j → 1`, then `f j / f (j + 1) → θ⁻¹`. -/
theorem tendsto_div_succ_of_tendsto_div_pow {f : ℕ → ℝ} {θ : ℝ}
    (hf : Tendsto (fun j ↦ f j / θ ^ j) atTop (𝓝 1)) :
    Tendsto (fun j ↦ f j / f (j + 1)) atTop (𝓝 θ⁻¹) := by
  -- `θ ≠ 0`, since otherwise `f j / θ ^ j = 0` for `j ≥ 1`.
  have hθ : θ ≠ 0 := by
    rintro rfl
    have h0 : Tendsto (fun j ↦ f j / (0 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun j hj ↦ by
        dsimp only
        rw [zero_pow (by omega), div_zero])
    exact one_ne_zero (tendsto_nhds_unique hf h0)
  have h := (hf.div (hf.comp (tendsto_add_atTop_nat 1)) one_ne_zero).div_const θ
  rw [div_one, one_div] at h
  refine h.congr fun j ↦ ?_
  simp only [Pi.div_apply, Function.comp_apply, pow_succ]
  rcases eq_or_ne (f (j + 1)) 0 with h0 | h0
  · simp [h0]
  field_simp

end TauCeti
