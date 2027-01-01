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
at the first few levels, and zero terms in the original sequence are allowed. The same first
crossings exist for any levels `v → ∞` along any filter, not only geometric levels
(`TauCeti.exists_tendsto_atTop_tendsto_div_nhds_one`). Conversely, a sequence asymptotic to the
levels `θ ^ j` has consecutive ratio tending to `θ⁻¹`
(`TauCeti.tendsto_div_succ_of_tendsto_div_pow`), the ratio of the accumulated variances at
consecutive block endpoints.

Inverting the levels gives the multiplicative form
`TauCeti.exists_tendsto_atTop_tendsto_mul_nhds_one` along any `u j → 0⁺`.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

/-- A sequence `B` unbounded above with consecutive ratio tending to one admits first crossings
of any sequence of levels `v` tending to infinity: there is `n` with `n → ∞`, `B (n j) / v j → 1`,
`v j ≤ B (n j)`, and `B i < v j` for every `i < n j`. -/
theorem exists_tendsto_atTop_tendsto_div_nhds_one {ι : Type*} {l : Filter ι} {B : ℕ → ℝ}
    (hB : ¬ BddAbove (Set.range B))
    (hBratio : Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1)) {v : ι → ℝ}
    (hv : Tendsto v l atTop) :
    ∃ n : ι → ℕ, Tendsto n l atTop ∧ Tendsto (fun j => B (n j) / v j) l (𝓝 1) ∧
      (∀ j, v j ≤ B (n j)) ∧ ∀ j i, i < n j → B i < v j := by
  classical
  have hexists : ∀ j : ι, ∃ n : ℕ, v j ≤ B n := fun j => by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.1 hB (v j); exact ⟨n, hn.le⟩
  let nidx : ι → ℕ := fun j => Nat.find (hexists j)
  have hspec : ∀ j, v j ≤ B (nidx j) := fun j => Nat.find_spec (hexists j)
  have hmin : ∀ j i, i < nidx j → B i < v j := fun j i hi =>
    lt_of_not_ge (Nat.find_min (hexists j) hi)
  have hnidx_tendsto : Tendsto nidx l atTop := by
    rw [tendsto_atTop]; intro N
    have hfin : ∀ᶠ j in l, ∀ i ∈ Finset.range N, B i < v j := by
      rw [Filter.eventually_all_finset]; intro i _
      exact hv.eventually (eventually_gt_atTop (B i))
    filter_upwards [hfin] with j hj
    by_contra hlt
    exact not_le_of_gt (hj (nidx j) (Finset.mem_range.mpr (not_le.mp hlt))) (hspec j)
  have hnidx_pred_tendsto : Tendsto (fun j : ι => nidx j - 1) l atTop :=
    (tendsto_sub_atTop_nat 1).comp hnidx_tendsto
  have hBratio_pred : Tendsto (fun j : ι => B (nidx j) / B (nidx j - 1)) l (𝓝 1) := by
    refine (hBratio.comp hnidx_pred_tendsto).congr' ?_
    filter_upwards [hnidx_tendsto.eventually_ge_atTop 1] with j hj
    simp only [Function.comp_apply, Nat.sub_add_cancel hj]
  have hvpos : ∀ᶠ j in l, 0 < v j := hv.eventually_gt_atTop 0
  have hBcur_pos : ∀ᶠ j in l, 0 < B (nidx j) :=
    hvpos.mono fun j hj => lt_of_lt_of_le hj (hspec j)
  have hratio_pos : ∀ᶠ j in l, 0 < B (nidx j) / B (nidx j - 1) :=
    hBratio_pred.eventually (Ioi_mem_nhds zero_lt_one)
  have hle_ratio : ∀ᶠ j in l, B (nidx j) / v j ≤ B (nidx j) / B (nidx j - 1) := by
    filter_upwards [hnidx_tendsto.eventually (eventually_ge_atTop 1), hBcur_pos,
      hratio_pos] with j hj hBcur hratpos
    have hlt : nidx j - 1 < nidx j := Nat.sub_one_lt (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hj))
    have hprev_lt : B (nidx j - 1) < v j := hmin j (nidx j - 1) hlt
    have hprev_pos : 0 < B (nidx j - 1) := by
      have hne : B (nidx j - 1) ≠ 0 := fun h0 => by simp [h0] at hratpos
      have h : B (nidx j) = B (nidx j) / B (nidx j - 1) * B (nidx j - 1) := by
        field_simp [hne]
      nlinarith [hratpos, hBcur, h]
    exact div_le_div_of_nonneg_left hBcur.le hprev_pos hprev_lt.le
  have hge_one : ∀ᶠ j in l, 1 ≤ B (nidx j) / v j :=
    hvpos.mono fun j hj => (one_le_div hj).2 (hspec j)
  have hlim : Tendsto (fun j => B (nidx j) / v j) l (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBratio_pred hge_one hle_ratio
  exact ⟨nidx, hnidx_tendsto, hlim, hspec, hmin⟩

/-- If `B` is unbounded above, `B (n + 1) / B n → 1`, and `u j → 0⁺`, then there is
`nidx : ι → ℕ` with `nidx → ∞` along `l` and `B (nidx j) * u j → 1` along `l`. -/
theorem exists_tendsto_atTop_tendsto_mul_nhds_one {ι : Type*} {l : Filter ι} {B : ℕ → ℝ}
    (hB : ¬ BddAbove (Set.range B))
    (hBratio : Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1)) {u : ι → ℝ}
    (hu : Tendsto u l (𝓝[>] (0 : ℝ))) : ∃ nidx : ι → ℕ, Tendsto nidx l atTop ∧
      Tendsto (fun j => B (nidx j) * u j) l (𝓝 1) := by
  obtain ⟨nidx, hnidx_tendsto, hlim, -, -⟩ :=
    exists_tendsto_atTop_tendsto_div_nhds_one hB hBratio
      ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp hu)
  refine ⟨nidx, hnidx_tendsto, hlim.congr fun j => ?_⟩
  simp only [Function.comp_apply, div_inv_eq_mul]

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
  have hratio : Tendsto (fun n ↦ u (n + 1) / u n) atTop (𝓝 1) := by
    have h := hu_ratio.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [inv_one] at h
    refine h.congr fun n => ?_
    rw [inv_div]
  have hv : Tendsto (fun k : ℕ => q ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
  obtain ⟨n, hn_top, hn_ratio, hn_ge, hn_lt⟩ :=
    exists_tendsto_atTop_tendsto_div_nhds_one hu hratio hv
  have hn_mono : Monotone n := by
    intro j k hjk
    by_contra hlt
    have hlt' : n k < n j := not_le.mp hlt
    have h1 := hn_lt j (n k) hlt'
    have h2 := hn_ge k
    have hpow : q ^ j ≤ q ^ k := pow_le_pow_right₀ hq.le hjk
    linarith
  exact ⟨n, hn_mono, hn_top, hn_ratio, hn_ge, hn_lt⟩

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
