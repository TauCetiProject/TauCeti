/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.SplitGrowth

/-!
# Quantitative bounds in split coordinates

On a compact set of representatives, left translation changes the
coordinates by at most a constant times the displacement. Conversely,
a coordinate difference controls the relative group displacement.
-/

public section

open Set Filter
open scoped Topology

namespace MulAction.SplitCoordinates

variable {G E ι : Type*} [Group G] [TopologicalSpace G] [NormedRing E] [NormedAlgebra ℝ E]
  [Fintype ι] {D : G ≃ₜ* G} (C : SplitCoordinates D E ι)

theorem norm_sub_le_coord (y x : G) :
    ‖C.ρ y - C.ρ x‖ ≤ ‖C.e.symm.toContinuousLinearMap‖ * ‖C.coord y - C.coord x‖ := by
  have h := C.e.symm.toContinuousLinearMap.le_opNorm (C.coord y - C.coord x)
  change ‖C.e.symm (C.coord y - C.coord x)‖ ≤ _ at h
  rwa [map_sub, coord, coord, C.e.symm_apply_apply, C.e.symm_apply_apply, sub_sub_sub_cancel_right]
    at h

theorem norm_coord_sub_le (y x : G) :
    ‖C.coord y - C.coord x‖ ≤ ‖C.e.toContinuousLinearMap‖ * ‖C.ρ y - C.ρ x‖ := by
  rw [coord, coord, ← map_sub, sub_sub_sub_cancel_right]
  exact C.e.toContinuousLinearMap.le_opNorm _

/-- The variation under translation is uniform on a compact set. -/
theorem exists_mul_bound {K : Set G} (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ∀ w : G,
      ‖C.coord (w * x) - C.coord x‖ ≤ M * ‖C.coord w‖ := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn C.embedding.continuous.continuousOn
  let M := ‖C.e.toContinuousLinearMap‖ * ‖C.e.symm.toContinuousLinearMap‖ * |B|
  refine ⟨M + 1, by unfold M; positivity, fun x hx w ↦ ?_⟩
  have hw : ‖C.ρ w - 1‖ ≤ ‖C.e.symm.toContinuousLinearMap‖ * ‖C.coord w‖ := by
    simpa using C.norm_sub_le_coord w 1
  refine (C.norm_coord_sub_le _ _).trans ?_
  rw [map_mul, show C.ρ w * C.ρ x - C.ρ x = (C.ρ w - 1) * C.ρ x by rw [sub_mul, one_mul]]
  calc
    _ ≤ ‖C.e.toContinuousLinearMap‖ *
          ((‖C.e.symm.toContinuousLinearMap‖ * ‖C.coord w‖) * |B|) :=
      mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul hw ((hB x hx).trans (le_abs_self _)) (norm_nonneg _) (by positivity)))
        (norm_nonneg _)
    _ = M * ‖C.coord w‖ := by unfold M; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

variable [IsTopologicalGroup G]

/-- Coordinate differences control relative displacements on a compact set. -/
theorem exists_div_bound {K : Set G} (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ∀ y : G,
      ‖C.coord (y / x)‖ ≤ M * ‖C.coord y - C.coord x‖ := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (C.embedding.continuous.comp continuous_inv).continuousOn
  let M := ‖C.e.toContinuousLinearMap‖ * ‖C.e.symm.toContinuousLinearMap‖ * |B|
  refine ⟨M + 1, by unfold M; positivity, fun x hx y ↦ ?_⟩
  have hy : C.ρ (y / x) - 1 = (C.ρ y - C.ρ x) * C.ρ x⁻¹ := by
    rw [div_eq_mul_inv, map_mul, sub_mul, ← map_mul C.ρ x, mul_inv_cancel, map_one]
  rw [coord, hy]
  refine (C.e.toContinuousLinearMap.le_opNorm _).trans ?_
  calc
    _ ≤ ‖C.e.toContinuousLinearMap‖ *
          ((‖C.e.symm.toContinuousLinearMap‖ * ‖C.coord y - C.coord x‖) * |B|) :=
      mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul (C.norm_sub_le_coord y x) ((hB x hx).trans (le_abs_self _))
          (norm_nonneg _) (by positivity))) (norm_nonneg _)
    _ = M * ‖C.coord y - C.coord x‖ := by unfold M; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- At depth `k`, one mesh controls all displacements through time `k - 1`. -/
theorem exists_mesh_scale {K U : Set G} (hK : IsCompact K) (hU : U ∈ 𝓝 1) :
    ∃ q : ℕ, 1 < q ∧ ∀ x ∈ K, ∀ y : G, ∀ k : ℕ,
      (∀ i, |C.coord y i - C.coord x i| < ((q : ℝ) ^ k)⁻¹) →
      ∀ j < k, D^[j] (y / x) ∈ U := by
  obtain ⟨M, hM, hdiv⟩ := C.exists_div_bound hK
  obtain ⟨δ, hδ, hball⟩ := C.exists_coord_ball hU
  obtain ⟨b, hb⟩ := (finite_range C.scale).bddAbove
  obtain ⟨q, hq⟩ := exists_nat_gt (max 1 (max b (M / δ)))
  rw [max_lt_iff, max_lt_iff] at hq
  have hq1 : 1 < q := by exact_mod_cast hq.1
  have hscale (i : ι) : C.scale i ≤ (q : ℝ) := (hb (mem_range_self i)).trans hq.2.1.le
  have hMq : M < δ * q := by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hq.2.2
  refine ⟨q, hq1, fun x hx y k hxy j hj ↦ hball _ ?_⟩
  have hnorm : ‖C.coord y - C.coord x‖ ≤ ((q : ℝ) ^ k)⁻¹ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun i ↦ (hxy i).le
  refine (C.norm_iterate_le (by positivity) hscale _ _).trans_lt ?_
  have hpow : (q : ℝ) ^ (j + 1) ≤ (q : ℝ) ^ k := pow_le_pow_right₀ hq.1.le hj
  calc
    _ ≤ (q : ℝ) ^ j * (M * ((q : ℝ) ^ k)⁻¹) :=
      mul_le_mul_of_nonneg_left ((hdiv x hx y).trans (mul_le_mul_of_nonneg_left hnorm hM.le))
        (by positivity)
    _ < δ := by
      rw [← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      calc
        _ < (q : ℝ) ^ j * (δ * q) := mul_lt_mul_of_pos_left hMq (by positivity)
        _ = δ * (q : ℝ) ^ (j + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow hδ.le

end MulAction.SplitCoordinates
