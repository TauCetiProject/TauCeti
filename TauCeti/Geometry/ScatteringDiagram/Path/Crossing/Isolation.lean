/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Events
import TauCeti.Geometry.ScatteringDiagram.Path.Subdivision

/-!
# Isolation of signed wall crossings

An admissible segment can be restricted around a crossing time without changing the
signed event at that crossing.
-/

public section

open Set

namespace TauCeti.WallComplement

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
  {W : ι → Set V} {x y : WallComplement W} (ν : ι → V →ₗ[ℝ] ℝ)

/-- A simultaneous crossing event can be isolated by restricting the original segment to
parameters `t - ε` and `t + ε`, with `ε` below any given positive bound. The new segment
crosses the same walls with the same signs at its midpoint and has no other crossings. Adapted from
[Mei's LocalCrossing](https://github.com/yuma-mizuno-lean/Mei/blob/b8e87a259d4a511370e5f8365cc9bc604614d979/Mei/Geometry/Convex/Polyhedron/Path/LocalCrossing.lean)
(Apache-2.0, copyright 2026 Mei contributors). -/
theorem exists_segmentCrossingEvents_eq_singleton (e : x ⟶ y) {t r : ℝ}
    (ht : t ∈ orderedCrossingTimes e) (hr : 0 < r) :
    ∃ (ε : ℝ) (_ : ε ∈ Ioo 0 r) (x' y' : WallComplement W) (e' : x' ⟶ y'),
      x'.val = AffineMap.lineMap x.val y.val (t - ε) ∧
      y'.val = AffineMap.lineMap x.val y.val (t + ε) ∧
      segmentCrossingEvents ν e' = [signedCrossingEvent ν x y t] := by
  let T : Set ℝ := (Prod.snd '' crossings x y) \ {t}
  have hT : IsClosed T := (e.down.finite_crossings.image Prod.snd).sdiff.isClosed
  have htU : t ∈ Ioo (0 : ℝ) 1 ∩ Tᶜ := ⟨mem_Ioo_of_mem_orderedCrossingTimes e ht, by simp [T]⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_Ioo.inter hT.isOpen_compl).mem_nhds htU)
  let ε := min δ r / 2
  have hmin : 0 < min δ r := lt_min hδ hr
  have hε : 0 < ε := half_pos hmin
  have hnear : Icc (t - ε) (t + ε) ⊆ Ioo (0 : ℝ) 1 ∩ Tᶜ := by
    rw [← Real.closedBall_eq_Icc]
    have hεδ : ε < δ := (half_lt_self hmin).trans_le (min_le_left _ _)
    exact (Metric.closedBall_subset_ball hεδ).trans hball
  have htime {i s} (hs : s ∈ Icc (t - ε) (t + ε)) (hi : (i, s) ∈ crossings x y) :
      s = t := not_not.mp fun hne => (hnear hs).2 ⟨⟨(i, s), hi, rfl⟩, hne⟩
  have hoff {s} (hs : s ∈ Icc (t - ε) (t + ε)) (hne : s ≠ t) (i : ι) :
      AffineMap.lineMap x.val y.val s ∉ W i := fun hi =>
    hne (htime hs ((mem_crossings x y i s).mpr ⟨Ioo_subset_Icc_self (hnear hs).1, hi⟩))
  have hle : t - ε ≤ t + ε := by linarith
  have hleft := hnear (left_mem_Icc.mpr hle)
  have hright := hnear (right_mem_Icc.mpr hle)
  let x' : WallComplement W := ⟨_, hoff (left_mem_Icc.mpr hle) (by linarith)⟩
  let y' : WallComplement W := ⟨_, hoff (right_mem_Icc.mpr hle) (by linarith)⟩
  have hlI := Ioo_subset_Icc_self hleft.1
  have hrI := Ioo_subset_Icc_self hright.1
  let e' : x' ⟶ y' := ⟨e.down.subsegment hlI hrI rfl rfl⟩
  have hwidth : t + ε - (t - ε) = 2 * ε := by ring
  have hcross (i : ι) (s : ℝ) :
      (i, s) ∈ crossings x' y' ↔ (i, t) ∈ crossings x y ∧ s = 1 / 2 := by
    rw [mem_crossings_subsegment hlI hrI rfl rfl, hwidth]
    constructor
    · rintro ⟨hs, hi⟩
      have hs' : t - ε + s * (2 * ε) ∈ Icc (t - ε) (t + ε) :=
        ⟨by nlinarith [hs.1, hε], by nlinarith [hs.2, hε]⟩
      have heq := htime hs' hi
      exact ⟨heq ▸ hi, by nlinarith [heq, hε]⟩
    · rintro ⟨hi, rfl⟩
      exact ⟨by norm_num, by convert hi using 2; ring⟩
  have htimes : orderedCrossingTimes e' = [1 / 2] := by
    apply (pairwise_orderedCrossingTimes e').eq_of_mem_iff (by simp)
    intro s
    simp only [mem_orderedCrossingTimes, hcross, List.mem_singleton, exists_and_right,
      (mem_orderedCrossingTimes e t).mp ht, true_and]
  have hd : y'.val - x'.val = (2 * ε) • (y.val - x.val) := by
    simp only [x', y', AffineMap.lineMap_apply_module']
    module
  refine ⟨ε, ⟨hε, (half_lt_self hmin).trans_le (min_le_right _ _)⟩, x', y', e', rfl, rfl, ?_⟩
  rw [segmentCrossingEvents_def, htimes, List.map_singleton]
  congr 1
  ext ⟨j, s⟩
  simp only [mem_signedCrossingEvent, hcross, hd, map_smul, smul_eq_mul,
    crossingExponent, mul_pos_iff_of_pos_left (mul_pos two_pos hε), and_true]

end TauCeti.WallComplement
