/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Orbits of connected groups that are countable almost everywhere

Let a connected locally compact group `G` act measurably, and let `s` be a countable set. If
`g • y ∈ s` for almost every `g`, for an inner regular Haar measure, then `y` is a fixed point
(`TauCeti.smul_eq_self_of_ae_smul_mem_countable`). For some `c ∈ s` the set of `g` with `g • y = c`
has positive measure, so by the Steinhaus theorem the stabilizer of `c` is open, hence all of `G`.

In particular a measurable action of `ℝ` has no countable orbits other than the fixed points.
-/

public section

open MeasureTheory Measure Set Topology
open scoped Pointwise

namespace TauCeti

/-- If almost every translate of `y` under a connected locally compact group lies in a countable
set, then `y` is a fixed point. -/
@[to_additive /-- If almost every translate of `y` under a connected locally compact additive group
lies in a countable set, then `y` is a fixed point. -/]
theorem smul_eq_self_of_ae_smul_mem_countable {G Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [ConnectedSpace G] [MeasurableSpace G]
    [BorelSpace G] {m : Measure G} [m.IsHaarMeasure] [m.InnerRegular] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MulAction G Y] [MeasurableSMul G Y] {s : Set Y}
    (hs : s.Countable) {y : Y} (hy : ∀ᵐ g ∂m, g • y ∈ s) (g : G) : g • y = y := by
  -- Some fibre of the orbit map over `s` has positive measure.
  obtain ⟨c, -, hc⟩ : ∃ c ∈ s, m {g | g • y = c} ≠ 0 := by
    by_contra! h
    have h0 : ∀ᵐ g ∂m, g • y ∉ s := by
      filter_upwards [(ae_ball_iff hs).2 fun c hc ↦ measure_eq_zero_iff_ae_notMem.1 (h c hc)]
        with g hg hgs using hg _ hgs rfl
    obtain ⟨g, hg, hg'⟩ := (hy.and h0).exists
    exact hg' hg
  have hE : MeasurableSet {g : G | g • y = c} :=
    measurable_smul_const y (measurableSet_singleton c)
  -- So the stabilizer of `c` is open.
  have hsub : {g : G | g • y = c} / {g : G | g • y = c} ⊆ MulAction.stabilizer G c := by
    refine div_subset_iff.2 fun a (ha : a • y = c) b (hb : b • y = c) ↦ ?_
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, div_eq_mul_inv, mul_smul,
      inv_smul_eq_iff.2 hb.symm, ha]
  have hopen : IsOpen (MulAction.stabilizer G c : Set G) :=
    Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset
      (div_mem_nhds_one_of_haar_pos m _ hE (pos_iff_ne_zero.2 hc)) hsub)
  have huniv : (MulAction.stabilizer G c : Set G) = univ :=
    IsClopen.eq_univ ⟨Subgroup.isClosed_of_isOpen _ hopen, hopen⟩ ⟨1, one_mem _⟩
  have hfix (a : G) : a • c = c := MulAction.mem_stabilizer_iff.1 <| SetLike.mem_coe.1 <|
    huniv ▸ mem_univ a
  -- Since `y` is a translate of `c`, it equals `c`.
  obtain ⟨a, ha : a • y = c⟩ := nonempty_of_measure_ne_zero hc
  have hyc : y = c := by rw [← hfix a⁻¹, ← ha, inv_smul_smul]
  rw [hyc, hfix]

end TauCeti
