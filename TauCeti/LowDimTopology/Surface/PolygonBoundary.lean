/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Order.Interval.Set.Injective
import TauCeti.Order.Monotone.Basic

/-!
# Equal arcs on a polygon boundary

The unit circle bounding the closed complex disk is divided into `m` arcs using the clock
`AddCircle (m : ℝ)`. The arc indexed by `j : Fin m` runs from clock value `j` to `j + 1`.

## Main definitions and results

* `TauCeti.PolygonBoundary.clockPoint` evaluates the clock in the closed disk.
  `TauCeti.PolygonBoundary.continuous_clockPoint`, `TauCeti.PolygonBoundary.clockPoint_period`,
  and `TauCeti.PolygonBoundary.clockPoint_injOn` give its continuity, period endpoint equation
  and injectivity on the half-open period.
* `TauCeti.PolygonBoundary.schemaPoint` parametrizes one closed arc.
* `TauCeti.PolygonBoundary.schemaPoint_coordinates_eq_of_mem_Ioo_of_eq` gives uniqueness
  of coordinates on open arcs.
* `TauCeti.PolygonBoundary.schemaPoint_mem_vertices_iff` characterizes the arc endpoints.
* `TauCeti.PolygonBoundary.exists_schemaPoint_eq_of_norm_eq_one` gives boundary coverage.

## References

* The oriented side parametrization generalizes the circular handle model, which credits the
  ClassificationOfSurfaces contributors and lists Ryan McCorvie and Jack McCarthy as authors.
  [HandleModels] · [CanonicalHandleSeparation] · [Apache License 2.0]
* The boundary coverage theorem `exists_schemaPoint_eq_of_norm_eq_one` generalizes
  `sidePoint_boundary_cover` from `4 * g` sides to any positive number of arcs.
  [CanonicalHandleCW]

[HandleModels]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Topology/HandleModels.lean
[CanonicalHandleSeparation]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Topology/Genus/CanonicalHandleSeparation.lean
[CanonicalHandleCW]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Topology/Genus/CanonicalHandleCW.lean#L393
[Apache License 2.0]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public section

noncomputable section

open Set Metric Topology

namespace TauCeti.PolygonBoundary

/-- The closed complex unit disk. -/
abbrev Disk := closedBall (0 : ℂ) 1

private def clockCircle (m : ℕ) (s : ℝ) : Circle :=
  AddCircle.toCircle (s : AddCircle (m : ℝ))

/-- The boundary point at clock value `s` for period `m`. -/
def clockPoint (m : ℕ) (s : ℝ) : Disk :=
  ⟨clockCircle m s, mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩

theorem clockPoint_val (m : ℕ) (s : ℝ) :
    (clockPoint m s : ℂ) = (Circle.exp (2 * Real.pi / (m : ℝ) * s) : ℂ) :=
  congrArg ((↑) : Circle → ℂ) (AddCircle.toCircle_apply_mk s)

/-- The boundary clock depends continuously on its real parameter. -/
theorem continuous_clockPoint (m : ℕ) : Continuous (clockPoint m) :=
  (continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp
    (AddCircle.continuous_mk' (m : ℝ)))).subtype_mk _

/-- The endpoints of one clock period give the same boundary point. -/
@[simp]
theorem clockPoint_period (m : ℕ) : clockPoint m m = clockPoint m 0 := by
  apply Subtype.ext
  simp only [clockPoint, clockCircle, AddCircle.coe_period, AddCircle.coe_zero]

/-- The point on arc `j` at parameter `t`, measured from clock value `j`. -/
def schemaPoint (m : ℕ) (j : Fin m) (t : unitInterval) : Disk :=
  clockPoint m ((j : ℕ) + (t : ℝ))

theorem schemaPoint_def (m : ℕ) (j : Fin m) (t : unitInterval) :
    schemaPoint m j t = clockPoint m ((j : ℕ) + (t : ℝ)) :=
  (rfl)

/-- The complex coordinate of a point on an arc. -/
theorem schemaPoint_val (m : ℕ) (j : Fin m) (t : unitInterval) :
    (schemaPoint m j t : ℂ) = (Circle.exp (2 * Real.pi / (m : ℝ) * ((j : ℕ) + (t : ℝ))) : ℂ) :=
  clockPoint_val m _

theorem continuous_schemaPoint (m : ℕ) (j : Fin m) : Continuous (schemaPoint m j) :=
  (continuous_clockPoint m).comp (continuous_const.add continuous_subtypeVal)

@[simp]
theorem norm_schemaPoint (m : ℕ) (j : Fin m) (t : unitInterval) :
    ‖(schemaPoint m j t : ℂ)‖ = 1 :=
  Circle.norm_coe _

/-- The real clock coordinate of a boundary point is unique within a half-open period. -/
theorem clockPoint_injOn {m : ℕ} : InjOn (clockPoint m) (Ico 0 (m : ℝ)) := by
  intro x hx y hy hxy
  have hp : 0 < (m : ℝ) := hx.1.trans_lt hx.2
  let : Fact (0 < (m : ℝ)) := ⟨hp⟩
  apply AddCircle.injOn_coe_Ico (m : ℝ) 0
    (by simpa only [zero_add] using hx) (by simpa only [zero_add] using hy)
  apply AddCircle.injective_toCircle hp.ne'
  exact Subtype.ext (congrArg (fun z : Disk ↦ (z : ℂ)) hxy)

/-- A point strictly between the endpoints of an arc has unique arc coordinates. -/
theorem schemaPoint_coordinates_eq_of_mem_Ioo_of_eq {m : ℕ} {j k : Fin m} {t u : unitInterval}
    (ht : t ∈ Ioo 0 1) (h : schemaPoint m j t = schemaPoint m k u) : j = k ∧ t = u := by
  have hj : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  have hk : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
  have hx : j.val + t.val ∈ Ioo 0 (m : ℝ) :=
    ⟨add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (unitInterval.coe_pos.mpr ht.1),
      (add_lt_add_of_le_of_lt le_rfl (unitInterval.coe_lt_one.mpr ht.2)).trans_le hj⟩
  have hy : k.val + u.val ∈ Icc 0 (m : ℝ) :=
    ⟨add_nonneg (Nat.cast_nonneg _) u.property.1, (add_le_add le_rfl u.property.2).trans hk⟩
  have htime := (clockPoint_injOn.eq_of_mem_Ioo_of_mem_Icc
    (clockPoint_period m).symm hx hy h.symm).symm
  have hindex : j = k := by
    have hi : (k.val : ℤ) = j.val := by
      refine ((Int.cast_mono (R := ℝ)).mem_Icc_iff_eq_of_mem_Ioo (x := j.val + t.val) ?_).mp ?_
      · push_cast
        exact ⟨lt_add_of_pos_right _ (unitInterval.coe_pos.mpr ht.1),
          add_lt_add_of_le_of_lt le_rfl (unitInterval.coe_lt_one.mpr ht.2)⟩
      · rw [htime]
        push_cast
        exact ⟨le_add_of_nonneg_right u.property.1, add_le_add le_rfl u.property.2⟩
    exact Fin.ext (by exact_mod_cast hi.symm)
  refine ⟨hindex, Subtype.ext ?_⟩
  rw [hindex] at htime
  exact add_left_cancel htime

/-- The endpoints of the closed arcs. -/
def vertices (m : ℕ) : Set Disk :=
  range (fun j : Fin m ↦ schemaPoint m j 0) ∪ range (fun j : Fin m ↦ schemaPoint m j 1)

theorem mem_vertices_iff {m : ℕ} {z : Disk} :
    z ∈ vertices m ↔
      (∃ j : Fin m, schemaPoint m j 0 = z) ∨ (∃ j : Fin m, schemaPoint m j 1 = z) := by
  simp only [vertices, mem_union, mem_range]

theorem finite_vertices (m : ℕ) : (vertices m).Finite :=
  (finite_range _).union (finite_range _)

theorem norm_eq_one_of_mem_vertices {m : ℕ} {z : Disk} (hz : z ∈ vertices m) : ‖(z : ℂ)‖ = 1 := by
  rcases mem_vertices_iff.mp hz with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> exact norm_schemaPoint m j _

@[simp]
theorem schemaPoint_mem_vertices_iff {m : ℕ} (j : Fin m) (t : unitInterval) :
    schemaPoint m j t ∈ vertices m ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro hz
    by_contra! hn
    have ht : t ∈ Ioo 0 1 :=
      ⟨unitInterval.pos_iff_ne_zero.mpr hn.1, unitInterval.lt_one_iff_ne_one.mpr hn.2⟩
    rcases hz with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact hn.1 (schemaPoint_coordinates_eq_of_mem_Ioo_of_eq ht hk.symm).2
    · exact hn.2 (schemaPoint_coordinates_eq_of_mem_Ioo_of_eq ht hk.symm).2
  · rintro (rfl | rfl)
    · exact Or.inl (mem_range_self j)
    · exact Or.inr (mem_range_self j)

/-- The closed arcs cover the boundary of the disk when the number of arcs is positive. -/
theorem exists_schemaPoint_eq_of_norm_eq_one {m : ℕ} (hm : 0 < m) {z : Disk}
    (hz : ‖(z : ℂ)‖ = 1) : ∃ (j : Fin m) (t : unitInterval), schemaPoint m j t = z := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let : Fact (0 < (m : ℝ)) := ⟨hp⟩
  let w : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  let e := AddCircle.homeomorphCircle hp.ne'
  obtain ⟨s, hs, hsw⟩ := AddCircle.eq_coe_Ico (e.symm w)
  have hsz : clockPoint m s = z := by
    apply Subtype.ext
    exact congrArg ((↑) : Circle → ℂ)
      ((AddCircle.homeomorphCircle_apply hp.ne' s).symm.trans
        ((congrArg e hsw).trans (e.apply_symm_apply w)))
  obtain ⟨j, u, hu, hsu⟩ := TauCeti.exists_eq_natCast_add_of_mem_Ico (n := m) hs
  refine ⟨j, ⟨u, Ico_subset_Icc_self hu⟩, ?_⟩
  simpa only [schemaPoint_def, Subtype.coe_mk, ← hsu] using hsz

end TauCeti.PolygonBoundary
