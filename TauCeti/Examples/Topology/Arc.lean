/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Arc.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Topology.Arc.CutPoint
import TauCeti.Topology.JordanCurve.Separation
import TauCeti.Topology.Path.Basic

/-!
# Examples: sets that are not arcs, and hypotheses on arcs that are needed

* The figure eight formed by two tangent circles in the plane is disconnected by removing the point
  of tangency, and by no other point, while the unit interval is disconnected by all points but two.
  The two are not homeomorphic: no arc in the plane contains a circle.
* An injective path in a space that is not Hausdorff need not be an embedding, and points other than
  its ends need not disconnect its range. This happens for every injective path in an indiscrete
  space.
* In `Path.exists_injective_path_of_chain`, which concatenates a chain of arcs, arcs that are not
  consecutive have to be disjoint. The three sides of a triangle are arcs, each meeting the next one
  exactly in their common corner, but they start and end at the same corner.
* In `Path.exists_injective_path_range_subset_inter_eq_singleton`, which follows an arc until it
  hits a closed set, the arc has to start outside the set.
-/

public section

open Function Metric Set Topology

namespace TauCeti.Examples.Arc

/-! ### The figure eight -/

/-- The figure eight in the plane: the circles of radius `1` around `-1` and `1`, which are tangent
at `0`. -/
noncomputable def figureEight : Set ℂ := sphere (-1) 1 ∪ sphere 1 1

/-- The figure eight is the union of its two circles. -/
theorem figureEight_def : figureEight = sphere (-1) 1 ∪ sphere 1 1 := by
  rw [figureEight]

/-- A point belongs to the figure eight exactly when it lies on one of the two circles. -/
@[simp]
theorem mem_figureEight_iff {z : ℂ} : z ∈ figureEight ↔ z ∈ sphere (-1) 1 ∨ z ∈ sphere 1 1 := by
  rw [figureEight_def, mem_union]

/-- The two circles of the figure eight meet only at the origin. -/
theorem sphere_inter_sphere_eq_singleton : sphere (-1 : ℂ) 1 ∩ sphere 1 1 = {0} := by
  ext z
  rw [mem_inter_iff, mem_sphere_iff_norm, mem_sphere_iff_norm, mem_singleton_iff]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, by rintro rfl; simp⟩
  have h := parallelogram_law_with_norm ℝ z 1
  rw [← sub_neg_eq_add z 1, h₁, h₂, norm_one] at h
  exact norm_eq_zero.1 (mul_self_eq_zero.1 (by linarith))

/-- The origin is the only point whose removal disconnects the figure eight. -/
theorem isConnected_figureEight_sdiff_singleton_iff {z : ℂ} :
    IsConnected (figureEight \ {z}) ↔ z ≠ 0 :=
  (isJordanCurve_sphere (-1) one_pos).isConnected_union_sdiff_singleton_iff
    (isJordanCurve_sphere 1 one_pos) sphere_inter_sphere_eq_singleton

/-- The figure eight is not homeomorphic to the unit interval, since it contains a circle. -/
theorem not_nonempty_figureEight_homeomorph : ¬ Nonempty (figureEight ≃ₜ unitInterval) := by
  rintro ⟨e⟩
  obtain ⟨γ, hγ⟩ := e.exists_injective_path_range_eq
  have hsub : sphere (-1) 1 ⊆ figureEight := figureEight_def ▸ subset_union_left
  exact (isJordanCurve_sphere (-1) one_pos).not_isArcBetween_of_subset hsub
    (isArcBetween_iff.2 ⟨γ, hγ⟩)

/-! ### Indiscrete spaces -/

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- Every map from the unit interval to an indiscrete space is a path. So there are injective paths
in every indiscrete space with enough points, for instance in the unit interval with the indiscrete
topology. -/
theorem exists_path_coe_eq_of_indiscreteTopology [IndiscreteTopology X] (f : unitInterval → X) :
    ∃ γ : Path (f 0) (f 1), ⇑γ = f :=
  ⟨⟨⟨f, continuous_of_indiscreteTopology⟩, rfl, rfl⟩, rfl⟩

/-- A path in an indiscrete space is not an embedding, whether or not it is injective. -/
theorem _root_.Path.not_isEmbedding_of_indiscreteTopology [IndiscreteTopology X] (γ : Path x y) :
    ¬ IsEmbedding γ := fun h ↦
  zero_ne_one (h.isInducing.inseparable_iff.1 (.all (γ 0) (γ 1))).eq

/-- No point disconnects the range of a path in an indiscrete space. -/
theorem _root_.Path.isPreconnected_range_sdiff_singleton_of_indiscreteTopology
    [IndiscreteTopology X] (γ : Path x y) (z : X) : IsPreconnected (range γ \ {z}) :=
  isPreconnected_iff_preconnectedSpace.2 inferInstance

/-! ### The sides of a triangle -/

/-- The corners of a triangle in the plane, the first one repeated at the end. -/
noncomputable def corner : Fin 4 → ℂ := ![0, 1, Complex.I, 0]

/-- The list of the corners of the triangle. -/
theorem corner_def : corner = ![0, 1, Complex.I, 0] := by rw [corner]

/-- The first corner of the triangle is `0`. -/
@[simp] theorem corner_zero : corner 0 = 0 := by simp [corner_def]

/-- The second corner of the triangle is `1`. -/
@[simp] theorem corner_one : corner 1 = 1 := by simp [corner_def]

/-- The third corner of the triangle is `i`. -/
@[simp] theorem corner_two : corner 2 = Complex.I := by simp [corner_def]

/-- The last corner of the triangle is the first one again. -/
@[simp] theorem corner_three : corner 3 = 0 := by simp [corner_def]

/-- The three sides of the triangle, as paths from each corner to the next one. -/
noncomputable def side (i : Fin 3) : Path (corner i.castSucc) (corner i.succ) :=
  Path.segment _ _

/-- Each side of the triangle is the straight path between its corners. -/
theorem side_def (i : Fin 3) : side i = Path.segment (corner i.castSucc) (corner i.succ) := by
  rw [side]

/-- The sides of the triangle are arcs. -/
theorem injective_side (i : Fin 3) : Injective (side i) :=
  Path.segment_injective_of_ne (by fin_cases i <;> simp [Complex.ext_iff])

/-- Each side of the triangle meets the next one exactly in their common corner. -/
theorem range_side_inter_range_side {i j : Fin 3} (hij : (i : ℕ) + 1 = j) :
    range (side i) ∩ range (side j) = {corner i.succ} := by
  rw [side_def, side_def, Path.range_segment, Path.range_segment, segment_symm]
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    refine segment_inter_eq_endpoint_of_linearIndependent_sub ℝ
      (LinearIndependent.pair_iff.2 fun s t hst ↦ ?_) <;>
    simp [Complex.ext_iff] at hst ⊢ <;> grind

/-- No injective path joins the first corner to the last one, since they are equal. So a chain of
arcs need not concatenate to an arc when two arcs that are not consecutive meet, here the first and
the third side. -/
theorem not_injective_path_corner (γ : Path (corner 0) (corner (Fin.last 3))) : ¬ Injective γ :=
  fun hγ ↦ (isArcBetween_range hγ).ne rfl

/-! ### Following an arc until it hits a set -/

/-- No arc that starts at a point of a set `K` meets `K` only in its second end. -/
theorem not_exists_injective_path_inter_eq_singleton {K : Set X} (hx : x ∈ K) :
    ¬ ∃ z ∈ K, ∃ δ : Path x z, Injective δ ∧ range δ ∩ K = {z} := by
  rintro ⟨z, -, δ, hδ, h⟩
  exact (isArcBetween_range hδ).ne (h.subset ⟨δ.source_mem_range, hx⟩)

end TauCeti.Examples.Arc
