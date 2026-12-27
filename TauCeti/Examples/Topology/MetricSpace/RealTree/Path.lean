/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.Path
public import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.MetricSpace.RealTree.FourPoint

/-!
# Examples of injective paths in real trees

* In the real line, the injective paths from `a` to `b ≥ a` are the strictly increasing ones.
* On the circle, which is not a real tree, the two half-circles from `0` to its antipode are
  injective paths that do not differ by a change of time.
-/

public section

open Function Set unitInterval

namespace TauCeti.Examples.RealTree

/-- For `a ≤ b`, a path from `a` to `b` in the real line is injective if and only if it is strictly
increasing. For `a = b` it is neither. -/
example {a b : ℝ} (hab : a ≤ b) (q : Path a b) : Injective q ↔ StrictMono q := by
  refine ⟨fun hq ↦ ?_, StrictMono.injective⟩
  have hle (t : I) : a ≤ q t := by
    have h : q t ∈ treeSegment a b :=
      isRealTree_real.range_eq_treeSegment_of_injective q hq ▸ mem_range_self t
    rw [Real.treeSegment_eq_uIcc, uIcc_of_le hab] at h
    exact h.1
  have h := (isRealTree_real.injective_iff_strictMono_dist q).1 hq
  simpa only [StrictMono, dist_comm a, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hle _)),
    sub_lt_sub_iff_right] using h

/-- The half-circle `t ↦ t / 2` from `0` to its antipode, on the circle of length `1`. -/
noncomputable def halfCircle : Path (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) where
  toFun t := ((t / 2 : ℝ) : UnitAddCircle)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The other half-circle `t ↦ -t / 2` from `0` to its antipode. -/
noncomputable def halfCircleNeg : Path (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) where
  toFun t := ((-(t / 2) : ℝ) : UnitAddCircle)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := UnitAddCircle.coe_eq_coe_iff.2 ⟨-1, by norm_num⟩

/-- The points of `halfCircle`. -/
theorem halfCircle_apply (t : I) : halfCircle t = ((t / 2 : ℝ) : UnitAddCircle) := (rfl)

/-- The points of `halfCircleNeg`. -/
theorem halfCircleNeg_apply (t : I) : halfCircleNeg t = ((-(t / 2) : ℝ) : UnitAddCircle) := (rfl)

/-- The first half-circle is an injective path. -/
theorem injective_halfCircle : Injective halfCircle := fun s t h ↦ by
  have hmem (r : I) : (r / 2 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨by linarith [r.property.1], by linarith [r.property.2]⟩
  rw [halfCircle_apply, halfCircle_apply,
    AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem s) (hmem t)] at h
  exact Subtype.ext (by linarith)

/-- The other half-circle is an injective path. -/
theorem injective_halfCircleNeg : Injective halfCircleNeg := fun s t h ↦
  injective_halfCircle <| by simpa [halfCircle_apply, halfCircleNeg_apply] using h

/-- The two half-circles do not differ by any change of time: the point of parameter `1 / 2` of the
second one is not on the first one. So `TauCeti.IsRealTree.existsUnique_orderIso_of_injective` fails
on the circle. -/
example : ¬ ∃ φ : I → I, ∀ t, halfCircleNeg t = halfCircle (φ t) := fun ⟨φ, hφ⟩ ↦ by
  have h := hφ half
  rw [halfCircleNeg_apply, halfCircle_apply, coe_half, UnitAddCircle.coe_eq_coe_iff] at h
  obtain ⟨n, hn⟩ := h
  obtain ⟨hφ0, hφ1⟩ := (φ half).property
  have h0 : (-1 : ℝ) < n := by linarith
  have h1 : (n : ℝ) < 0 := by linarith
  norm_cast at h0 h1
  omega

end TauCeti.Examples.RealTree
