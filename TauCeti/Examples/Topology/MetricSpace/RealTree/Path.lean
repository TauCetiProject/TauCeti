/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.Path
public import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Algebra.AddCircle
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

/-- The other half-circle `t ↦ -t / 2` from `0` to its antipode, the pointwise negation of
`halfCircle`. -/
noncomputable def halfCircleNeg : Path (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) :=
  halfCircle.neg.cast neg_zero.symm <| by
    rw [← AddCircle.coe_neg, AddCircle.coe_neg_period_div_two]

/-- The points of `halfCircle`. -/
theorem halfCircle_apply (t : I) : halfCircle t = ((t / 2 : ℝ) : UnitAddCircle) := (rfl)

/-- The points of `halfCircleNeg`. -/
theorem halfCircleNeg_apply (t : I) : halfCircleNeg t = ((-(t / 2) : ℝ) : UnitAddCircle) := by
  simp only [halfCircleNeg, Path.cast_coe, Path.neg_apply, halfCircle_apply, AddCircle.coe_neg]

/-- The first half-circle is an injective path. -/
theorem injective_halfCircle : Injective halfCircle := fun s t h ↦ by
  have hmem (r : I) : (r / 2 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨by linarith [r.property.1], by linarith [r.property.2]⟩
  rw [halfCircle_apply, halfCircle_apply,
    AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem s) (hmem t)] at h
  exact Subtype.ext (by linarith)

/-- The other half-circle is an injective path. -/
theorem injective_halfCircleNeg : Injective halfCircleNeg := fun s t h ↦ by
  rw [halfCircleNeg_apply, halfCircleNeg_apply, AddCircle.coe_neg, AddCircle.coe_neg,
    ← halfCircle_apply, ← halfCircle_apply] at h
  exact injective_halfCircle (neg_injective h)

/-- The two half-circles do not differ by any change of time: the point of parameter `1 / 2` of the
second one is not on the first one. So `TauCeti.IsRealTree.existsUnique_orderIso_of_injective` fails
on the circle. -/
example : ¬ ∃ φ : I → I, ∀ t, halfCircleNeg t = halfCircle (φ t) := fun ⟨φ, hφ⟩ ↦ by
  have h := hφ half
  obtain ⟨hφ0, hφ1⟩ := (φ half).property
  rw [halfCircleNeg_apply, halfCircle_apply, coe_half] at h
  have := AddCircle.eq_of_coe_eq_of_abs_sub_lt h (abs_lt.2 ⟨by linarith, by linarith⟩)
  linarith

end TauCeti.Examples.RealTree
