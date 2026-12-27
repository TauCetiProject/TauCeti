/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.Path
public import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Algebra.AddCircle
import TauCeti.Topology.Homotopy.AddCircle
import TauCeti.Topology.MetricSpace.RealTree.FourPoint
import TauCeti.Topology.Path.Basic

/-!
# Examples of injective paths in real trees

* In the real line, the injective paths from `a` to `b ≥ a` are the strictly increasing ones.
* On the circle, which is not a real tree, there are two injective paths with the same ends that do
  not differ by a change of time.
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
  have hd (t : I) : dist a (q t) = q t - a := by
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hle t))]
  intro s t hst
  simpa only [hd, sub_lt_sub_iff_right] using
    (isRealTree_real.injective_iff_strictMono_dist q).1 hq hst

/-- On the circle of length `1` there are two injective paths with the same ends that do not differ
by any change of time, so the conclusion of
`TauCeti.IsRealTree.existsUnique_orderIso_of_injective` fails there. -/
example : ∃ (x y : UnitAddCircle) (p q : Path x y), Injective p ∧ Injective q ∧
    ¬ ∃ φ : I → I, ∀ t, q t = p (φ t) := by
  -- The paths are the two half-circles from `0` to its antipode: the first half of the loop around
  -- the circle, and its second half run backwards. The point `3 / 4` is only on the second one.
  let γ := (ContinuousMap.id UnitAddCircle).toLoop
  -- the loop takes different values at two distinct times less than `1` apart
  have hγ {s t : I} (h : γ s = γ t) (h1 : (s : ℝ) - t < 1) (h2 : (t : ℝ) - s < 1) :
      (s : ℝ) = t := by
    rw [ContinuousMap.toLoop_apply, ContinuousMap.toLoop_apply, mul_one, mul_one] at h
    exact AddCircle.eq_of_coe_eq_of_abs_sub_lt h (abs_sub_lt_iff.2 ⟨h1, h2⟩)
  refine ⟨_, _, γ.firstHalf rfl, (γ.secondHalf rfl).symm, fun s t h ↦ ?_,
    Path.injective_symm_iff.2 fun s t h ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · rw [Path.firstHalf_apply, Path.firstHalf_apply] at h
    have := hγ h (by linarith [s.property.2, t.property.1])
      (by linarith [s.property.1, t.property.2])
    exact Subtype.ext (by linarith)
  · rw [Path.secondHalf_apply, Path.secondHalf_apply] at h
    have := hγ h (by linarith [s.property.2, t.property.1])
      (by linarith [s.property.1, t.property.2])
    exact Subtype.ext (by linarith)
  · have h := hφ half
    rw [Path.symm_apply, comp_apply, Path.secondHalf_apply, Path.firstHalf_apply] at h
    obtain ⟨h0, h1⟩ := (φ half).property
    have := hγ h
    simp only [coe_symm_eq, coe_half] at this
    linarith [this (by linarith) (by linarith)]

end TauCeti.Examples.RealTree
