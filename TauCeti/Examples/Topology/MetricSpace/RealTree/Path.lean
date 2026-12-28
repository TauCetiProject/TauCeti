/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.Path
public import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Topology.JordanCurve.Path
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
  -- Two distinct points cut the circle into two arcs that meet only there. So the point halfway
  -- along the second arc is not on the first one.
  have hC : IsJordanCurve (univ : Set UnitAddCircle) :=
    isJordanCurve_iff.2 ⟨(Homeomorph.Set.univ _).trans (AddCircle.homeomorphCircle one_ne_zero)⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne UnitAddCircle
  obtain ⟨p, q, hp, hq, -, hpq⟩ :=
    hC.exists_injective_path_range_union_eq_and_inter_eq_pair (mem_univ x) (mem_univ y) hxy
  refine ⟨x, y, p, q, hp, hq, fun ⟨φ, hφ⟩ ↦ ?_⟩
  have hhalf : half ∈ Ioo (0 : I) 1 := by
    constructor <;> norm_num [← Subtype.coe_lt_coe]
  have h : q half ∈ range q \ {x, y} :=
    Path.image_Ioo_eq_range_sdiff_endpoints hq ▸ mem_image_of_mem q hhalf
  exact h.2 (hpq ▸ ⟨⟨φ half, (hφ half).symm⟩, h.1⟩)

end TauCeti.Examples.RealTree
