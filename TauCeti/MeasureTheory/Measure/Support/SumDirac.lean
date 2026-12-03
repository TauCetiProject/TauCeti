/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support

/-!
# Topological support of a weighted sum of Dirac masses

A weighted sum `Σ_i c_i δ_{x_i}` of Dirac masses, over an arbitrary index type, has every point
`x_i` of nonzero weight in its support, and its support lies in the closure of the set of all the
points `x_i`. When every weight is nonzero, the support is therefore the closure of the set of the
points; in a T1 space, for a finite set of points, it is that set.

## Main results

* `MeasureTheory.Measure.mem_support_sum_smul_dirac` — a point of nonzero weight lies in the
  support.
* `MeasureTheory.Measure.support_sum_smul_dirac_subset` — the support lies in the closure of the
  set of the points.
* `MeasureTheory.Measure.support_sum_smul_dirac` — with nonzero weights, the support is the
  closure of the set of the points.
* `MeasureTheory.Measure.support_sum_subtype_smul_dirac` — the same for the points of a set `X`,
  weighted by a function that does not vanish on `X`: the support is the closure of `X`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι α : Type*} [TopologicalSpace α] [MeasurableSpace α]

/-- In a weighted sum of Dirac masses, every point of nonzero weight lies in the support. -/
theorem mem_support_sum_smul_dirac (x : ι → α) {c : ι → ℝ≥0∞} {i : ι} (hi : c i ≠ 0) :
    x i ∈ (sum fun j ↦ c j • dirac (x j)).support := by
  refine (mem_support_iff_forall _).2 fun U hU ↦ ?_
  calc (0 : ℝ≥0∞) < c i * dirac (x i) U := by
        rw [dirac_apply_of_mem (mem_of_mem_nhds hU), mul_one]
        exact pos_iff_ne_zero.2 hi
    _ = (c i • dirac (x i)) U := by rw [smul_apply, smul_eq_mul]
    _ ≤ (sum fun j ↦ c j • dirac (x j)) U :=
        le_sum (fun j ↦ c j • dirac (x j)) i U

/-- The support of a weighted sum of Dirac masses lies in the closure of the set of its points. -/
theorem support_sum_smul_dirac_subset [OpensMeasurableSpace α] (x : ι → α) (c : ι → ℝ≥0∞) :
    (sum fun j ↦ c j • dirac (x j)).support ⊆ closure (range x) := by
  intro y hy
  by_contra hyx
  refine (notMem_support_iff_exists.2 ⟨(closure (range x))ᶜ,
    isClosed_closure.isOpen_compl.mem_nhds hyx, ?_⟩) hy
  rw [Measure.sum_apply _ isClosed_closure.isOpen_compl.measurableSet]
  refine tsum_eq_zero_iff.2 fun j ↦ ?_
  rw [smul_apply, dirac_apply' _ isClosed_closure.isOpen_compl.measurableSet,
    indicator_of_notMem (notMem_compl_iff.2 (subset_closure (mem_range_self j))), smul_zero]

/-- A weighted sum of Dirac masses with nonzero weights has as support the closure of the set of
its points. -/
theorem support_sum_smul_dirac [OpensMeasurableSpace α] (x : ι → α) {c : ι → ℝ≥0∞}
    (hc : ∀ i, c i ≠ 0) :
    (sum fun j ↦ c j • dirac (x j)).support = closure (range x) :=
  (support_sum_smul_dirac_subset x c).antisymm <| isClosed_support.closure_subset_iff.2 <|
    range_subset_iff.2 fun i ↦ mem_support_sum_smul_dirac x (hc i)

/-- The sum of the Dirac masses at the points of a set `X`, weighted by a function that does not
vanish on `X`, has as support the closure of `X`. In particular, in a T1 space a finite set `X`
is closed, so the support is `X` itself. -/
theorem support_sum_subtype_smul_dirac [OpensMeasurableSpace α] {X : Set α} {w : α → ℝ≥0∞}
    (hw : ∀ x ∈ X, w x ≠ 0) :
    (sum fun x : X ↦ w x • dirac (x : α)).support = closure X := by
  rw [support_sum_smul_dirac _ (fun x : X ↦ hw x x.property), Subtype.range_coe]

end MeasureTheory.Measure
