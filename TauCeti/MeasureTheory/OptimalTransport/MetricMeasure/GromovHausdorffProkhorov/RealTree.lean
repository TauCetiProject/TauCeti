/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Space
public import TauCeti.Topology.MetricSpace.RealTree.Basic
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Continuity
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Continuity
import TauCeti.Topology.MetricSpace.GromovHausdorff.RealTree

/-!
# Gromov–Hausdorff–Prokhorov limits of measured real trees

The classes of compact real trees with a probability measure form a closed subset of the
Gromov–Hausdorff–Prokhorov space `TauCeti.GHPSpace`, and those with a root in addition form a closed
subset of the rooted space `TauCeti.RootedGHPSpace`. So a limit of measured real trees, rooted or
not, is a real tree. No condition is imposed on the measure, whose support may be smaller than the
tree, or on the root.

Whether a class consists of real trees depends only on its image in the Gromov–Hausdorff space, and
the maps that forget the root and the measure are continuous. So both statements follow from the
closedness of the compact real trees in the Gromov–Hausdorff space,
`TauCeti.isClosed_setOf_isRealTree_ghSpace`.

## Main results

* `TauCeti.isClosed_setOf_isRealTree_ghpSpace`: the classes of compact real trees with a
  probability measure form a closed subset of the Gromov–Hausdorff–Prokhorov space.
* `TauCeti.isClosed_setOf_isRealTree_rootedGHPSpace`: the classes of rooted compact real trees with
  a probability measure form a closed subset of the rooted Gromov–Hausdorff–Prokhorov space.
* `MeasureTheory.ProbabilityMeasure.isRealTree_rep_toGHPSpace_iff`,
  `TauCeti.isRealTree_rep_toRootedGHPSpace_iff`: the space chosen in the class of `X` is a real tree
  if and only if `X` is.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, Corollary 3.2, p. 5, for rooted locally compact real trees with a
  locally finite measure.
-/

public section

open MeasureTheory

universe u

namespace TauCeti

section Presentation

variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The space chosen in the Gromov–Hausdorff–Prokhorov class of `(X, μ)` is a real tree if and only
if `X` is. -/
@[simp]
theorem _root_.MeasureTheory.ProbabilityMeasure.isRealTree_rep_toGHPSpace_iff [Nonempty X]
    (μ : ProbabilityMeasure X) : IsRealTree (toGHPSpace X μ).Rep ↔ IsRealTree X := by
  obtain ⟨e, -⟩ := areMeasuredIsometric_iff.1 μ.areMeasuredIsometric_measure_toGHPSpace
  exact e.isRealTree_iff

/-- The space chosen in the rooted Gromov–Hausdorff–Prokhorov class of `(X, x₀, μ)` is a real tree
if and only if `X` is. -/
@[simp]
theorem isRealTree_rep_toRootedGHPSpace_iff (x₀ : X) (μ : ProbabilityMeasure X) :
    IsRealTree (toRootedGHPSpace X x₀ μ).Rep ↔ IsRealTree X := by
  obtain ⟨e, -⟩ := exists_isometryEquiv_rep_toRootedGHPSpace x₀ μ
  exact e.isRealTree_iff

end Presentation

/-- Forgetting the measure of a class does not change whether its spaces are real trees. -/
@[simp]
theorem GHPSpace.isRealTree_rep_toGHSpace_iff (p : GHPSpace) :
    IsRealTree p.toGHSpace.Rep ↔ IsRealTree p.Rep := by
  rw [toGHSpace_def, TauCeti.isRealTree_rep_toGHSpace_iff]

/-- Forgetting the root of a class does not change whether its spaces are real trees. -/
@[simp]
theorem RootedGHPSpace.isRealTree_rep_forgetRoot_iff (p : RootedGHPSpace) :
    IsRealTree p.forgetRoot.Rep ↔ IsRealTree p.Rep := by
  rw [forgetRoot_def, ProbabilityMeasure.isRealTree_rep_toGHPSpace_iff]

/-- **The compact real trees with a probability measure form a closed subset of the
Gromov–Hausdorff–Prokhorov space.** -/
theorem isClosed_setOf_isRealTree_ghpSpace : IsClosed {p : GHPSpace | IsRealTree p.Rep} := by
  simpa using isClosed_setOf_isRealTree_ghSpace.preimage GHPSpace.continuous_toGHSpace

/-- **The rooted compact real trees with a probability measure form a closed subset of the rooted
Gromov–Hausdorff–Prokhorov space.** -/
theorem isClosed_setOf_isRealTree_rootedGHPSpace :
    IsClosed {p : RootedGHPSpace | IsRealTree p.Rep} := by
  simpa using isClosed_setOf_isRealTree_ghpSpace.preimage RootedGHPSpace.continuous_forgetRoot

end TauCeti
