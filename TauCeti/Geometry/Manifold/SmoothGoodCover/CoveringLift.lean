/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import TauCeti.Geometry.Manifold.SmoothGoodCover.Basic
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Covering.LiftOn

/-!
# Lifting functions on the overlaps of a good cover through a covering map

The intersection of two members of a smooth good cover is empty or contractible, so a function
continuous on it lifts through any surjective covering map. For the covering `Circle.exp` the lifts
are logarithms of circle-valued functions.

## Main results

* `TauCeti.SmoothGoodCover.exists_continuousOn_inter_lift`: existence of the lift.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Springer GTM 82 (1982), §5
  (good covers).
-/

public section

open Set TopologicalSpace
open scoped Manifold

namespace TauCeti.SmoothGoodCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (C : SmoothGoodCover I (M := M))

/-- **Functions on the overlaps of a good cover lift through covering maps.** A function continuous
on the intersection of two members of a smooth good cover has a continuous lift there through any
surjective covering map `p`. -/
theorem exists_continuousOn_inter_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : Y → X} (hp : IsCoveringMap p) (hsurj : Function.Surjective p) (i j : C.Index) {f : M → X}
    (hf : ContinuousOn f ((C.openSet i : Set M) ∩ C.openSet j)) :
    ∃ g : M → Y, ContinuousOn g ((C.openSet i : Set M) ∩ C.openSet j) ∧
      ∀ x ∈ (C.openSet i : Set M) ∩ C.openSet j, p (g x) = f x := by
  classical
  obtain h₀ | ⟨a, ha⟩ := ((C.openSet i : Set M) ∩ C.openSet j).eq_empty_or_nonempty
  · exact ⟨fun x ↦ (hsurj (f x)).choose, by simp [h₀], by simp [h₀]⟩
  have h : ((({i, j} : Finset C.Index).inf C.openSet : Opens M) : Set M) =
      (C.openSet i : Set M) ∩ C.openSet j := by simp
  rw [← h] at hf ha ⊢
  have := C.contractibleSpace_inf {i, j} (Finset.insert_nonempty i {j}) ⟨a, ha⟩
  have := I.locallyPathConnectedSpace_of_chartedSpace
    (({i, j} : Finset C.Index).inf C.openSet : Opens M)
  obtain ⟨y, hy⟩ := hsurj (f a)
  obtain ⟨g, hg, -, hgf⟩ := hp.exists_continuousOn_lift hf ha hy
  exact ⟨g, hg, hgf⟩

end TauCeti.SmoothGoodCover
