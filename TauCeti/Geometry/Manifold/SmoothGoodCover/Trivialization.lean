/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Basic
public import TauCeti.Geometry.Manifold.SmoothGoodCover.Basic

/-!
# Good covers trivializing fibre bundles

Any two fibre bundles over a manifold, with arbitrary fibres, are trivialized over the members of a
common smooth good cover. Transition functions of both bundles are then defined on the same
overlaps, which are empty or contractible.

## Main results

* `TauCeti.exists_smoothGoodCover_subset_baseSet`: existence of the cover.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Springer GTM 82 (1982), §5
  (good covers and their refinements).
-/

public section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

/-- **Two fibre bundles are trivialized over a common good cover.** Over a Hausdorff, second
countable, finite-dimensional smooth manifold without boundary, two fibre bundles `P` and `Q` have a
smooth good cover `C` and points `u a` such that `C.openSet a` lies in the base sets of the
preferred trivializations of both bundles at `u a`. For a single bundle take `Q = P`. -/
theorem exists_smoothGoodCover_subset_baseSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SecondCountableTopology M]
    (F : Type*) [TopologicalSpace F] (P : M → Type*) [TopologicalSpace (TotalSpace F P)]
    [∀ x, TopologicalSpace (P x)] [FiberBundle F P]
    (F' : Type*) [TopologicalSpace F'] (Q : M → Type*) [TopologicalSpace (TotalSpace F' Q)]
    [∀ x, TopologicalSpace (Q x)] [FiberBundle F' Q] :
    ∃ (C : SmoothGoodCover I (M := M)) (u : C.Index → M),
      (∀ a, (C.openSet a : Set M) ⊆ (trivializationAt F P (u a)).baseSet) ∧
        ∀ a, (C.openSet a : Set M) ⊆ (trivializationAt F' Q (u a)).baseSet := by
  obtain ⟨C, hC⟩ := exists_smoothGoodCover_refining (I := I)
    (fun x : M ↦ (⟨(trivializationAt F P x).baseSet ∩ (trivializationAt F' Q x).baseSet,
      (trivializationAt F P x).open_baseSet.inter
        (trivializationAt F' Q x).open_baseSet⟩ : Opens M))
    fun x ↦ ⟨x, mem_baseSet_trivializationAt F P x, mem_baseSet_trivializationAt F' Q x⟩
  choose u hu using hC
  exact ⟨C, u, fun a _ hx ↦ (hu a hx).1, fun a _ hx ↦ (hu a hx).2⟩

end TauCeti
