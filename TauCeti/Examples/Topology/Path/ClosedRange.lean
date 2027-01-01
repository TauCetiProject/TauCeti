/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.RatLemmas
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Compactification.OnePoint.Basic
import TauCeti.Topology.Compactification.OnePoint.PathConnected
import TauCeti.Topology.Compactification.OnePoint.Separation
import TauCeti.Topology.Path.LoopCancellation

/-!
# Non-Hausdorff spaces in which the range of every path is closed

A path between distinct points contains an arc between them if the space is Hausdorff, and more
generally if the range of every path in it is closed
(`Path.exists_injective_path_range_subset_of_isClosed_range`). The one-point compactifications in
this file show that the second condition is strictly weaker than the first.

* In the one-point compactification of `ℚ`, the image of every compact space is closed, but the
  space is not Hausdorff.
* The same holds for the one-point compactification of an infinite-dimensional real normed space,
  such as `ℓ²`. This space is moreover path-connected, so any two of its distinct points are joined
  by an arc, although the theorem for Hausdorff spaces does not apply.

## Main declarations

* `TauCeti.not_t2Space_onePoint_rat`: the one-point compactification of `ℚ` is not Hausdorff.
* `TauCeti.not_t2Space_onePoint_of_not_finiteDimensional`: neither is that of an
  infinite-dimensional topological vector space over a complete nontrivially normed field.

## References

* J. Brazas, *Constructing arcs from paths using Zorn's Lemma*, arXiv:2207.07242, Example 4, for the
  one-point compactification of `ℚ`.
-/

public section

open Function Set

namespace TauCeti

/-- The one-point compactification of `ℚ` is not Hausdorff. -/
theorem not_t2Space_onePoint_rat : ¬ T2Space (OnePoint ℚ) := fun h ↦ by
  have := (OnePoint.t2Space_iff.1 h).2
  obtain ⟨K, hK, h0⟩ := exists_compact_mem_nhds (0 : ℚ)
  simpa [Rat.interior_compact_eq_empty hK] using mem_interior_iff_mem_nhds.2 h0

-- The image of every compact space in the one-point compactification of `ℚ` is closed.
example {K : Type*} [TopologicalSpace K] [CompactSpace K] {f : K → OnePoint ℚ} (hf : Continuous f) :
    IsClosed (range f) :=
  (isCompact_range hf).isClosed_onePoint

/-- The one-point compactification of an infinite-dimensional topological vector space over a
complete nontrivially normed field is not Hausdorff. -/
theorem not_t2Space_onePoint_of_not_finiteDimensional {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] (hE : ¬ FiniteDimensional 𝕜 E) : ¬ T2Space (OnePoint E) := fun h ↦
  have ⟨_, _⟩ := OnePoint.t2Space_iff.1 h
  hE (.of_locallyCompactSpace 𝕜)

-- The image of every compact space in the one-point compactification of a normed space is closed.
example {E K : Type*} [NormedAddCommGroup E] [TopologicalSpace K] [CompactSpace K]
    {f : K → OnePoint E} (hf : Continuous f) : IsClosed (range f) :=
  (isCompact_range hf).isClosed_onePoint

-- The one-point compactification of `ℓ²` is not Hausdorff, but the range of every path in it is
-- closed, so any two distinct points of it are joined by an arc.
example : ¬ T2Space (OnePoint (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
    ∀ x y : OnePoint (lp (fun _ : ℕ ↦ ℝ) 2), x ≠ y → ∃ γ : Path x y, Injective γ := by
  refine ⟨not_t2Space_onePoint_of_not_finiteDimensional (𝕜 := ℝ) lp.not_finite, fun x y hxy ↦ ?_⟩
  obtain ⟨γ, hγ, -⟩ := (PathConnectedSpace.somePath x y)
    |>.exists_injective_path_range_subset_of_isClosed_range
      (fun _ _ γ ↦ (isCompact_range γ.continuous).isClosed_onePoint) hxy
  exact ⟨γ, hγ⟩

end TauCeti
