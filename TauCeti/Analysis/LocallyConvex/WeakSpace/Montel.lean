/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Montel
public import TauCeti.Analysis.LocallyConvex.WeakSpace.Bounded

/-!
# Weakly convergent sequences in Montel spaces

In a Hausdorff locally convex Montel space `E` over `ℝ` or `ℂ`, a sequence `x` converges as soon as
the scalar sequence `f (x j)` converges for every continuous linear functional `f`
(`MontelSpace.exists_tendsto_of_forall_tendsto`). So `E` is weakly sequentially complete, and its
weakly convergent sequences converge (`MontelSpace.tendsto_iff_forall_tendsto`).

By Mackey's theorem the terms of such a sequence form a bounded set, whose closure is compact by the
Heine–Borel property. Two cluster points of the sequence have the same image under every continuous
linear functional, so they agree.

## References

* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapter 34.
-/

public section

open Bornology Filter Set Topology

namespace MontelSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [PolynormableSpace 𝕜 E] [SeparatingDual 𝕜 E] [MontelSpace 𝕜 E] {x : ℕ → E}

/-- **Weakly Cauchy sequences in a Montel space converge.** If `f (x j)` converges for every
continuous linear functional `f` on a locally convex Montel space whose dual separates points, then
`x` converges. By the Hahn–Banach theorem the dual of a Hausdorff locally convex space separates
points. -/
theorem exists_tendsto_of_forall_tendsto
    (h : ∀ f : StrongDual 𝕜 E, ∃ c, Tendsto (fun j ↦ f (x j)) atTop (𝓝 c)) :
    ∃ a, Tendsto x atTop (𝓝 a) := by
  have := PolynormableSpace.isTopologicalAddGroup (𝕜 := 𝕜) (E := E)
  have := SeparatingDual.t1Space (R := 𝕜) (V := E)
  -- The terms of the sequence are weakly bounded, hence bounded, hence relatively compact.
  have hb : IsVonNBounded 𝕜 (range x) := TauCeti.isVonNBounded_iff_forall_strongDual.2 fun f ↦ by
    obtain ⟨c, hc⟩ := h f
    simpa only [← range_comp, Function.comp_def] using hc.norm.bddAbove_range
  have hK : IsCompact (closure (range x)) :=
    isCompact_of_isClosed_of_isVonNBounded 𝕜 isClosed_closure hb.closure
  have hmem (j : ℕ) : x j ∈ closure (range x) := subset_closure (mem_range_self j)
  obtain ⟨a, -, ha⟩ := hK.exists_mapClusterPt (f := atTop) (u := x)
    (tendsto_principal.2 (.of_forall hmem))
  refine ⟨a, hK.tendsto_nhds_of_unique_mapClusterPt (.of_forall hmem) fun b _ hb ↦ ?_⟩
  -- Continuous linear functionals do not distinguish two cluster points.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun f ↦ ?_
  obtain ⟨c, hc⟩ := h f
  have key {y : E} (hy : MapClusterPt y atTop x) : f y = c :=
    eq_of_nhds_neBot ((hy.tendsto_comp f.continuous.continuousAt).clusterPt.mono hc)
  rw [key hb, key ha]

/-- In a locally convex Montel space whose dual separates points, a sequence converges to `a` if and
only if it does so weakly. -/
theorem tendsto_iff_forall_tendsto {a : E} :
    Tendsto x atTop (𝓝 a) ↔ ∀ f : StrongDual 𝕜 E, Tendsto (fun j ↦ f (x j)) atTop (𝓝 (f a)) := by
  refine ⟨fun h f ↦ (f.continuous.tendsto a).comp h, fun h ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_tendsto_of_forall_tendsto fun f ↦ ⟨f a, h f⟩
  rwa [← (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun f ↦
    tendsto_nhds_unique ((f.continuous.tendsto b).comp hb) (h f)]

end MontelSpace
