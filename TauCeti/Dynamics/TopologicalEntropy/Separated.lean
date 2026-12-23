/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Rel.Separated
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

/-!
# Dynamically separated sets of a compact space are finite

Let `T` be a self-map of a uniform space, `F` a compact set with `T F ⊆ F` and `U` an entourage. A
subset of `F` whose distinct points `x`, `y` satisfy `(T^[k] x, T^[k] y) ∉ U` for some `k < n` is
finite (`Dynamics.finite_of_isSeparated_dynEntourage`). On a metric space, with
`U = {p | dist p.1 p.2 ≤ δ}`, these are the `(n, δ)`-separated subsets of `F` in the sense of Bowen.
The map `T` need not be continuous.

Being separated for the dynamical entourage is weaker than being a dynamical net
(`Dynamics.IsDynNetIn`), whose points have pairwise disjoint Bowen balls.
-/

public section

namespace Dynamics

open Set Uniformity
open scoped SetRel

/-- **Dynamically separated sets are finite.** Let `F` be a compact set with `T F ⊆ F` and `U` an
entourage. A subset of `F` no two points of which stay `U`-close at the times `0, …, n - 1` under
`T` is finite. No continuity of `T` is needed. -/
theorem finite_of_isSeparated_dynEntourage {X : Type*} [UniformSpace X] {T : X → X} {F : Set X}
    {U : SetRel X X} {n : ℕ} {s : Set X} (hF : IsCompact F) (hT : MapsTo T F F) (hU : U ∈ 𝓤 X)
    (hsF : s ⊆ F) (hs : SetRel.IsSeparated (dynEntourage T U n) s) : s.Finite := by
  obtain ⟨V, hV, _, hVU⟩ := comp_symm_mem_uniformity_sets hU
  obtain ⟨t, ht⟩ := exists_isDynCoverOf_of_isCompact_invariant hF hT hV n
  -- Two points of `s` in the same `V`-dynamical ball are `U`-close, so they are equal.
  refine (t.finite_toSet.biUnion (t := fun c ↦ {x ∈ s | (x, c) ∈ dynEntourage T V n}) fun c _ ↦
    Set.Subsingleton.finite fun x hx y hy ↦ ?_).subset fun x hx ↦ ?_
  · by_contra hne
    exact hs hx.1 hy.1 hne <| dynEntourage_monotone T n hVU <| dynEntourage_comp_subset T V V n <|
      SetRel.prodMk_mem_comp hx.2 (SetRel.symm _ hy.2)
  · obtain ⟨c, hc, hxc⟩ := ht (hsF hx)
    exact mem_iUnion₂.2 ⟨c, hc, hx, hxc⟩

end Dynamics
