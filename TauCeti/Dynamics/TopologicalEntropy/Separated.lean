/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Rel.Separated
public import Mathlib.Dynamics.TopologicalEntropy.DynamicalEntourage
public import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Pi

/-!
# Dynamically separated sets of a compact space are finite

Let `T` be a self-map of a compact uniform space and `U` an entourage. A set whose distinct points
`x`, `y` satisfy `(T^[k] x, T^[k] y) ∉ U` for some `k < n` is finite
(`Dynamics.finite_of_isSeparated_dynEntourage`). On a metric space, with
`U = {p | dist p.1 p.2 ≤ δ}`, these are the `(n, δ)`-separated sets of Bowen. The map `T` need not
be continuous: the orbit segments `(x, T x, …, T^[n - 1] x)` lie in the compact space `Fin n → X`.

Being separated for the dynamical entourage is weaker than being a dynamical net
(`Dynamics.IsDynNetIn`), whose points have pairwise disjoint Bowen balls.
-/

public section

namespace Dynamics

open Set Uniformity
open scoped SetRel

/-- **Dynamically separated sets are finite.** In a compact uniform space, a set of points no two
of which stay `U`-close at the times `0, …, n - 1` under `T` is finite. No continuity of `T` is
needed. -/
theorem finite_of_isSeparated_dynEntourage {X : Type*} [UniformSpace X] [CompactSpace X]
    {T : X → X} {U : SetRel X X} {n : ℕ} {s : Set X} (hU : U ∈ 𝓤 X)
    (hs : SetRel.IsSeparated (dynEntourage T U n) s) : s.Finite := by
  obtain ⟨V, hV, hVsymm, hVU⟩ := comp_symm_mem_uniformity_sets hU
  let orbit (x : X) : Fin n → X := fun k ↦ T^[k] x
  have hW : {p : (Fin n → X) × (Fin n → X) | ∀ k, (p.1 k, p.2 k) ∈ V} ∈ 𝓤 (Fin n → X) := by
    rw [ofPred_forall, Pi.uniformity]
    exact Filter.iInter_mem.2 fun k ↦ Filter.mem_iInf_of_mem k ⟨V, hV, Subset.rfl⟩
  obtain ⟨t, ht, hcover⟩ := isCompact_univ.totallyBounded _ hW
  refine (ht.biUnion (t := fun c ↦ {x ∈ s | ∀ k, (orbit x k, c k) ∈ V}) fun c _ ↦
    Set.Subsingleton.finite fun x hx y hy ↦ ?_).subset fun x hx ↦ ?_
  · refine hs.eq hx.1 hy.1 (not_not.2 (mem_dynEntourage.2 fun k hk ↦ hVU ?_))
    exact ⟨_, hx.2 ⟨k, hk⟩, SetRel.symm V (hy.2 ⟨k, hk⟩)⟩
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcover (mem_univ (orbit x)))
    exact mem_iUnion₂.2 ⟨c, hc, hx, hxc⟩

end Dynamics
