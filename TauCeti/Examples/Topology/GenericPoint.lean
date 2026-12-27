/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Topology.Constructions.GenericPoint
import Mathlib.Order.Interval.Set.Infinite

/-!
# Failure of the closed diagonal condition near infinity

Adjoin a generic point to the one-point compactification of the natural numbers.
Every neighbourhood of infinity contains infinitely many finite indices. The map that
collapses the original space to a single point therefore has a nonclosed relative diagonal
on every such neighbourhood.
-/

public section

open Set Filter Topology
open scoped OnePoint

namespace TauCeti

attribute [local instance] genericPointTopology

/-- Every neighbourhood of infinity contains infinitely many finite indices. -/
theorem _root_.Set.infinite_nat_mem_of_mem_nhds_infty
    (U : Set (Option (OnePoint ℕ))) (hU : U ∈ 𝓝 (some ∞)) :
    {n : ℕ | some (n : OnePoint ℕ) ∈ U}.Infinite := by
  have he : ∀ᶠ n : ℕ in atTop, some (n : OnePoint ℕ) ∈ U :=
    (OnePoint.continuous_iff_from_nat _).mp genericPointTopology.continuous_some hU
  obtain ⟨n, hn⟩ := eventually_atTop.1 he
  exact (Ici_infinite n).mono fun m hm => hn m hm

/-- On every neighbourhood of infinity the diagonal over the two-point set is not closed. -/
theorem _root_.Set.not_isClosed_pullbackDiagonal_at_infty
    (U : Set (Option (OnePoint ℕ))) (hU : U ∈ 𝓝 (some ∞)) :
    ¬ IsClosed (Function.pullbackDiagonal (fun x : U => x.val.map (fun _ => ()))) := by
  have hη : U ∈ (pure none : Filter (Option (OnePoint ℕ))) :=
    specializes_iff_pure.mp (genericPointTopology.none_specializes (some ∞)) hU
  refine U.not_isClosed_pullbackDiagonal_of_nontrivial (mem_pure.mp hη) ?_
  obtain ⟨m, hm, n, hn, hmn⟩ := (U.infinite_nat_mem_of_mem_nhds_infty hU).nontrivial
  exact ⟨(m : OnePoint ℕ), hm, (n : OnePoint ℕ), hn, fun h => hmn (OnePoint.coe_injective h)⟩

end TauCeti
