/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Topology.Constructions.GenericPoint
import Mathlib.Order.Filter.Cofinite

/-!
# Failure of the closed diagonal condition near infinity

Adjoin a generic point to the one-point compactification of the natural numbers.
Every neighbourhood of infinity contains infinitely many finite indices. The map that
collapses the original space to a single point therefore has a nonclosed relative diagonal
on every such neighbourhood. This file formalizes only the topological part of the
non-example to dropping separatedness: the space `{η} ∪ (ℕ ∪ {∞})` with its generic
point `η`.

## References

* Peter Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, §11,
  Proposition 11.30, pp. 68–69, for the two-out-of-three property.
-/

public section

open Set Filter Topology
open scoped OnePoint

namespace TauCeti

attribute [local instance] genericPointTopology

/-- Every neighbourhood of infinity contains infinitely many finite indices. -/
theorem genericPointTopology.infinite_nat_mem_of_mem_nhds_infty
    (U : Set (Option (OnePoint ℕ))) (hU : U ∈ 𝓝 (some ∞)) :
    {n : ℕ | some (n : OnePoint ℕ) ∈ U}.Infinite := by
  have he : ∀ᶠ n : ℕ in atTop, some (n : OnePoint ℕ) ∈ U :=
    (OnePoint.continuous_iff_from_nat _).mp genericPointTopology.continuous_some hU
  exact Nat.frequently_atTop_iff_infinite.mp he.frequently

/-- On every neighbourhood of infinity the diagonal over the two-point set is not closed. -/
theorem genericPointTopology.not_isClosed_pullbackDiagonal_of_mem_nhds_infty
    (U : Set (Option (OnePoint ℕ))) (hU : U ∈ 𝓝 (some ∞)) :
    ¬ IsClosed (Function.pullbackDiagonal (fun x : U => x.val.map (fun _ => ()))) := by
  have hη : U ∈ (pure none : Filter (Option (OnePoint ℕ))) :=
    specializes_iff_pure.mp (genericPointTopology.none_specializes (some ∞)) hU
  obtain ⟨a, ha, b, hb, hab⟩ :=
    (genericPointTopology.infinite_nat_mem_of_mem_nhds_infty U hU).nontrivial
  rw [← isSeparatedMap_iff_isClosed_diagonal,
    genericPointTopology.isSeparatedMap_iff_injective (mem_pure.mp hη)]
  intro hinj
  have hxy : (⟨some (a : OnePoint ℕ), ha⟩ : U) = ⟨some (b : OnePoint ℕ), hb⟩ := hinj rfl
  exact hab (OnePoint.coe_injective (Option.some.inj (congrArg Subtype.val hxy)))

end TauCeti
