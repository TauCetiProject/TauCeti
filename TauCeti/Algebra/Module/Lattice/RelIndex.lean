/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.GroupTheory.Index
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Finite relative indices of lattices

Let `L` be a full `ℤ`-lattice in a `ℚ`-vector space `E` and `r` a finite family in `E`. The
`ℤ`-span `ℤ·r` of `r` is finitely generated, hence a `ℤ`-lattice (`Submodule.IsLattice.of_fg`),
and a full lattice has finite relative index in every lattice
(`Submodule.IsFullLattice.isFiniteRelIndex`), so `[ℤ·r : ℤ·r ∩ L]` is finite.

Over an arbitrary field `K` of characteristic zero, such as `ℝ`, two full `ℤ`-lattices need not be
commensurable, but a subgroup `N` of a `ℤ`-lattice `M` has finite index when it spans the same
`K`-subspace.

## Main results

* `Submodule.IsLattice.relIndex_ne_zero`: a subgroup of a `ℤ`-lattice with the same `K`-span has
  finite index.
* `Submodule.IsFullLattice.relIndex_span_ne_zero`: for a full lattice `L` and a finite family
  `r`, the relative index `[ℤ·r : ℤ·r ∩ L]` is nonzero, that is finite.
-/

public section

/-- A subgroup `N` of a `ℤ`-lattice `M` in a vector space over a field `K` of characteristic zero
has finite index in `M` if `M` lies in the `K`-span of `N`. -/
theorem Submodule.IsLattice.relIndex_ne_zero (K : Type*) {E : Type*} [Field K] [CharZero K]
    [AddCommGroup E] [Module K E] {M N : Submodule ℤ E} [M.IsLattice K] (hNM : N ≤ M)
    (hspan : (M : Set E) ⊆ span K (N : Set E)) :
    N.toAddSubgroup.relIndex M.toAddSubgroup ≠ 0 := by
  have := IsLattice.finite K M
  have := IsLattice.free K M
  have : N.IsLattice K := IsLattice.mono K hNM
  have hrank : Module.finrank ℤ (N.submoduleOf M) = Module.finrank ℤ M := by
    rw [(submoduleOfEquivOfLe hNM).finrank_eq, ← IsLattice.finrank_span_eq_finrank K N,
      ← IsLattice.finrank_span_eq_finrank K M, (span_mono hNM).antisymm (span_le.2 hspan)]
  have := finiteQuotientOfFreeOfRankEq _ hrank
  rw [← natCard_quotient_submoduleOf, Nat.card_congr (quotientAddSubgroupEquiv _).toEquiv]
  exact Nat.card_pos.ne'

/-- A full lattice in a `ℚ`-vector space meets the `ℤ`-span of a finite family in a subgroup of
finite index in that span. -/
theorem Submodule.IsFullLattice.relIndex_span_ne_zero {E ι : Type*} [AddCommGroup E] [Module ℚ E]
    [Finite ι] (L : Submodule ℤ E) [L.IsFullLattice ℚ] (r : ι → E) :
    L.toAddSubgroup.relIndex (span ℤ (Set.range r)).toAddSubgroup ≠ 0 :=
  have : (span ℤ (Set.range r)).IsLattice ℚ := .of_fg ℚ (fg_span (Set.finite_range r))
  AddSubgroup.IsFiniteRelIndex.relIndex_ne_zero
