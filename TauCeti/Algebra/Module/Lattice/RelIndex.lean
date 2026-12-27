/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.GroupTheory.Index
import TauCeti.Algebra.Module.Lattice

/-!
# Finite relative index of a full lattice in the span of a finite family

Let `L` be a full `ℤ`-lattice in a `ℚ`-vector space `E` and `r` a finite family in `E`. The
`ℤ`-span `ℤ·r` of `r` is finitely generated, hence a `ℤ`-lattice (`Submodule.IsLattice.of_fg`),
and a full lattice has finite relative index in every lattice
(`Submodule.IsFullLattice.isFiniteRelIndex`), so `[ℤ·r : ℤ·r ∩ L]` is finite.

## Main results

* `Submodule.IsFullLattice.relIndex_span_ne_zero`: for a full lattice `L` and a finite family
  `r`, the relative index `[ℤ·r : ℤ·r ∩ L]` is nonzero, that is finite.
-/

public section

/-- A full lattice in a `ℚ`-vector space meets the `ℤ`-span of a finite family in a subgroup of
finite index in that span. -/
theorem Submodule.IsFullLattice.relIndex_span_ne_zero {E ι : Type*} [AddCommGroup E] [Module ℚ E]
    [Finite ι] (L : Submodule ℤ E) [L.IsFullLattice ℚ] (r : ι → E) :
    L.toAddSubgroup.relIndex (span ℤ (Set.range r)).toAddSubgroup ≠ 0 :=
  have : (span ℤ (Set.range r)).IsLattice ℚ := .of_fg ℚ (fg_span (Set.finite_range r))
  AddSubgroup.IsFiniteRelIndex.relIndex_ne_zero
