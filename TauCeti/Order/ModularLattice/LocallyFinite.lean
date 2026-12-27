/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.ModularLattice

import Mathlib.Order.Interval.Finset.Basic
import TauCeti.Order.ModularLattice.Cover

/-!
# Weak upper modularity in locally finite lattices

A lattice is *weakly upper modular* (`IsWeakUpperModularLattice`) when `a ⊔ b` covers `a` and `b`
whenever `a` and `b` both cover `a ⊓ b`; this is Stanley's definition of a semimodular lattice. It
is *upper modular* (`IsUpperModularLattice`) when `b` is covered by `a ⊔ b` as soon as `a` covers
`a ⊓ b`. Mathlib proves that upper modularity implies weak upper modularity. This file proves the
converse for locally finite lattices, so that the two notions of semimodularity agree there, and
results such as Rota's sign theorem for the Möbius function apply under either hypothesis.

## Main results

* `TauCeti.isUpperModularLattice_of_isWeakUpperModularLattice`: a locally finite weakly upper
  modular lattice is upper modular.
* `TauCeti.isUpperModularLattice_iff_isWeakUpperModularLattice`: for locally finite lattices the two
  notions agree.

## Implementation notes

In a locally finite lattice, comparable elements are joined by a finite sequence of covers, so this
is a case of `TauCeti.isUpperModularLattice_of_reflTransGen_covBy`. That argument avoids the detour
of [EC1, Prop. 3.3.2] through gradings and submodularity of the rank.

## References

* [EC1] R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University
  Press, 2012, §3.3 and Proposition 3.3.2.
-/

public section

variable {α : Type*} [Lattice α] [LocallyFiniteOrder α]

namespace TauCeti

/-- In a locally finite lattice, Stanley's semimodularity implies upper semimodularity: if `a ⊔ b`
covers `a` and `b` whenever `a` and `b` both cover `a ⊓ b`, then `a ⊓ b ⋖ a` implies
`b ⋖ a ⊔ b`. -/
theorem isUpperModularLattice_of_isWeakUpperModularLattice [IsWeakUpperModularLattice α] :
    IsUpperModularLattice α :=
  isUpperModularLattice_of_reflTransGen_covBy fun _ _ ↦ le_iff_reflTransGen_covBy.1

/-- In a locally finite lattice, upper semimodularity (`a ⊓ b ⋖ a` implies `b ⋖ a ⊔ b`) is
equivalent to Stanley's semimodularity (`a ⊓ b ⋖ a` and `a ⊓ b ⋖ b` imply `a ⋖ a ⊔ b`). -/
theorem isUpperModularLattice_iff_isWeakUpperModularLattice :
    IsUpperModularLattice α ↔ IsWeakUpperModularLattice α :=
  ⟨fun _ => inferInstance, fun _ => isUpperModularLattice_of_isWeakUpperModularLattice⟩

end TauCeti
