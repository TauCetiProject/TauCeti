/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms
public import TauCeti.Data.Setoid.Pair
import TauCeti.Data.Setoid.Cover
import TauCeti.Order.ModularLattice.Atomistic

/-!
# The lattice of equivalence relations is atomistic and upper semimodular

The equivalence relations on a type `α`, ordered by inclusion of relations, are the partitions of
`α` ordered by refinement. This file shows that every equivalence relation is a join of atoms, the
atoms being the relations `TauCeti.pairSetoid x y` whose only nontrivial class is `{x, y}`, and that
the lattice is upper semimodular. For finite `α` it is therefore a geometric lattice. Neither
property needs `α` to be finite.

Semimodularity rests on the description `Setoid.sup_pairSetoid_rel` of the join of `r` with
`pairSetoid x y`: it merges the class of `x` with the class of `y` and leaves the other classes
alone, so it covers `r` unless `r` already relates `x` and `y`.

## Main results

* `Setoid.isAtom_iff`: the atoms are the relations `pairSetoid x y` with `x ≠ y`.
* `Setoid.covBy_sup_pairSetoid_iff`: when the join of `r` with `pairSetoid x y` covers `r`.
* `Setoid.instIsAtomistic`, `Setoid.instIsUpperModularLattice`: the lattice is atomistic and upper
  modular.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §3.3 (geometric lattices) and Example 3.10.4 (the partition lattice).
* J. P. S. Kung, G.-C. Rota and C. H. Yan, *Combinatorics: The Rota Way*, Cambridge University
  Press, 2009 (the partition lattice as a geometric lattice).
-/

public section

variable {α : Type*} {r : Setoid α} {x y : α}

open TauCeti

namespace Setoid

/-- The join of `r` with `pairSetoid x y` covers `r` exactly when `r` does not relate `x` and
`y`. -/
@[simp]
theorem covBy_sup_pairSetoid_iff (r : Setoid α) : r ⋖ r ⊔ pairSetoid x y ↔ ¬r x y := by
  refine ⟨fun h hxy ↦ h.ne (sup_eq_left.2 (pairSetoid_le_iff.2 hxy)).symm, fun h ↦
    covBy_iff_rel.2 ⟨x, y, h, fun u v ↦ r.sup_pairSetoid_rel.trans ?_⟩⟩
  have := @r.symm'
  have := @r.trans'
  grind

end Setoid

/-- `pairSetoid x y` is an atom of the lattice of equivalence relations exactly when `x ≠ y`. -/
@[simp]
theorem TauCeti.isAtom_pairSetoid_iff : IsAtom (pairSetoid x y) ↔ x ≠ y := by
  simpa [Setoid.bot_def] using (⊥ : Setoid α).covBy_sup_pairSetoid_iff (x := x) (y := y)

namespace Setoid

/-- The atoms of the lattice of equivalence relations are the relations with a single nontrivial
class, which has two points. -/
protected theorem isAtom_iff : IsAtom r ↔ ∃ x y, x ≠ y ∧ r = pairSetoid x y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨x, y, hr, hxy⟩ : ∃ x y, r x y ∧ x ≠ y := by
      simpa only [le_def, bot_def, not_forall, exists_prop] using h.bot_lt.not_ge
    exact ⟨x, y, hxy,
      ((h.le_iff_eq (pairSetoid_eq_bot_iff.not.2 hxy)).1 (pairSetoid_le_iff.2 hr)).symm⟩
  · rintro ⟨x, y, hxy, rfl⟩
    exact isAtom_pairSetoid_iff.2 hxy

/-- The lattice of equivalence relations on any type is atomistic: `r` is the join of the relations
`pairSetoid x y` for the pairs of distinct points `x`, `y` that `r` relates. -/
instance instIsAtomistic : IsAtomistic (Setoid α) where
  isLUB_atoms r := by
    refine ⟨{t | ∃ x y, x ≠ y ∧ r x y ∧ t = pairSetoid x y}, ⟨?_, fun t ht x y hr ↦ ?_⟩, ?_⟩
    · rintro _ ⟨x, y, -, hr, rfl⟩
      exact pairSetoid_le_iff.2 hr
    · obtain rfl | hxy := eq_or_ne x y
      · exact t.refl' x
      · exact pairSetoid_le_iff.1 (ht ⟨x, y, hxy, hr, rfl⟩)
    · rintro _ ⟨x, y, hxy, -, rfl⟩
      exact isAtom_pairSetoid_iff.2 hxy

/-- The lattice of equivalence relations on any type is upper semimodular. -/
instance instIsUpperModularLattice : IsUpperModularLattice (Setoid α) := by
  refine isUpperModularLattice_iff_forall_isAtom_covBy_sup.2 fun a r ha har ↦ ?_
  obtain ⟨x, y, -, rfl⟩ := Setoid.isAtom_iff.1 ha
  rw [sup_comm, covBy_sup_pairSetoid_iff]
  exact fun h ↦ har (pairSetoid_le_iff.2 h)

end Setoid
