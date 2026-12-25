/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms

/-!
# The exchange property of atoms in an upper semimodular lattice

In an upper semimodular lattice with a least element, joining an atom `b` to an element `x` either
gives `x` or an element covering `x`. Hence an element `a` below `b ⊔ x` but not below `x`
satisfies `a ⊔ x = b ⊔ x`, and `b` lies below `a ⊔ x`. This is the lattice form of the
Mac Lane–Steinitz exchange property. By this property, sending a set of atoms to the atoms below
joins of its finite subsets is the closure operator of a matroid on the atoms.

## Main results

* `IsAtom.le_sup_of_le_sup`: if `b` is an atom, `a ≤ b ⊔ x` and `¬a ≤ x`, then `b ≤ a ⊔ x`.

## References

* G. Birkhoff, *Lattice Theory*, 3rd ed., AMS Colloquium Publications 25 (1967), Chapter IV
  (geometric lattices).
-/

public section

/-- **Exchange property of atoms.** In an upper semimodular lattice, if `b` is an atom and `a` lies
below `b ⊔ x` but not below `x`, then `b` lies below `a ⊔ x`. -/
theorem IsAtom.le_sup_of_le_sup {α : Type*} [Lattice α] [OrderBot α] [IsUpperModularLattice α]
    {a b x : α} (hb : IsAtom b) (h : a ≤ b ⊔ x) (ha : ¬a ≤ x) : b ≤ a ⊔ x := by
  have hbx : ¬b ≤ x := fun hbx ↦ ha (h.trans_eq (sup_eq_right.2 hbx))
  have hcov : x ⋖ b ⊔ x :=
    covBy_sup_of_inf_covBy_left ((hb.not_le_iff_disjoint.1 hbx).eq_bot ▸ hb.bot_covBy)
  have hsup : a ⊔ x = b ⊔ x :=
    (hcov.eq_or_eq le_sup_right (sup_le h le_sup_right)).resolve_left
      fun he ↦ ha (sup_eq_right.1 he)
  exact hsup ▸ le_sup_left
