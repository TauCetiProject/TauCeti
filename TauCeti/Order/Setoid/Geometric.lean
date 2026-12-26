/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms
public import Mathlib.Order.ModularLattice
public import Mathlib.Order.Setoid.Basic
import TauCeti.Order.ModularLattice.Atomistic

/-!
# The lattice of equivalence relations is atomistic and upper semimodular

The equivalence relations on a type `α`, ordered by inclusion of relations, are the partitions of
`α` ordered by refinement. This file shows that every equivalence relation is a join of atoms, the
atoms being the relations `TauCeti.pairSetoid x y` whose only nontrivial class is `{x, y}`, and that
the lattice is upper semimodular. For finite `α` it is therefore a geometric lattice. Neither
property needs `α` to be finite.

Semimodularity rests on the description of the join of `r` with `pairSetoid x y`: it merges the
class of `x` with the class of `y` and leaves the other classes alone, so it covers `r` unless `r`
already relates `x` and `y`.

## Main definitions

* `TauCeti.pairSetoid x y`: the equivalence relation relating `x` and `y` and no other two distinct
  points.

## Main results

* `TauCeti.pairSetoid_le_iff`: `pairSetoid x y ≤ r` exactly when `r` relates `x` and `y`.
* `TauCeti.ker_ite_eq_pairSetoid`: `pairSetoid x y` as the kernel of the map identifying `x` with
  `y`.
* `Setoid.isAtom_iff`: the atoms are the relations `pairSetoid x y` with `x ≠ y`.
* `Setoid.sup_pairSetoid_rel`, `Setoid.covBy_sup_pairSetoid_iff`: the join of `r` with
  `pairSetoid x y`, and when it covers `r`.
* `Setoid.instIsAtomistic`, `Setoid.instIsUpperModularLattice`: the lattice is atomistic and upper
  modular.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §3.3 (geometric lattices) and Example 3.10.4 (the partition lattice).
* J. P. S. Kung, G.-C. Rota and C. H. Yan, *Combinatorics: The Rota Way*, Cambridge University
  Press, 2009 (the partition lattice as a geometric lattice).
-/

public section

variable {α : Type*} {r : Setoid α} {x y u v : α}

namespace TauCeti

/-- The equivalence relation on `α` that relates `x` and `y` and no other two distinct points: its
classes are `{x, y}` and the singletons of the other points. It is equality if `x = y`. -/
def pairSetoid (x y : α) : Setoid α where
  r u v := u = v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  iseqv := by constructor <;> grind

/-- Two points are related by `pairSetoid x y` exactly when they are equal or are `x` and `y` in
some order. -/
@[simp]
theorem pairSetoid_rel : pairSetoid x y u v ↔ u = v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) :=
  .rfl

/-- `pairSetoid x y` is the least equivalence relation relating `x` and `y`. -/
@[simp]
theorem pairSetoid_le_iff : pairSetoid x y ≤ r ↔ r x y := by
  refine ⟨fun h ↦ h (pairSetoid_rel.2 (.inr (.inl ⟨rfl, rfl⟩))), fun h u v huv ↦ ?_⟩
  obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := pairSetoid_rel.1 huv
  exacts [r.refl' u, h, r.symm' h]

/-- `pairSetoid x y` does not depend on the order of `x` and `y`. -/
theorem pairSetoid_comm (x y : α) : pairSetoid x y = pairSetoid y x :=
  Setoid.ext fun u v ↦ by simp only [pairSetoid_rel, or_comm]

/-- `pairSetoid x y` is equality exactly when `x = y`. -/
@[simp]
theorem pairSetoid_eq_bot_iff : pairSetoid x y = ⊥ ↔ x = y := by
  rw [← le_bot_iff, pairSetoid_le_iff, Setoid.bot_def]

/-- `pairSetoid x x` is equality. -/
@[simp]
theorem pairSetoid_self (x : α) : pairSetoid x x = ⊥ :=
  pairSetoid_eq_bot_iff.2 rfl

/-- The kernel of the map that sends `x` to `y` and fixes all other points is `pairSetoid x y`. -/
theorem ker_ite_eq_pairSetoid [DecidableEq α] (x y : α) :
    Setoid.ker (fun z ↦ if z = x then y else z) = pairSetoid x y :=
  Setoid.ext fun u v ↦ by
    rw [Setoid.ker_def, pairSetoid_rel]
    grind

end TauCeti

open TauCeti

namespace Setoid

/-- The join of `r` with `pairSetoid x y` merges the classes of `x` and `y`: it relates two points
exactly when `r` relates them, or relates one of them to `x` and the other to `y`. -/
@[simp]
theorem sup_pairSetoid_rel (r : Setoid α) :
    (r ⊔ pairSetoid x y) u v ↔ r u v ∨ (r u x ∧ r y v) ∨ (r u y ∧ r x v) := by
  constructor
  · -- The right-hand side is an equivalence relation above `r` that relates `x` and `y`.
    let t : Setoid α :=
      { r := fun u v ↦ r u v ∨ (r u x ∧ r y v) ∨ (r u y ∧ r x v)
        iseqv := by
          have := @r.refl'
          have := @r.symm'
          have := @r.trans'
          constructor <;> grind }
    have hr : r ≤ t := fun _ _ h ↦ .inl h
    have hxy : pairSetoid x y ≤ t := pairSetoid_le_iff.2 (.inr (.inl ⟨r.refl' x, r.refl' y⟩))
    exact fun h ↦ sup_le hr hxy h
  · have hr : r ≤ r ⊔ pairSetoid x y := le_sup_left
    have hxy : (r ⊔ pairSetoid x y) x y := pairSetoid_le_iff.1 le_sup_right
    rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact hr h
    · exact Setoid.trans' _ (hr h) (Setoid.trans' _ hxy (hr h'))
    · exact Setoid.trans' _ (hr h) (Setoid.trans' _ (Setoid.symm' _ hxy) (hr h'))

/-- The join of `r` with `pairSetoid x y` covers `r` exactly when `r` does not relate `x` and
`y`. -/
@[simp]
theorem covBy_sup_pairSetoid_iff (r : Setoid α) : r ⋖ r ⊔ pairSetoid x y ↔ ¬r x y := by
  rw [← pairSetoid_le_iff]
  refine ⟨fun h hle ↦ h.ne (sup_eq_left.2 hle).symm, fun h ↦ ⟨left_lt_sup.2 h, fun t hrt ht ↦ ?_⟩⟩
  -- `t` relates two points `u`, `v` that `r` does not, one in the class of `x`, one in that of `y`.
  obtain ⟨u, v, huv, hr⟩ : ∃ u v, t u v ∧ ¬r u v := by
    simpa only [le_def, not_forall, exists_prop] using hrt.not_ge
  refine ht.not_ge (sup_le hrt.le (pairSetoid_le_iff.2 ?_))
  obtain ⟨hu, hv⟩ | ⟨hu, hv⟩ := (r.sup_pairSetoid_rel.1 (ht.le huv)).resolve_left hr
  · exact t.trans' (t.symm' (hrt.le hu)) (t.trans' huv (t.symm' (hrt.le hv)))
  · exact t.trans' (hrt.le hv) (t.trans' (t.symm' huv) (hrt.le hu))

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
    refine ⟨x, y, hxy, ((h.le_iff.1 (pairSetoid_le_iff.2 hr)).resolve_left ?_).symm⟩
    exact pairSetoid_eq_bot_iff.not.2 hxy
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
