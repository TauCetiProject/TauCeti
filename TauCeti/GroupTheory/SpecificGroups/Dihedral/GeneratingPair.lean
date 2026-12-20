/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.Data.ZMod.Two

/-!
# Commutators of generating pairs in dihedral groups

Using the generation criteria and commutator formulas from
`TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic`, this file computes the commutators of
generating pairs of `DihedralGroup n`. A rotation `r i` and a reflection `sr j` generate exactly
when `i` is a unit of `ZMod n`, two reflections `sr i` and `sr j` exactly when `j - i` is a unit,
and two rotations never do. The commutators are rotations:
`⁅r i, sr j⁆ = r (2 * i)`, `⁅sr i, r j⁆ = r (-(2 * j))` and
`⁅sr i, sr j⁆ = r (2 * (j - i))`. So for odd `n` the commutator of every generating pair is a
rotation of exact order `n`.

These are the inputs for the cusp invariants and the coarse Nielsen orbits of odd dihedral groups,
which W. Chen uses to show that the order of the commutator of a generating pair, the ramification
index over the cusp at infinity, need not divide the degree of the corresponding component of the
moduli of `G`-level structures over the `j`-line.

## Main results

* `TauCeti.exists_isUnit_commutatorElement_eq_dihedralR_two_mul`: the commutator of a generating
  pair is `r (2 * c)` for a unit `c`, for every `n`.
* `TauCeti.exists_isUnit_commutatorElement_eq_dihedralR` and
  `TauCeti.orderOf_commutatorElement_dihedralGroup`: for odd `n`, the commutator of a generating
  pair is a rotation `r c` with `c` a unit, of order `n`.

## References

* W. Y. Chen, *Nonabelian level structures, Nielsen equivalence, and Markoff triples*,
  Ann. of Math. (2) 199 (2024), 301–443; §4.11.
-/

public section

open scoped commutatorElement

open DihedralGroup Subgroup

namespace TauCeti

variable {n : ℕ}

/-- A generating pair of the dihedral group contains a reflection. -/
theorem notMem_dihedralRotations_or_of_closure_eq_top {u v : DihedralGroup n}
    (h : closure {u, v} = ⊤) : u ∉ dihedralRotations n ∨ v ∉ dihedralRotations n := by
  by_contra! huv
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := And.imp mem_dihedralRotations_iff.mp
    mem_dihedralRotations_iff.mp huv
  exact closure_dihedralR_dihedralR_ne_top i j h

/-- The commutator of a generating pair of `DihedralGroup n` is a rotation `r (2 * c)` with
`c` a unit of `ZMod n`. -/
theorem exists_isUnit_commutatorElement_eq_dihedralR_two_mul {u v : DihedralGroup n}
    (h : closure {u, v} = ⊤) : ∃ c : ZMod n, IsUnit c ∧ ⁅u, v⁆ = r (2 * c) := by
  rcases u with a | a <;> rcases v with b | b
  · exact absurd h (closure_dihedralR_dihedralR_ne_top a b)
  · exact ⟨_, closure_dihedralR_dihedralSr_eq_top_iff.mp h,
      commutatorElement_dihedralR_dihedralSr a b⟩
  · exact ⟨_, (closure_dihedralSr_dihedralR_eq_top_iff.mp h).neg,
      by rw [commutatorElement_dihedralSr_dihedralR, mul_neg]⟩
  · exact ⟨_, closure_dihedralSr_dihedralSr_eq_top_iff.mp h,
      commutatorElement_dihedralSr_dihedralSr a b⟩

/-- For odd `n`, the commutator of a generating pair of `DihedralGroup n` is a rotation `r c` with
`c` a unit of `ZMod n`. -/
theorem exists_isUnit_commutatorElement_eq_dihedralR (hn : Odd n) {u v : DihedralGroup n}
    (h : closure {u, v} = ⊤) : ∃ c : ZMod n, IsUnit c ∧ ⁅u, v⁆ = r c := by
  obtain ⟨c, hc, hcomm⟩ := exists_isUnit_commutatorElement_eq_dihedralR_two_mul h
  exact ⟨2 * c, (ZMod.isUnit_two_iff.mpr hn).mul hc, hcomm⟩

/-- **For odd `n`, the commutator of a generating pair of `DihedralGroup n` has order `n`.** -/
theorem orderOf_commutatorElement_dihedralGroup (hn : Odd n) {u v : DihedralGroup n}
    (h : closure {u, v} = ⊤) : orderOf ⁅u, v⁆ = n := by
  obtain ⟨c, hc, hcomm⟩ := exists_isUnit_commutatorElement_eq_dihedralR hn h
  rw [hcomm, orderOf_dihedralR_of_isUnit hc]

end TauCeti
