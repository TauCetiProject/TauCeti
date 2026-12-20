/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.Subgroup.Closure
import TauCeti.Data.ZMod.Two

/-!
# Generating pairs, commutators and conjugacy of rotations in dihedral groups

This file describes the pairs of elements generating `DihedralGroup n` and their commutators. A
rotation `r i` and a reflection `sr j` generate exactly when `i` is a unit of `ZMod n`, two
reflections `sr i` and `sr j` exactly when `j - i` is a unit, and two rotations never do. The
commutators are rotations: `⁅r i, sr j⁆ = r (2 * i)`, `⁅sr i, r j⁆ = r (-(2 * j))` and
`⁅sr i, sr j⁆ = r (2 * (j - i))`. So for odd `n` the commutator of every generating pair is a
rotation of exact order `n`.

The rotation `r a` is conjugate exactly to `r a` and `r (-a)`, and when `2 * a ≠ 0` its centralizer
is the rotation subgroup.

These are the inputs for the cusp invariants and the coarse Nielsen orbits of odd dihedral groups,
which W. Chen uses to show that the order of the commutator of a generating pair, the ramification
index over the cusp at infinity, need not divide the degree of the corresponding component of the
moduli of `G`-level structures over the `j`-line.

## Main results

* `TauCeti.closure_dihedralR_dihedralSr_eq_top_iff`,
  `TauCeti.closure_dihedralSr_dihedralR_eq_top_iff`,
  `TauCeti.closure_dihedralSr_dihedralSr_eq_top_iff`, `TauCeti.closure_dihedralR_dihedralR_ne_top`:
  the generating pairs of `DihedralGroup n`.
* `TauCeti.commutatorElement_dihedralR_dihedralSr` and its siblings: the commutators.
* `TauCeti.isConj_dihedralR_iff`: the conjugacy class of a rotation.
* `TauCeti.centralizer_dihedralR`: the centralizer of a rotation `r a` with `2 * a ≠ 0`.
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

/-! ### Powers of a rotation -/

/-- The powers of a rotation `r i` are the rotations `r (i * c)`. -/
theorem mem_zpowers_dihedralR_iff {i j : ZMod n} :
    r j ∈ zpowers (r i) ↔ ∃ c : ZMod n, j = i * c := by
  simp only [mem_zpowers_iff, r_zpow, r.injEq]
  refine ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
  exact ⟨k, hc.symm⟩

/-- A reflection is never a power of a rotation. -/
theorem dihedralSr_notMem_zpowers_dihedralR (i j : ZMod n) : sr j ∉ zpowers (r i) := fun h =>
  sr_notMem_dihedralRotations j ((zpowers_le.mpr (r_mem_dihedralRotations i)) h)

/-! ### Commutators -/

/-- Rotations commute. -/
theorem commute_dihedralR_dihedralR (i j : ZMod n) : Commute (r i) (r j) := by
  rw [commute_iff_eq, r_mul_r, r_mul_r, add_comm]

/-- The commutator of two rotations is trivial. -/
@[simp]
theorem commutatorElement_dihedralR_dihedralR (i j : ZMod n) : ⁅r i, r j⁆ = 1 := by
  simp [commutatorElement_def]

/-- The commutator of a rotation `r i` with a reflection is the rotation `r (2 * i)`. -/
@[simp]
theorem commutatorElement_dihedralR_dihedralSr (i j : ZMod n) : ⁅r i, sr j⁆ = r (2 * i) := by
  simp only [commutatorElement_def, r_mul_sr, inv_r, sr_mul_r, inv_sr, sr_mul_sr]
  ring_nf

/-- The commutator of a reflection with a rotation `r j` is the rotation `r (-(2 * j))`. -/
@[simp]
theorem commutatorElement_dihedralSr_dihedralR (i j : ZMod n) :
    ⁅sr i, r j⁆ = r (-(2 * j)) := by
  simp only [commutatorElement_def, sr_mul_r, inv_sr, sr_mul_sr, inv_r, r_mul_r]
  ring_nf

/-- The commutator of two reflections `sr i` and `sr j` is the rotation `r (2 * (j - i))`. -/
@[simp]
theorem commutatorElement_dihedralSr_dihedralSr (i j : ZMod n) :
    ⁅sr i, sr j⁆ = r (2 * (j - i)) := by
  simp only [commutatorElement_def, sr_mul_sr, inv_sr, r_mul_sr]
  ring_nf

/-- Every commutator in a dihedral group is a rotation. -/
theorem commutatorElement_mem_dihedralRotations (u v : DihedralGroup n) :
    ⁅u, v⁆ ∈ dihedralRotations n := by
  rcases u with i | i <;> rcases v with j | j <;> simp

/-! ### Conjugacy classes and centralizers of rotations -/

/-- The rotation `r a` is conjugate exactly to `r a` and `r (-a)`: rotations commute with each
other, and reflections invert them. -/
theorem isConj_dihedralR_iff {a b : ZMod n} : IsConj (r a) (r b) ↔ b = a ∨ b = -a := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g | g, hg⟩
    · left
      simpa using hg.symm
    · right
      simp only [sr_mul_r, inv_sr, sr_mul_sr, r.injEq] at hg
      rw [← hg]
      ring
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨sr 0, by simp⟩

/-- When `2 * a ≠ 0`, the centralizer of the rotation `r a` is the rotation subgroup: a reflection
commuting with `r a` would give `r a = r (-a)`. -/
theorem centralizer_dihedralR {a : ZMod n} (ha : 2 * a ≠ 0) :
    centralizer {r a} = dihedralRotations n := by
  ext g
  rw [mem_centralizer_singleton_iff]
  rcases g with i | i
  · exact iff_of_true (commute_dihedralR_dihedralR i a) (r_mem_dihedralRotations i)
  · refine iff_of_false (fun h => ha ?_) (sr_notMem_dihedralRotations i)
    have h' := h.eq
    simp only [sr_mul_r, r_mul_sr, sr.injEq] at h'
    linear_combination h'

/-! ### Generating pairs -/

/-- The rotations `r a` with `a ∈ I` together with the reflections `sr a` with `a - j ∈ I`, for an
ideal `I` of `ZMod n`. It contains `r i` and `sr j` when `i ∈ I`, so it bounds the subgroup they
generate. -/
private def dihedralIdealSubgroup (I : Ideal (ZMod n)) (j : ZMod n) :
    Subgroup (DihedralGroup n) where
  carrier := {g | match g with | r a => a ∈ I | sr a => a - j ∈ I}
  one_mem' := by
    rw [one_def, Set.mem_ofPred_eq]
    exact I.zero_mem
  mul_mem' := by
    rintro (a | a) (b | b) ha hb <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, Set.mem_ofPred_eq] at ha hb ⊢
    · exact I.add_mem ha hb
    · convert I.sub_mem hb ha using 1
      ring
    · convert I.add_mem ha hb using 1
      ring
    · convert I.sub_mem hb ha using 1
      ring
  inv_mem' := by
    rintro (a | a) ha <;> simp only [inv_r, inv_sr, Set.mem_ofPred_eq] at ha ⊢
    · exact I.neg_mem ha
    · exact ha

/-- **A rotation and a reflection generate the dihedral group exactly when the rotation index is a
unit.** -/
theorem closure_dihedralR_dihedralSr_eq_top_iff {i j : ZMod n} :
    closure {r i, sr j} = ⊤ ↔ IsUnit i := by
  constructor
  · intro h
    have hle : closure {r i, sr j} ≤ dihedralIdealSubgroup (Ideal.span {i}) j := by
      rw [closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_singleton_self i, by simp [dihedralIdealSubgroup]⟩
    have h1 : (1 : ZMod n) ∈ Ideal.span {i} := hle (h ▸ mem_top (r 1))
    exact Ideal.span_singleton_eq_top.mp ((Ideal.eq_top_iff_one _).mpr h1)
  · intro hi
    obtain ⟨c, hc⟩ := hi.exists_right_inv
    have hr (a : ZMod n) : r a ∈ closure {r i, sr j} :=
      (zpowers_le.mpr (subset_closure (Set.mem_insert _ _)))
        (mem_zpowers_dihedralR_iff.mpr ⟨c * a, by rw [← mul_assoc, hc, one_mul]⟩)
    rw [eq_top_iff]
    rintro (a | a) -
    · exact hr a
    · have := mul_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) (hr (a - j))
      rwa [sr_mul_r, add_sub_cancel] at this

/-- A reflection and a rotation generate the dihedral group exactly when the rotation index is a
unit. -/
theorem closure_dihedralSr_dihedralR_eq_top_iff {i j : ZMod n} :
    closure {sr j, r i} = ⊤ ↔ IsUnit i := by
  rw [Set.pair_comm, closure_dihedralR_dihedralSr_eq_top_iff]

/-- Two reflections `sr i` and `sr j` generate the dihedral group exactly when `j - i` is a
unit. -/
theorem closure_dihedralSr_dihedralSr_eq_top_iff {i j : ZMod n} :
    closure {sr i, sr j} = ⊤ ↔ IsUnit (j - i) := by
  rw [← closure_pair_mul_left, sr_mul_sr, closure_dihedralSr_dihedralR_eq_top_iff]

/-- Two rotations never generate the dihedral group. -/
theorem closure_dihedralR_dihedralR_ne_top (i j : ZMod n) : closure {r i, r j} ≠ ⊤ := by
  intro h
  have hle : closure {r i, r j} ≤ dihedralRotations n := by
    rw [closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨r_mem_dihedralRotations i, r_mem_dihedralRotations j⟩
  exact sr_notMem_dihedralRotations 0 (hle (h ▸ mem_top _))

/-- A generating pair of the dihedral group contains a reflection. -/
theorem notMem_dihedralRotations_or_of_closure_eq_top {u v : DihedralGroup n}
    (h : closure {u, v} = ⊤) : u ∉ dihedralRotations n ∨ v ∉ dihedralRotations n := by
  by_contra! huv
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := And.imp mem_dihedralRotations_iff.mp
    mem_dihedralRotations_iff.mp huv
  exact closure_dihedralR_dihedralR_ne_top i j h

/-- For odd `n`, the commutator of a generating pair of `DihedralGroup n` is a rotation `r c` with
`c` a unit of `ZMod n`. -/
theorem exists_isUnit_commutatorElement_eq_dihedralR (hn : Odd n) {u v : DihedralGroup n}
    (h : closure {u, v} = ⊤) : ∃ c : ZMod n, IsUnit c ∧ ⁅u, v⁆ = r c := by
  have h2 := ZMod.isUnit_two_iff.mpr hn
  rcases u with a | a <;> rcases v with b | b
  · exact absurd h (closure_dihedralR_dihedralR_ne_top a b)
  · exact ⟨_, h2.mul (closure_dihedralR_dihedralSr_eq_top_iff.mp h),
      commutatorElement_dihedralR_dihedralSr a b⟩
  · exact ⟨_, (h2.mul (closure_dihedralSr_dihedralR_eq_top_iff.mp h)).neg,
      commutatorElement_dihedralSr_dihedralR a b⟩
  · exact ⟨_, h2.mul (closure_dihedralSr_dihedralSr_eq_top_iff.mp h),
      commutatorElement_dihedralSr_dihedralSr a b⟩

/-- A rotation by a unit of `ZMod n` has order `n`. -/
theorem orderOf_dihedralR_of_isUnit {c : ZMod n} (hc : IsUnit c) : orderOf (r c) = n := by
  obtain ⟨d, hd⟩ := hc.exists_right_inv
  have h : zpowers (r c) = zpowers (r 1) := le_antisymm
    (zpowers_le.mpr (mem_zpowers_dihedralR_iff.mpr ⟨c, (one_mul c).symm⟩))
    (zpowers_le.mpr (mem_zpowers_dihedralR_iff.mpr ⟨d, hd.symm⟩))
  rw [← Nat.card_zpowers, h, Nat.card_zpowers, orderOf_r_one]

/-- **For odd `n`, the commutator of a generating pair of `DihedralGroup n` has order `n`.** -/
theorem orderOf_commutatorElement_dihedralGroup (hn : Odd n) {u v : DihedralGroup n}
    (h : closure {u, v} = ⊤) : orderOf ⁅u, v⁆ = n := by
  obtain ⟨c, hc, hcomm⟩ := exists_isUnit_commutatorElement_eq_dihedralR hn h
  rw [hcomm, orderOf_dihedralR_of_isUnit hc]

end TauCeti
