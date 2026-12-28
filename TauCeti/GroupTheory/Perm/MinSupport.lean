/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.Jordan

/-!
# The minimum support of a permutation group

For a subgroup `G` of the permutations of a finite type `α`, `Subgroup.minSupport G : Option ℕ`
is the least number of points moved by a nonidentity element of `G`, classically called the
*minimal degree* of `G`. The trivial group has no nonidentity element, and its value is `none`
rather than an artificial minimum: including the identity in the minimum would make every value
zero.

Lower bounds on the minimal degree of primitive groups other than the alternating and symmetric
groups go back to Jordan and Bochert, and are what excludes these groups in the Łuczak–Pyber
argument: an element of small support built from a cycle type rules out every such group (see
Bary-Soroker, Koukoulopoulos and Kozma, *Irreducibility of random polynomials: general measures*,
§12.2 and Lemma 12.7, and Bary-Soroker and Kozma, *Irreducible polynomials of bounded height*,
§3.1, Claim 1). This file records the first step: by Jordan's recognition of primitive groups
containing a transposition or a three-cycle, a primitive group that does not contain the
alternating group has minimal degree at least four.

## Main definitions

* `Subgroup.minSupport G`: the least cardinality of the support of a nonidentity element of `G`,
  or `none` when `G = ⊥`.

## Main results

* `Subgroup.minSupport_eq_none_iff`: the value is `none` exactly for the trivial group.
* `Subgroup.minSupport_eq_some_iff`: the value is `some m` exactly when some nonidentity element
  of `G` moves `m` points and every nonidentity element moves at least `m` points.
* `Subgroup.two_le_of_minSupport_eq_some`, `Subgroup.le_card_of_minSupport_eq_some`: a minimum
  support lies between `2` and the degree.
* `Subgroup.minSupport_top`, `Subgroup.minSupport_alternatingGroup`: the full symmetric group on
  at least two points has minimum support `2`, and the alternating group on at least three points
  has minimum support `3`.
* `Subgroup.eq_top_of_isPreprimitive_of_minSupport_eq_some_two`,
  `Subgroup.alternatingGroup_le_of_isPreprimitive_of_minSupport_eq_some_three`: Jordan's
  recognition theorems in terms of the minimum support.
* `Subgroup.four_le_of_isPreprimitive_of_minSupport_eq_some`: a primitive group not containing
  the alternating group has minimum support at least `4`.
-/

public section

open Equiv Equiv.Perm Finset MulAction

namespace Subgroup

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)} {m : ℕ}

open Classical in
/-- The minimum support of a permutation group `G`: `some m` with `m` the least number of points
moved by a nonidentity element of `G`, or `none` when `G` has no nonidentity element. This is the
classical *minimal degree* of `G`. -/
noncomputable def minSupport (G : Subgroup (Perm α)) : Option ℕ :=
  if ∃ σ ∈ G, σ ≠ 1 then some (sInf {m | ∃ σ ∈ G, σ ≠ 1 ∧ #σ.supportFinset = m}) else none

/-- The minimum support of `G` is `none` exactly when `G` is the trivial group. -/
theorem minSupport_eq_none_iff : G.minSupport = none ↔ G = ⊥ := by
  rw [minSupport, eq_bot_iff_forall]
  split_ifs with h <;> simpa using h

@[simp]
theorem minSupport_bot : (⊥ : Subgroup (Perm α)).minSupport = none :=
  minSupport_eq_none_iff.2 rfl

/-- The minimum support of `G` is `some m` exactly when `m` is attained as the number of points
moved by a nonidentity element of `G` and bounds below the number of points moved by every
nonidentity element of `G`. -/
theorem minSupport_eq_some_iff :
    G.minSupport = some m ↔
      (∃ σ ∈ G, σ ≠ 1 ∧ #σ.supportFinset = m) ∧
        ∀ σ ∈ G, σ ≠ 1 → m ≤ #σ.supportFinset := by
  rw [minSupport]
  split_ifs with h
  · rw [Option.some_inj]
    have hS : {m | ∃ σ ∈ G, σ ≠ 1 ∧ #σ.supportFinset = m}.Nonempty :=
      let ⟨σ, hσ, h1⟩ := h
      ⟨_, σ, hσ, h1, rfl⟩
    constructor
    · rintro rfl
      exact ⟨Nat.sInf_mem hS, fun σ hσ h1 => Nat.sInf_le ⟨σ, hσ, h1, rfl⟩⟩
    · rintro ⟨hm, hle⟩
      obtain ⟨σ, hσ, h1, hσm⟩ := Nat.sInf_mem hS
      exact le_antisymm (Nat.sInf_le hm) (hσm ▸ hle σ hσ h1)
  · simp only [false_iff, not_and]
    rintro ⟨σ, hσ, h1, -⟩
    exact absurd ⟨σ, hσ, h1⟩ h

/-- A nontrivial permutation group has a minimum support. -/
theorem exists_minSupport_eq_some (hG : G ≠ ⊥) : ∃ m, G.minSupport = some m :=
  Option.ne_none_iff_exists'.1 (mt minSupport_eq_none_iff.1 hG)

/-- The minimum support is attained by a nonidentity element of the group. -/
theorem exists_mem_card_supportFinset_eq_of_minSupport_eq_some (hm : G.minSupport = some m) :
    ∃ σ ∈ G, σ ≠ 1 ∧ #σ.supportFinset = m :=
  (minSupport_eq_some_iff.1 hm).1

/-- Every nonidentity element of `G` moves at least as many points as the minimum support. -/
theorem le_card_supportFinset_of_minSupport_eq_some (hm : G.minSupport = some m) {σ : Perm α}
    (hσ : σ ∈ G) (h1 : σ ≠ 1) : m ≤ #σ.supportFinset :=
  (minSupport_eq_some_iff.1 hm).2 σ hσ h1

/-- A minimum support is at least two, since no permutation moves exactly one point. -/
theorem two_le_of_minSupport_eq_some (hm : G.minSupport = some m) : 2 ≤ m := by
  obtain ⟨σ, -, h1, rfl⟩ := exists_mem_card_supportFinset_eq_of_minSupport_eq_some hm
  exact two_le_card_supportFinset_of_ne_one h1

/-- A minimum support is at most the degree. -/
theorem le_card_of_minSupport_eq_some (hm : G.minSupport = some m) : m ≤ Fintype.card α := by
  obtain ⟨σ, -, -, rfl⟩ := exists_mem_card_supportFinset_eq_of_minSupport_eq_some hm
  exact card_le_univ _

/-- The full symmetric group on at least two points has minimum support `2`, attained by any
transposition. -/
theorem minSupport_top (hα : 2 ≤ Fintype.card α) :
    (⊤ : Subgroup (Perm α)).minSupport = some 2 := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 hα
  refine minSupport_eq_some_iff.2 ⟨⟨swap a b, mem_top _, mt swap_eq_one_iff.1 hab,
    card_supportFinset_swap hab⟩, fun σ _ h1 => two_le_card_supportFinset_of_ne_one h1⟩

/-- The alternating group on at least three points has minimum support `3`, attained by any
three-cycle: a nonidentity even permutation is not a transposition, so it moves at least three
points. -/
theorem minSupport_alternatingGroup (hα : 3 ≤ Fintype.card α) :
    (alternatingGroup α).minSupport = some 3 := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 hα
  have h3 := isThreeCycle_swap_mul_swap_same hab hac hbc
  refine minSupport_eq_some_iff.2 ⟨⟨_, h3.mem_alternatingGroup, h3.isCycle.ne_one,
    h3.card_supportFinset⟩, fun σ hσ h1 => ?_⟩
  refine Nat.lt_of_le_of_ne (two_le_card_supportFinset_of_ne_one h1) fun h => ?_
  have hs := (card_supportFinset_eq_two.1 h.symm).sign_eq
  rw [mem_alternatingGroup.1 hσ] at hs
  exact absurd hs (by decide)

/-- **Jordan.** A primitive permutation group of minimum support `2` is the full symmetric group,
since it contains a transposition. -/
theorem eq_top_of_isPreprimitive_of_minSupport_eq_some_two (hG : IsPreprimitive G α)
    (hm : G.minSupport = some 2) : G = ⊤ := by
  obtain ⟨σ, hσ, -, h2⟩ := exists_mem_card_supportFinset_eq_of_minSupport_eq_some hm
  exact subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hG σ (card_supportFinset_eq_two.1 h2) hσ

/-- **Jordan.** A primitive permutation group of minimum support `3` contains the alternating
group, since it contains a three-cycle. -/
theorem alternatingGroup_le_of_isPreprimitive_of_minSupport_eq_some_three
    (hG : IsPreprimitive G α) (hm : G.minSupport = some 3) : alternatingGroup α ≤ G := by
  obtain ⟨σ, hσ, -, h3⟩ := exists_mem_card_supportFinset_eq_of_minSupport_eq_some hm
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG
    (card_supportFinset_eq_three_iff.1 h3) hσ

/-- A primitive permutation group that does not contain the alternating group has minimum support
at least `4`: by Jordan's theorems, a nonidentity element moving two or three points is a
transposition or a three-cycle, and either forces the alternating group into the group. -/
theorem four_le_of_isPreprimitive_of_minSupport_eq_some (hG : IsPreprimitive G α)
    (hA : ¬alternatingGroup α ≤ G) (hm : G.minSupport = some m) : 4 ≤ m := by
  have h2 := two_le_of_minSupport_eq_some hm
  by_contra! h4
  interval_cases m
  · exact hA ((eq_top_of_isPreprimitive_of_minSupport_eq_some_two hG hm).symm ▸ le_top)
  · exact hA (alternatingGroup_le_of_isPreprimitive_of_minSupport_eq_some_three hG hm)

/-- The symmetric group on no points has no nonidentity element, the symmetric group on two points
has minimum support `2`, attained by the swap, and the alternating group on three points has
minimum support `3`, attained by either three-cycle. -/
example : (⊤ : Subgroup (Perm (Fin 0))).minSupport = none ∧
    (⊤ : Subgroup (Perm (Fin 2))).minSupport = some 2 ∧
    (alternatingGroup (Fin 3)).minSupport = some 3 :=
  ⟨minSupport_eq_none_iff.2 (Subsingleton.elim _ _), minSupport_top (by simp),
    minSupport_alternatingGroup (by simp)⟩

end Subgroup
