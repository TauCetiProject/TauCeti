/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.MultipleTransitivity
import TauCeti.GroupTheory.Perm.PermCongr
import TauCeti.GroupTheory.Perm.Recognition

/-!
# Permutations lying in a small transitive group

For a finite carrier `α`, `TauCeti.badTransitive α` is the set of permutations of `α` that lie in
some transitive subgroup of `Equiv.Perm α` other than the alternating group and the full symmetric
group. It is the union of these subgroups, not a subgroup itself: an even permutation may belong
to it through a smaller transitive group, for instance the identity through a regular cyclic group.

A transitive group acting on the roots of a polynomial is neither alternating nor symmetric exactly
when it is one of the subgroups making up this union, so every one of its elements lies in the set.
Bounding how often a random cycle type is the cycle type of a member of `badTransitive` is the
mechanism by which Łuczak and Pyber, and in the generality of arbitrary partition laws
Bary-Soroker, Koukoulopoulos and Kozma (*Irreducibility of random polynomials: general measures*,
Equation (11.1) and Proposition 12.1), show that such Galois groups are rare.

## Main definitions

* `TauCeti.badTransitive α`: the permutations of `α` lying in a transitive subgroup different from
  the alternating and the symmetric group.

## Main results

* `TauCeti.coe_subset_badTransitive`: every such subgroup is contained in the set.
* `TauCeti.permCongr_mem_badTransitive_iff`, `TauCeti.conj_mem_badTransitive_iff`: the set is
  invariant under relabelling the carrier along `α ≃ β` and under conjugation.
* `TauCeti.badTransitive_eq_empty_of_card_le_three`: on at most three points the set is empty.
* `Equiv.Perm.IsCycle.coe_zpowers_subset_badTransitive`: on at least four points, the powers of a
  cycle through every point lie in the set.
* `TauCeti.one_mem_badTransitive_iff`, `TauCeti.badTransitive_nonempty_iff`: the set contains the
  identity, equivalently is nonempty, exactly when there are at least four points.
-/

public section

open Equiv Equiv.Perm MulAction

open scoped Nat

namespace TauCeti

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {σ : Perm α}

variable (α) in
/-- The permutations of `α` lying in some transitive subgroup of `Equiv.Perm α` that is neither the
alternating group nor the full symmetric group. -/
def badTransitive : Set (Perm α) :=
  {σ | ∃ G : Subgroup (Perm α), IsPretransitive G α ∧ G ≠ alternatingGroup α ∧ G ≠ ⊤ ∧ σ ∈ G}

theorem mem_badTransitive :
    σ ∈ badTransitive α ↔
      ∃ G : Subgroup (Perm α), IsPretransitive G α ∧ G ≠ alternatingGroup α ∧ G ≠ ⊤ ∧ σ ∈ G :=
  Iff.rfl

/-- A transitive permutation group that is neither alternating nor symmetric is contained in
`badTransitive`. -/
theorem coe_subset_badTransitive (G : Subgroup (Perm α)) [IsPretransitive G α]
    (hA : G ≠ alternatingGroup α) (hT : G ≠ ⊤) : (G : Set (Perm α)) ⊆ badTransitive α :=
  fun _ hσ => ⟨G, inferInstance, hA, hT, hσ⟩

/-- Relabelling along `e : α ≃ β` carries `badTransitive α` into `badTransitive β`, by transporting
the whole witnessing subgroup. -/
private theorem permCongr_mem_badTransitive (e : α ≃ β) (hσ : σ ∈ badTransitive α) :
    e.permCongr σ ∈ badTransitive β := by
  obtain ⟨G, hG, hA, hT, hσG⟩ := hσ
  have hinj : Function.Injective (Subgroup.map e.permCongrHom.toMonoidHom) :=
    Subgroup.map_injective e.permCongrHom.injective
  refine ⟨G.map e.permCongrHom.toMonoidHom, (isPretransitive_map_permCongrHom_iff e G).2 hG,
    fun h => hA (hinj ?_), fun h => hT (hinj ?_), Subgroup.mem_map_of_mem _ hσG⟩
  · rw [h, MulEquiv.toMonoidHom_eq_coe, map_permCongrHom_alternatingGroup]
  · rw [h, Subgroup.map_top_of_surjective _ e.permCongrHom.surjective]

/-- Relabelling the carrier along `e : α ≃ β` preserves membership in `badTransitive`. -/
@[simp]
theorem permCongr_mem_badTransitive_iff (e : α ≃ β) :
    e.permCongr σ ∈ badTransitive β ↔ σ ∈ badTransitive α := by
  refine ⟨fun h => ?_, permCongr_mem_badTransitive e⟩
  simpa [← permCongr_symm] using permCongr_mem_badTransitive e.symm h

/-- Conjugation preserves membership in `badTransitive`. -/
@[simp]
theorem conj_mem_badTransitive_iff (g : Perm α) :
    g * σ * g⁻¹ ∈ badTransitive α ↔ σ ∈ badTransitive α := by
  rw [← permCongr_eq_mul, permCongr_mem_badTransitive_iff]

/-- On at most three points `badTransitive` is empty. -/
theorem badTransitive_eq_empty_of_card_le_three (hα : Fintype.card α ≤ 3) :
    badTransitive α = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨G, _, hA, hT, _⟩ =>
    (eq_alternatingGroup_or_eq_top_of_isPretransitive_of_card_le_three G
      (by rwa [Nat.card_eq_fintype_card])).elim hA hT

end TauCeti

namespace Equiv.Perm.IsCycle

open TauCeti

variable {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α}

/-- On at least four points, the cyclic group generated by a cycle through every point is
contained in `badTransitive`. -/
theorem coe_zpowers_subset_badTransitive (hσ : σ.IsCycle) (hs : σ.supportFinset = Finset.univ)
    (hα : 4 ≤ Fintype.card α) : (Subgroup.zpowers σ : Set (Perm α)) ⊆ badTransitive α := by
  have := isPretransitive_of_isCycle_mem_of_support_eq_univ hσ (Subgroup.mem_zpowers σ) hs
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hcard : Nat.card (Subgroup.zpowers σ) = Fintype.card α := by
    rw [Nat.card_zpowers, hσ.orderOf, hs, Finset.card_univ]
  have hperm : Nat.card (Perm α) = (Fintype.card α)! := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card]
  -- The cyclic group has order `n`, while the alternating group has order `n! / 2 ≥ 3 * n` and
  -- the symmetric group has order `n! > n`.
  refine coe_subset_badTransitive _ (fun hA => ?_) (fun hT => ?_)
  · have h2 := two_mul_nat_card_alternatingGroup (α := α)
    rw [← hA, hcard, hperm] at h2
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card α = m + 4 := ⟨_, (Nat.sub_add_cancel hα).symm⟩
    have h6 : 3 ! ≤ (m + 3)! := Nat.factorial_le (by omega)
    rw [hm, Nat.factorial_succ (m + 3)] at h2
    rw [show 3 ! = 6 from rfl] at h6
    nlinarith
  · rw [hT, Subgroup.card_top, hperm] at hcard
    exact (Nat.lt_factorial_self (by omega)).ne' hcard

/-- On at least four points, a cycle through every point lies in `badTransitive`. -/
theorem mem_badTransitive (hσ : σ.IsCycle) (hs : σ.supportFinset = Finset.univ)
    (hα : 4 ≤ Fintype.card α) : σ ∈ badTransitive α :=
  hσ.coe_zpowers_subset_badTransitive hs hα (Subgroup.mem_zpowers σ)

end Equiv.Perm.IsCycle

namespace TauCeti

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The identity lies in `badTransitive α` exactly when there are at least four points. So
membership is not decided by the sign: the identity is even, yet belongs to the set once a
transitive group other than the alternating and symmetric groups exists. -/
theorem one_mem_badTransitive_iff : (1 : Perm α) ∈ badTransitive α ↔ 4 ≤ Fintype.card α := by
  refine ⟨fun h => ?_, fun hα => ?_⟩
  · by_contra! hα
    rw [badTransitive_eq_empty_of_card_le_three (by omega)] at h
    exact h
  · -- Number the points and use the rotation of `Fin (Fintype.card α)`.
    rw [← permCongr_mem_badTransitive_iff (Fintype.equivFin α), ← permCongrHom_coe, map_one]
    exact (isCycle_finRotate_of_le (by omega)).coe_zpowers_subset_badTransitive
      (supportFinset_finRotate_of_le (by omega)) (by simpa using hα) (Subgroup.one_mem _)

/-- `badTransitive α` is nonempty exactly when there are at least four points. -/
theorem badTransitive_nonempty_iff : (badTransitive α).Nonempty ↔ 4 ≤ Fintype.card α := by
  refine ⟨fun h => ?_, fun hα => ⟨1, one_mem_badTransitive_iff.2 hα⟩⟩
  by_contra! hα
  exact h.ne_empty (badTransitive_eq_empty_of_card_le_three (by omega))

/-- The rotation of five points lies in `badTransitive`, through the cyclic group of order five. -/
example : finRotate 5 ∈ badTransitive (Fin 5) :=
  isCycle_finRotate.mem_badTransitive supportFinset_finRotate (by simp)

end TauCeti
