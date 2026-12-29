/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Support.Finset.Card

/-!
# The support of a commutator of permutations

Permutations with disjoint supports commute. Quantitatively, if the supports of `σ` and `τ` share
few points, then `σ` and `τ` almost commute: a point moved by the commutator `⁅σ, τ⁆` lies in the
common part `Δ` of the two supports, or in one of its images `σ Δ` and `τ Δ`, so the commutator
moves at most `3 * #Δ` points. This is how elements of small support are produced in the classical
bounds for the minimal degree of a permutation group. If the supports share exactly one point, the
commutator is a `3`-cycle; by Jordan's theorem, a primitive group that contains two such elements
contains the alternating group.

## Main results

* `Equiv.Perm.supportFinset_commutatorElement_subset`: the support of `⁅σ, τ⁆` is contained in
  `Δ ∪ σ Δ ∪ τ Δ`, where `Δ` is the intersection of the supports of `σ` and `τ`.
* `Equiv.Perm.card_supportFinset_commutatorElement_le`: the commutator `⁅σ, τ⁆` moves at most
  three times as many points as `σ` and `τ` both move.
* `Equiv.Perm.isThreeCycle_commutatorElement`: if the supports of `σ` and `τ` share exactly one
  point, then `⁅σ, τ⁆` is a `3`-cycle.

## References

* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, §3.3.
* B. Schomburg, *Bochert's results on the minimal degree of multiply transitive permutation
  groups*, arXiv:2209.12049v1 (2022), (2.1).
-/

public section

open Finset
open scoped commutatorElement

namespace Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A point moved by the commutator of `σ` and `τ` lies in the intersection `Δ` of their supports,
in `σ Δ`, or in `τ Δ`. -/
theorem supportFinset_commutatorElement_subset (σ τ : Perm α) :
    ⁅σ, τ⁆.supportFinset ⊆ (σ.supportFinset ∩ τ.supportFinset) ∪
      ((σ.supportFinset ∩ τ.supportFinset).map σ.toEmbedding ∪
        (σ.supportFinset ∩ τ.supportFinset).map τ.toEmbedding) := by
  intro x hx
  simp only [mem_union, mem_inter, mem_map_equiv, mem_supportFinset_iff, commutatorElement_def,
    Perm.mul_apply, Perm.coe_inv] at hx ⊢
  simp only [Equiv.apply_symm_apply]
  have hσ {y : α} (h : σ y = y) : σ.symm y = y := σ.symm_apply_eq.mpr h.symm
  by_cases hτx : τ x = x
  · rw [τ.symm_apply_eq.mpr hτx.symm] at hx
    refine .inr (.inl ⟨fun h => hx ?_, fun h => hx ?_⟩)
    · rw [← h, hτx, σ.eq_symm_apply.mp h]
    · rw [h, σ.apply_symm_apply]
  · by_cases hσx : σ x = x
    · refine .inr (.inr ⟨fun h => hx ?_, fun h => hτx (τ.eq_symm_apply.mp h)⟩)
      rw [hσ h, τ.apply_symm_apply, hσx]
    · exact .inl ⟨hσx, hτx⟩

/-- The commutator of `σ` and `τ` moves at most three times as many points as `σ` and `τ` have in
common in their supports. -/
theorem card_supportFinset_commutatorElement_le (σ τ : Perm α) :
    #⁅σ, τ⁆.supportFinset ≤ 3 * #(σ.supportFinset ∩ τ.supportFinset) := by
  refine (card_le_card (supportFinset_commutatorElement_subset σ τ)).trans ?_
  refine (card_union_le _ _).trans ?_
  have := card_union_le ((σ.supportFinset ∩ τ.supportFinset).map σ.toEmbedding)
    ((σ.supportFinset ∩ τ.supportFinset).map τ.toEmbedding)
  simp only [card_map] at this
  lia

/-- If the supports of `σ` and `τ` share exactly one point, their commutator is a `3`-cycle. -/
theorem isThreeCycle_commutatorElement {σ τ : Perm α}
    (h : #(σ.supportFinset ∩ τ.supportFinset) = 1) : IsThreeCycle ⁅σ, τ⁆ := by
  -- The commutator moves at most three points, and it is even, so it does not move exactly two.
  have hle := card_supportFinset_commutatorElement_le σ τ
  have h2 : #⁅σ, τ⁆.supportFinset ≠ 2 := fun h2 ↦ by
    have hs := (card_supportFinset_eq_two.1 h2).sign_eq
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)] at hs
    exact absurd hs (by decide)
  -- It is not the identity: at the common point `a`, `σ τ a = τ a` and `τ σ a = σ a` differ.
  have h0 : #⁅σ, τ⁆.supportFinset ≠ 0 := fun h0 ↦ by
    obtain ⟨a, ha⟩ := card_eq_one.1 h
    have hmem (x : α) : σ x ≠ x ∧ τ x ≠ x ↔ x = a := by
      simpa using congrArg (x ∈ ·) ha
    obtain ⟨hσ, hτ⟩ := (hmem a).2 rfl
    have hcomm := congr($(commutatorElement_eq_one_iff_mul_comm.1 (card_supportFinset_eq_zero.1 h0))
      a)
    have hσa : τ (σ a) = σ a := by
      by_contra hne
      exact hσ ((hmem (σ a)).1 ⟨σ.injective.ne hσ, hne⟩)
    have hτa : σ (τ a) = τ a := by
      by_contra hne
      exact hτ ((hmem (τ a)).1 ⟨hne, τ.injective.ne hτ⟩)
    rw [Perm.mul_apply, Perm.mul_apply, hσa, hτa] at hcomm
    exact hσ ((hmem (σ a)).1 ⟨σ.injective.ne hσ, hcomm ▸ τ.injective.ne hτ⟩)
  have h1 := card_supportFinset_ne_one ⁅σ, τ⁆
  exact card_supportFinset_eq_three_iff.1 (by omega)

end Equiv.Perm
