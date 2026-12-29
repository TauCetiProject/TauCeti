/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.Perm.Support.Finset.Card

/-!
# The support of a commutator of permutations

Permutations with disjoint supports commute. Quantitatively, if the supports of `σ` and `τ` share
few points, then `σ` and `τ` almost commute: a point moved by the commutator `⁅σ, τ⁆` lies in the
common part `Δ` of the two supports, or in one of its images `σ Δ` and `τ Δ`, so the commutator
moves at most `3 * #Δ` points. This is how elements of small support are produced in the classical
bounds for the minimal degree of a permutation group.

## Main results

* `Equiv.Perm.supportFinset_commutatorElement_subset`: the support of `⁅σ, τ⁆` is contained in
  `Δ ∪ σ Δ ∪ τ Δ`, where `Δ` is the intersection of the supports of `σ` and `τ`.
* `Equiv.Perm.card_supportFinset_commutatorElement_le`: the commutator `⁅σ, τ⁆` moves at most
  three times as many points as `σ` and `τ` both move.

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

end Equiv.Perm
