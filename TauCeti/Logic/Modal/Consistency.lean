/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.Order.Minimal
public import TauCeti.Logic.Modal.Derivability
import Mathlib.Order.TeichmullerTukey

/-!
# Maximal consistent sets in normal modal logic

Each derivation has a finite list of hypotheses, so consistency has finite character.
The Teichmüller–Tukey lemma then gives an inclusion-maximal consistent extension.
Such an extension decides every formula, giving Lindenbaum's lemma for arbitrary
types of propositional variables.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Definition 3.39, Proposition 3.40,
  Definition 4.1, Proposition 4.2, Theorem 4.3 and Corollary 4.4.
-/

public section

namespace TauCeti.Modal

open Formula

variable {α : Type*}

/-- A set of hypotheses is consistent if it does not derive falsity. -/
def Consistent (Ax Γ : Set (Formula α)) : Prop :=
  ¬ Derives Ax Γ bot

/-- A maximal consistent set is consistent and decides every formula. -/
def IsMaxConsistent (Ax Γ : Set (Formula α)) : Prop :=
  Consistent Ax Γ ∧ ∀ φ, φ ∈ Γ ∨ φ.neg ∈ Γ

variable {Ax Ax' Γ Δ : Set (Formula α)} {φ ψ : Formula α}

theorem consistent_iff : Consistent Ax Γ ↔ ¬ Derives Ax Γ bot := (Iff.rfl)

theorem isMaxConsistent_iff :
    IsMaxConsistent Ax Γ ↔ Consistent Ax Γ ∧ ∀ φ, φ ∈ Γ ∨ φ.neg ∈ Γ := (Iff.rfl)

/-- Consistency persists under removal of hypotheses. -/
theorem Consistent.anti (hΔ : Consistent Ax Δ) (h : Γ ⊆ Δ) : Consistent Ax Γ :=
  fun hd => hΔ (hd.mono h)

/-- Consistency persists under removal of extra axioms. -/
theorem Consistent.anti_axioms (hΓ : Consistent Ax' Γ) (h : Ax ⊆ Ax') : Consistent Ax Γ :=
  fun hd => hΓ (hd.mono_axioms h)

/-- A consistent set omits falsity. -/
theorem Consistent.bot_notMem (hΓ : Consistent Ax Γ) : bot ∉ Γ :=
  fun h => hΓ (.of_mem h)

/-- Adding a hypothesis preserves consistency exactly when its negation is underivable. -/
theorem consistent_insert_iff : Consistent Ax (insert φ Γ) ↔ ¬ Derives Ax Γ φ.neg := by
  rw [consistent_iff, derives_insert_iff, neg_def]

/-- A formula is derivable precisely when adding its negation leads to inconsistency. -/
theorem derives_iff_not_consistent_insert_neg :
    Derives Ax Γ φ ↔ ¬ Consistent Ax (insert φ.neg Γ) := by
  rw [consistent_insert_iff, not_not]
  exact ⟨fun h => (Proves.taut (φ := imp φ φ.neg.neg) (by simp [isTautology_iff])).derives.mp h,
    fun h => (Proves.taut (φ := imp φ.neg.neg φ) (by simp [isTautology_iff])).derives.mp h⟩

/-- One of a formula and its negation can be added to a consistent set. -/
theorem Consistent.insert_or_insert_neg (hΓ : Consistent Ax Γ) (φ : Formula α) :
    Consistent Ax (insert φ Γ) ∨ Consistent Ax (insert φ.neg Γ) := by
  rw [consistent_insert_iff, or_iff_not_imp_right, ← derives_iff_not_consistent_insert_neg,
    neg_def]
  exact fun h hneg => hΓ (hneg.mp h)

namespace IsMaxConsistent

/-- A maximal consistent set is consistent. -/
theorem consistent (hΓ : IsMaxConsistent Ax Γ) : Consistent Ax Γ := hΓ.1

/-- A maximal consistent set contains each formula or its negation. -/
theorem mem_or_neg_mem (hΓ : IsMaxConsistent Ax Γ) (φ : Formula α) :
    φ ∈ Γ ∨ φ.neg ∈ Γ := hΓ.2 φ

/-- A maximal consistent set contains all and only its derivable formulas. -/
theorem derives_iff (hΓ : IsMaxConsistent Ax Γ) : Derives Ax Γ φ ↔ φ ∈ Γ := by
  refine ⟨fun h => (hΓ.mem_or_neg_mem φ).resolve_right fun hn => ?_, Derives.of_mem⟩
  rw [neg_def] at hn
  exact hΓ.consistent ((Derives.of_mem hn).mp h)

/-- Membership of an implication is material implication on membership. -/
theorem imp_mem_iff (hΓ : IsMaxConsistent Ax Γ) :
    imp φ ψ ∈ Γ ↔ φ ∉ Γ ∨ ψ ∈ Γ := by
  rw [← imp_iff_not_or]
  constructor
  · exact fun h hφ => hΓ.derives_iff.mp ((Derives.of_mem h).mp (.of_mem hφ))
  · intro h
    apply hΓ.derives_iff.mp
    rcases hΓ.mem_or_neg_mem φ with hφ | hn
    · exact derives_insert_iff.mp (.of_mem (Set.mem_insert_of_mem _ (h hφ)))
    · have ht : IsTautology (imp φ.neg (imp φ ψ)) := by simp [isTautology_iff]; tauto
      exact (Proves.taut ht).derives.mp (.of_mem hn)

/-- A maximal consistent set contains a negation exactly when it omits the formula. -/
theorem neg_mem_iff (hΓ : IsMaxConsistent Ax Γ) : φ.neg ∈ Γ ↔ φ ∉ Γ := by
  simp only [neg_def, hΓ.imp_mem_iff, hΓ.consistent.bot_notMem, or_false]

end IsMaxConsistent

/-- Deciding every formula in a consistent set is equivalent to inclusion-maximality
among consistent sets. -/
theorem isMaxConsistent_iff_maximal :
    IsMaxConsistent Ax Γ ↔ Maximal (Consistent Ax) Γ := by
  constructor
  · intro hΓ
    refine ⟨hΓ.consistent, fun Δ hΔ hsub φ hφ => ?_⟩
    have hc := hΔ.anti (Set.insert_subset hφ hsub)
    exact (hΓ.mem_or_neg_mem φ).resolve_right fun hn =>
      consistent_insert_iff.mp hc (.of_mem hn)
  · intro hΓ
    have hmem (ψ : Formula α) (hc : Consistent Ax (insert ψ Γ)) : ψ ∈ Γ :=
      hΓ.2 hc (Set.subset_insert ψ Γ) (Set.mem_insert ψ Γ)
    refine ⟨hΓ.prop, fun φ => ?_⟩
    exact (hΓ.prop.insert_or_insert_neg φ).imp (hmem _) (hmem _)

/-- **Lindenbaum's lemma**. Every consistent set extends to a maximal consistent set. -/
theorem exists_isMaxConsistent_of_consistent (hΓ : Consistent Ax Γ) :
    ∃ Δ, Γ ⊆ Δ ∧ IsMaxConsistent Ax Δ := by
  have hfin : Order.IsOfFiniteCharacter {Δ | Consistent Ax Δ} := by
    intro Δ
    refine ⟨fun h _ hsub _ => Consistent.anti h hsub, ?_⟩
    intro h hd
    obtain ⟨l, hl, hp⟩ := derives_iff.mp hd
    exact h _ (fun {ψ} => hl ψ) l.finite_toSet (derives_iff.mpr ⟨l, fun _ hψ => hψ, hp⟩)
  obtain ⟨Δ, hsub, hΔ⟩ := hfin.exists_maximal hΓ
  exact ⟨Δ, hsub, isMaxConsistent_iff_maximal.mpr hΔ⟩

/-- Local derivability is membership in every maximal consistent extension. -/
theorem derives_iff_forall_isMaxConsistent :
    Derives Ax Γ φ ↔ ∀ Δ, Γ ⊆ Δ → IsMaxConsistent Ax Δ → φ ∈ Δ := by
  refine ⟨fun h _ hsub hΔ => hΔ.derives_iff.mp (h.mono hsub), fun h => ?_⟩
  rw [derives_iff_not_consistent_insert_neg]
  intro hc
  obtain ⟨Δ, hsub, hΔ⟩ := exists_isMaxConsistent_of_consistent hc
  obtain ⟨hn, hΓ⟩ := Set.insert_subset_iff.mp hsub
  exact hΔ.neg_mem_iff.mp hn (h Δ hΓ hΔ)

end TauCeti.Modal
