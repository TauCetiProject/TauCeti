/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.Propagation.Resolution
public import TauCeti.Logic.Propositional.ReverseUnitPropagation

/-!
# Ordered hints for reverse unit propagation

A list of input clauses can witness a conflict by supplying the reasons for successive
unit propagations and then a falsified clause. Such a finite list exists exactly when the
propagation closure falsifies an input clause, even for an infinite input set.

For a reverse unit propagation test, the initial assumptions negate the candidate clause.
A tautological candidate can pass solely because these assumptions contradict each other.
For every other candidate, the test succeeds exactly when there is a list of hints.

The ordering of hints follows L. Cruz-Filipe, M. Heule, W. Hunt, M. Kaufmann and
P. Schneider-Kamp, *Efficient certified RAT verification*, CADE 2017, Sections 1 and 3.
-/

public section

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V]

/-- Starting with the literals in `M`, read clauses from left to right. A falsified clause
ends the chain successfully, ignoring any remaining hints. Otherwise a hint must supply a
literal whose companions are all false, and the chain continues with that literal added. -/
def UnitChain : Finset (Literal V) → List (Clause V) → Prop
  | _, [] => False
  | M, D :: hints => (∀ k ∈ D, k.negate ∈ M) ∨
      ∃ l ∈ D, (∀ k ∈ D, k ≠ l → k.negate ∈ M) ∧ UnitChain (insert l M) hints

variable {S : Set (Clause V)} {C D : Clause V} {M N : Finset (Literal V)}
  {hints : List (Clause V)} {l : Literal V}

/-- A chain must include a conflict clause. -/
@[simp]
theorem not_unitChain_nil : ¬UnitChain M [] := by simp [UnitChain]

/-- A hint either exhibits a conflict or justifies the next propagation. -/
@[simp]
theorem unitChain_cons_iff :
    UnitChain M (D :: hints) ↔ (∀ k ∈ D, k.negate ∈ M) ∨
      ∃ l ∈ D, (∀ k ∈ D, k ≠ l → k.negate ∈ M) ∧ UnitChain (insert l M) hints := by
  rw [UnitChain]

/-- Adding initial assumptions preserves a chain with the same hints. -/
theorem UnitChain.mono (h : UnitChain M hints) (hMN : M ⊆ N) : UnitChain N hints := by
  induction hints generalizing M N with
  | nil => exact (not_unitChain_nil h).elim
  | cons D hints ih =>
    rw [unitChain_cons_iff] at h ⊢
    rcases h with hf | ⟨l, hl, hk, ht⟩
    · exact .inl fun k hkd ↦ hMN (hf k hkd)
    · exact .inr ⟨l, hl, fun k hkd hne ↦ hMN (hk k hkd hne),
        ih ht (Finset.insert_subset_insert l hMN)⟩

/-- A chain of input hints falsifies an input clause in the propagation closure. -/
theorem UnitChain.exists_forall_propagated_negate (h : UnitChain M hints)
    (hs : ∀ D ∈ hints, D ∈ S) : ∃ D ∈ S, ∀ k ∈ D, Propagated S M k.negate := by
  induction hints generalizing M with
  | nil => exact (not_unitChain_nil h).elim
  | cons D hints ih =>
    rw [List.forall_mem_cons] at hs
    rcases unitChain_cons_iff.mp h with hd | ⟨l, hl, hk, ht⟩
    · exact ⟨D, hs.1, fun k hkd ↦ .of_mem (hd k hkd)⟩
    obtain ⟨E, he, hp⟩ := ih ht hs.2
    have step : PropagationStep S M (↑(insert l M : Finset (Literal V))) := by
      rw [Finset.coe_insert]
      exact .unit hs.1 hl hk
    refine ⟨E, he, fun k hke ↦ ?_⟩
    rw [← mem_propagationClosure, ← step.propagationClosure_eq]
    exact mem_propagationClosure.mpr (hp k hke)

private def HasChain (S : Set (Clause V)) (M : Finset (Literal V)) : Prop :=
  ∃ hints : List (Clause V), (∀ D ∈ hints, D ∈ S) ∧ UnitChain M hints

-- A chain using an extra assumption can be prefixed by hints that justify it.
-- Quantifying over extensions of M lets us accumulate the premises of a single hint.
private def CanPrepend (S : Set (Clause V)) (M : Finset (Literal V)) (l : Literal V) : Prop :=
  ∀ ⦃N : Finset (Literal V)⦄, M ⊆ N → HasChain S (insert l N) → HasChain S N

private theorem prepend_negations (h : ∀ k ∈ D, CanPrepend S M k.negate)
    (hMN : M ⊆ N)
    (finish : ∀ ⦃P : Finset (Literal V)⦄, N ⊆ P → (∀ k ∈ D, k.negate ∈ P) → HasChain S P) :
    HasChain S N := by
  induction D using Finset.induction_on generalizing N with
  | empty => exact finish subset_rfl (by simp)
  | @insert k D _ ih =>
    rw [Finset.forall_mem_insert] at h
    apply h.1 hMN
    apply ih h.2 (hMN.trans (Finset.subset_insert _ _))
    intro P hP hp
    obtain ⟨hk, hn⟩ := Finset.insert_subset_iff.mp hP
    apply finish hn
    rw [Finset.forall_mem_insert]
    exact ⟨hk, hp⟩

private theorem canPrepend_of_propagated (h : Propagated S M l) : CanPrepend S M l := by
  induction h with
  | of_mem hl =>
    intro N hN ht
    rwa [Finset.insert_eq_of_mem (hN hl)] at ht
  | @unit D l hd hl _ ih =>
    intro N hN ht
    refine prepend_negations (D := D.erase l) ?_ hN ?_
    · intro k hk
      obtain ⟨hne, hkd⟩ := Finset.mem_erase.mp hk
      exact ih k hkd hne
    intro P hP hp
    obtain ⟨hints, hs, hc⟩ := ht
    refine ⟨D :: hints, List.forall_mem_cons.mpr ⟨hd, hs⟩,
      unitChain_cons_iff.mpr (.inr ⟨l, hl, ?_, ?_⟩)⟩
    · exact fun k hk hne ↦ hp k (Finset.mem_erase.mpr ⟨hne, hk⟩)
    · exact hc.mono (Finset.insert_subset_insert l hP)

/-- A finite list of input hints exists exactly when the propagation closure falsifies
some input clause. The initial assumptions may be inconsistent. -/
theorem exists_unitChain_iff :
    (∃ hints : List (Clause V), (∀ D ∈ hints, D ∈ S) ∧ UnitChain M hints) ↔
      ∃ D ∈ S, ∀ k ∈ D, Propagated S M k.negate := by
  constructor
  · rintro ⟨_, hs, hc⟩
    exact hc.exists_forall_propagated_negate hs
  · rintro ⟨D, hd, hp⟩
    refine prepend_negations (D := D) (M := M)
      (fun k hk ↦ canPrepend_of_propagated (hp k hk)) subset_rfl ?_
    intro P _ hf
    exact ⟨[D], by simp [hd], unitChain_cons_iff.mpr (.inl hf)⟩

/-- Reverse unit propagation succeeds exactly when propagation from the negations of
`C` falsifies an input clause or one of the added unit clauses. -/
theorem isRUP_iff_exists_forall_propagated_negate :
    IsRUP S C ↔
      ∃ D ∈ S ∪ (fun k ↦ ({k} : Clause V)) '' (C.image Literal.negate : Set (Literal V)),
        ∀ k ∈ D, Propagated S (C.image Literal.negate) k.negate := by
  have units : (fun l ↦ ({l.negate} : Clause V)) '' (C : Set (Literal V)) =
      (fun k ↦ ({k} : Clause V)) '' (C.image Literal.negate : Set (Literal V)) := by
    rw [Finset.coe_image, Set.image_image]
  rw [isRUP_def, units, unitDerivable_iff_exists_subset_and_propagated_negate_of_notMem]
  simp only [Finset.empty_subset, Finset.notMem_empty, not_false_eq_true, true_implies, true_and]

/-- A reverse unit propagation test succeeds either because the initial assumptions
contradict each other or because an ordered list of input hints witnesses a conflict. -/
theorem isRUP_iff_isTautology_or_exists_unitChain :
    IsRUP S C ↔ C.IsTautology ∨ ∃ hints : List (Clause V),
      (∀ D ∈ hints, D ∈ S) ∧ UnitChain (C.image Literal.negate) hints := by
  rw [exists_unitChain_iff, isRUP_iff_exists_forall_propagated_negate]
  constructor
  · rintro ⟨D, hd | ⟨k, hk, rfl⟩, hp⟩
    · exact .inr ⟨D, hd, hp⟩
    cases hp k (Finset.mem_singleton_self _) with
    | of_mem hn =>
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hk)
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hn)
      exact .inl (Clause.isTautology_iff.mpr ⟨b, hb, by simpa [he] using ha⟩)
    | @unit E _ he _ h =>
      refine .inr ⟨E, he, fun j hj ↦ ?_⟩
      by_cases hjk : j = k.negate
      · simpa only [hjk, Literal.negate_negate] using (Propagated.of_mem (S := S) hk)
      · exact h j hj hjk
  · rintro (hc | ⟨D, hd, hp⟩)
    · exact isRUP_iff_exists_forall_propagated_negate.mp hc.isRUP
    · exact ⟨D, .inl hd, hp⟩

/-- A chain of input hints certifies reverse unit propagation for any candidate clause,
including a tautology. -/
theorem UnitChain.isRUP (h : UnitChain (C.image Literal.negate) hints)
    (hs : ∀ D ∈ hints, D ∈ S) : IsRUP S C :=
  isRUP_iff_isTautology_or_exists_unitChain.mpr (.inr ⟨hints, hs, h⟩)

/-- A non-tautological clause passes reverse unit propagation exactly when some list
of input clauses certifies it, starting from the negations of its literals. -/
theorem isRUP_iff_exists_unitChain (hC : ¬ C.IsTautology) :
    IsRUP S C ↔ ∃ hints : List (Clause V),
      (∀ D ∈ hints, D ∈ S) ∧ UnitChain (C.image Literal.negate) hints := by
  rw [isRUP_iff_isTautology_or_exists_unitChain, or_iff_right hC]

end TauCeti.Propositional
