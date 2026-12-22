/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SequentCalculus.Derivation

/-!
# Subformula instances of sets of formulas in the sequent calculus `LK`

The *subformula instances* of a set `S` of first-order formulas are the least set of formulas
containing `S`, both sides of each of its implications, and every instance `φ[t]` of each of its
universal formulas `∀'φ`, at an arbitrary term `t`. Since the left and right universal rules put
instances at new terms into their premises, it is subformula instances rather than literal
subformulas that a derivation without cuts is confined to.

The subformula instances, `TauCeti.SequentCalculus.IsSubformulaInstance`, and the *subformula
property* `TauCeti.SequentCalculus.LKDerivation.subformula_property` (every formula occurring in a
derivation of `Γ ⇒ Δ` without cuts is atomic or a subformula instance of a formula of `Γ ∪ Δ`)
are in `TauCeti.ModelTheory.SequentCalculus.Instance` and
`TauCeti.ModelTheory.SequentCalculus.Derivation`. This file describes the subformula instances of
unions, insertions, implications, universal formulas, atomic formulas and `⊥`, so that simp fully
reduces the subformula instances of a concrete sequent.

## Main results

* `TauCeti.SequentCalculus.IsSubformulaInstance.isAtomic_or`: a subformula instance of `T` is
  atomic or a subformula instance of `S` when every member of `T` is.
* `TauCeti.SequentCalculus.isSubformulaInstance_union_iff`,
  `TauCeti.SequentCalculus.isSubformulaInstance_insert_iff`,
  `TauCeti.SequentCalculus.isSubformulaInstance_singleton_imp_iff`,
  `TauCeti.SequentCalculus.isSubformulaInstance_singleton_all_iff`,
  `TauCeti.SequentCalculus.isSubformulaInstance_singleton_iff_of_isAtomic` and
  `TauCeti.SequentCalculus.isSubformulaInstance_singleton_bot_iff`: the subformula instances
  of a union, of an insertion, of an implication, of a universal formula, of an atomic formula and
  of `⊥`.

## References

* Samuel R. Buss, *An introduction to proof theory*, in *Handbook of Proof Theory*, Elsevier,
  1998, Proposition 1.2.4 (the subformula property of cut-free propositional proofs).
* Jean H. Gallier, *Logic for Computer Science: Foundations of Automatic Theorem Proving*, second
  edition, Dover, 2015, §5.6 (why the equality rules allow new atomic formulas).
-/

public section

universe u v

open FirstOrder Language BoundedFormula

namespace TauCeti.SequentCalculus

variable {L : Language.{u, v}} {α : Type*}

namespace IsSubformulaInstance

variable {S T : Set (L.Formula α)} {φ : L.Formula α}

/-- A formula that is a subformula instance of `T` is atomic or a subformula instance of `S` when
every member of `T` is: an atomic formula is neither an implication nor a universal formula, so
it has no subformula instances besides itself. -/
theorem isAtomic_or (h : IsSubformulaInstance T φ)
    (hT : ∀ ψ ∈ T, ψ.IsAtomic ∨ IsSubformulaInstance S ψ) :
    φ.IsAtomic ∨ IsSubformulaInstance S φ := by
  induction h with
  | mem h => exact hT _ h
  | @imp_left φ ψ _ ih => exact .inr (ih.resolve_left fun h => h.ne_imp φ ψ rfl).imp_left
  | @imp_right φ ψ _ ih => exact .inr (ih.resolve_left fun h => h.ne_imp φ ψ rfl).imp_right
  | @all_inst φ t _ ih => exact .inr ((ih.resolve_left (not_all_isAtomic φ)).all_inst t)

/-- The subformula instances of a set of atomic formulas are its members: an atomic formula is
neither an implication nor a universal formula. -/
theorem mem_of_forall_isAtomic (h : IsSubformulaInstance S φ) (hS : ∀ ψ ∈ S, ψ.IsAtomic) :
    φ ∈ S := by
  induction h with
  | mem h => exact h
  | @imp_left φ ψ _ ih => exact absurd rfl ((hS _ ih).ne_imp φ ψ)
  | @imp_right φ ψ _ ih => exact absurd rfl ((hS _ ih).ne_imp φ ψ)
  | @all_inst φ t _ ih => exact absurd (hS _ ih) (not_all_isAtomic φ)

end IsSubformulaInstance

/-- The only subformula instance of an atomic formula is the formula itself. -/
@[simp]
theorem isSubformulaInstance_singleton_iff_of_isAtomic {p φ : L.Formula α} (hp : p.IsAtomic) :
    IsSubformulaInstance {p} φ ↔ φ = p :=
  ⟨fun h => h.mem_of_forall_isAtomic fun _ hψ => hψ ▸ hp, fun h => .mem h⟩

/-- The only subformula instance of `⊥` is `⊥` itself: like an atomic formula, `⊥` is neither an
implication nor a universal formula. -/
@[simp]
theorem isSubformulaInstance_singleton_bot_iff {φ : L.Formula α} :
    IsSubformulaInstance {(⊥ : L.Formula α)} φ ↔ φ = ⊥ := by
  refine ⟨fun h => ?_, fun h => .mem h⟩
  induction h with
  | mem h => exact h
  | imp_left _ ih | imp_right _ ih | all_inst _ _ ih => cases ih

/-- No formula is a subformula instance of the empty set. -/
@[simp]
theorem not_isSubformulaInstance_empty {φ : L.Formula α} :
    ¬IsSubformulaInstance (∅ : Set (L.Formula α)) φ := fun h => by
  induction h with
  | mem h => exact h
  | imp_left _ ih | imp_right _ ih | all_inst _ _ ih => exact ih

/-- The subformula instances of a union are those of either part, since each step from a
subformula instance to another has a single premise. -/
@[simp]
theorem isSubformulaInstance_union_iff {S T : Set (L.Formula α)} {φ : L.Formula α} :
    IsSubformulaInstance (S ∪ T) φ ↔ IsSubformulaInstance S φ ∨ IsSubformulaInstance T φ := by
  refine ⟨fun h => ?_, fun h => h.elim (·.mono Set.subset_union_left)
    (·.mono Set.subset_union_right)⟩
  induction h with
  | mem h => exact h.imp .mem .mem
  | imp_left _ ih => exact ih.imp .imp_left .imp_left
  | imp_right _ ih => exact ih.imp .imp_right .imp_right
  | all_inst t _ ih => exact ih.imp (.all_inst t) (.all_inst t)

/-- The subformula instances of `insert φ S` are those of `φ` and those of `S`. -/
@[simp]
theorem isSubformulaInstance_insert_iff {φ χ : L.Formula α} {S : Set (L.Formula α)} :
    IsSubformulaInstance (insert φ S) χ ↔
      IsSubformulaInstance {φ} χ ∨ IsSubformulaInstance S χ := by
  rw [Set.insert_eq, isSubformulaInstance_union_iff]

/-- The subformula instances of an implication `φ → ψ` are the implication itself and the
subformula instances of `φ` and of `ψ`. -/
@[simp]
theorem isSubformulaInstance_singleton_imp_iff {φ ψ χ : L.Formula α} :
    IsSubformulaInstance {φ.imp ψ} χ ↔
      χ = φ.imp ψ ∨ IsSubformulaInstance {φ} χ ∨ IsSubformulaInstance {ψ} χ := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | mem h => exact .inl h
    | imp_left _ ih =>
      exact .inr (ih.elim (fun h => .inl (.mem (imp.inj h).1)) (Or.imp .imp_left .imp_left))
    | imp_right _ ih =>
      exact .inr (ih.elim (fun h => .inr (.mem (imp.inj h).2)) (Or.imp .imp_right .imp_right))
    | all_inst t _ ih =>
      exact .inr (ih.elim (fun h => by cases h) (Or.imp (.all_inst t) (.all_inst t)))
  · rintro (rfl | h | h)
    · exact .mem rfl
    · exact h.trans (by rintro _ rfl; exact (IsSubformulaInstance.mem rfl).imp_left)
    · exact h.trans (by rintro _ rfl; exact (IsSubformulaInstance.mem rfl).imp_right)

/-- The subformula instances of a universal formula `∀'φ` are the formula itself and the
subformula instances of its instances `φ[t]`. -/
@[simp]
theorem isSubformulaInstance_singleton_all_iff {φ : L.BoundedFormula α 1} {χ : L.Formula α} :
    IsSubformulaInstance {φ.all} χ ↔ χ = φ.all ∨ ∃ t, IsSubformulaInstance {φ.inst ![t]} χ := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | mem h => exact .inl h
    | imp_left _ ih => exact .inr (ih.elim (fun h => by cases h) fun ⟨t, h⟩ => ⟨t, h.imp_left⟩)
    | imp_right _ ih => exact .inr (ih.elim (fun h => by cases h) fun ⟨t, h⟩ => ⟨t, h.imp_right⟩)
    | all_inst t _ ih =>
      exact .inr (ih.elim (fun h => ⟨t, .mem (by rw [all.inj h]; rfl)⟩) fun ⟨s, h⟩ =>
        ⟨s, h.all_inst t⟩)
  · rintro (rfl | ⟨t, h⟩)
    · exact .mem rfl
    · exact h.trans (by rintro _ rfl; exact (IsSubformulaInstance.mem rfl).all_inst t)

end TauCeti.SequentCalculus
