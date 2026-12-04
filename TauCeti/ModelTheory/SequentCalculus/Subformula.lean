/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SequentCalculus.Derivation

/-!
# The subformula property of the sequent calculus `LK`

The *subformula instances* of a set `S` of first-order formulas are the least set of formulas
containing `S`, both sides of each of its implications, and every instance `φ[t]` of each of its
universal formulas `∀'φ`, at an arbitrary term `t`. Since the left and right universal rules put
instances at new terms into their premises, it is subformula instances rather than literal
subformulas that a derivation without cuts is confined to.

This file proves the *subformula property*: every formula occurring in a derivation of `Γ ⇒ Δ`
without cuts is atomic or a subformula instance of a formula of `Γ ∪ Δ`. Every rule other than cut
puts into its premises subformula instances of its principal formula, except the equality rules,
which put atomic formulas `t = t` and `φ[t]`; this is why atomic formulas are exempted. With cuts
the property fails, since a cut may introduce an arbitrary formula.

## Main definitions

* `TauCeti.SequentCalculus.IsSubformulaInstance`: the subformula instances of a set of formulas.

## Main results

* `TauCeti.SequentCalculus.IsSubformulaInstance.trans`: subformula instances of subformula
  instances of `S` are subformula instances of `S`.
* `TauCeti.SequentCalculus.isSubformulaInstance_union_iff`,
  `TauCeti.SequentCalculus.isSubformulaInstance_insert_iff`,
  `TauCeti.SequentCalculus.isSubformulaInstance_singleton_imp_iff`,
  `TauCeti.SequentCalculus.isSubformulaInstance_singleton_all_iff`,
  `TauCeti.SequentCalculus.isSubformulaInstance_singleton_iff_of_isAtomic` and
  `TauCeti.SequentCalculus.isSubformulaInstance_singleton_falsum_iff`: the subformula instances
  of a union, of an insertion, of an implication, of a universal formula, of an atomic formula and
  of `⊥`.
* `TauCeti.SequentCalculus.LKDerivation.subformula_property`: every formula occurring in a
  derivation without cuts is atomic or a subformula instance of its end sequent.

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

/-- The subformula instances of a set `S` of formulas: the members of `S`, both sides of an
implication that is a subformula instance, and every instance `φ[t]` of a universal formula `∀'φ`
that is a subformula instance, at an arbitrary term `t`. -/
inductive IsSubformulaInstance (S : Set (L.Formula α)) : L.Formula α → Prop
  /-- Every member of `S` is a subformula instance of `S`. -/
  | mem {φ : L.Formula α} (h : φ ∈ S) : IsSubformulaInstance S φ
  /-- The antecedent of an implication that is a subformula instance is one. -/
  | impLeft {φ ψ : L.Formula α} (h : IsSubformulaInstance S (φ.imp ψ)) : IsSubformulaInstance S φ
  /-- The consequent of an implication that is a subformula instance is one. -/
  | impRight {φ ψ : L.Formula α} (h : IsSubformulaInstance S (φ.imp ψ)) :
      IsSubformulaInstance S ψ
  /-- Every instance of a universal formula that is a subformula instance is one. -/
  | inst {φ : L.BoundedFormula α 1} (t : L.Term α) (h : IsSubformulaInstance S φ.all) :
      IsSubformulaInstance S (φ.inst ![t])

namespace IsSubformulaInstance

variable {S T : Set (L.Formula α)} {φ : L.Formula α}

/-- Subformula instances of `T` are subformula instances of `S` when every member of `T` is. -/
theorem trans (h : IsSubformulaInstance T φ) (hT : ∀ ψ ∈ T, IsSubformulaInstance S ψ) :
    IsSubformulaInstance S φ := by
  induction h with
  | mem h => exact hT _ h
  | impLeft _ ih => exact ih.impLeft
  | impRight _ ih => exact ih.impRight
  | inst t _ ih => exact ih.inst t

/-- Subformula instances are monotone in the set of formulas. -/
theorem mono (h : IsSubformulaInstance S φ) (hST : S ⊆ T) : IsSubformulaInstance T φ :=
  h.trans fun _ hψ => mem (hST hψ)

/-- A formula that is a subformula instance of `T` is atomic or a subformula instance of `S` when
every member of `T` is: an atomic formula is neither an implication nor a universal formula, so
it has no subformula instances besides itself. -/
theorem isAtomic_or (h : IsSubformulaInstance T φ)
    (hT : ∀ ψ ∈ T, ψ.IsAtomic ∨ IsSubformulaInstance S ψ) :
    φ.IsAtomic ∨ IsSubformulaInstance S φ := by
  induction h with
  | mem h => exact hT _ h
  | @impLeft φ ψ _ ih => exact .inr (ih.resolve_left fun h => h.ne_imp φ ψ rfl).impLeft
  | @impRight φ ψ _ ih => exact .inr (ih.resolve_left fun h => h.ne_imp φ ψ rfl).impRight
  | @inst φ t _ ih => exact .inr ((ih.resolve_left (not_all_isAtomic φ)).inst t)

/-- The subformula instances of a set of atomic formulas are its members: an atomic formula is
neither an implication nor a universal formula. -/
theorem mem_of_forall_isAtomic (h : IsSubformulaInstance S φ) (hS : ∀ ψ ∈ S, ψ.IsAtomic) :
    φ ∈ S := by
  induction h with
  | mem h => exact h
  | @impLeft φ ψ _ ih => exact absurd rfl ((hS _ ih).ne_imp φ ψ)
  | @impRight φ ψ _ ih => exact absurd rfl ((hS _ ih).ne_imp φ ψ)
  | @inst φ t _ ih => exact absurd (hS _ ih) (not_all_isAtomic φ)

end IsSubformulaInstance

/-- The only subformula instance of an atomic formula is the formula itself. -/
@[simp]
theorem isSubformulaInstance_singleton_iff_of_isAtomic {p φ : L.Formula α} (hp : p.IsAtomic) :
    IsSubformulaInstance {p} φ ↔ φ = p :=
  ⟨fun h => h.mem_of_forall_isAtomic fun _ hψ => hψ ▸ hp, fun h => .mem h⟩

/-- The only subformula instance of `⊥` is `⊥` itself: like an atomic formula, `⊥` is neither an
implication nor a universal formula. -/
@[simp]
theorem isSubformulaInstance_singleton_falsum_iff {φ : L.Formula α} :
    IsSubformulaInstance {(⊥ : L.Formula α)} φ ↔ φ = ⊥ := by
  refine ⟨fun h => ?_, fun h => .mem h⟩
  induction h with
  | mem h => exact h
  | impLeft _ ih | impRight _ ih | inst _ _ ih => cases ih

/-- No formula is a subformula instance of the empty set. -/
@[simp]
theorem not_isSubformulaInstance_empty {φ : L.Formula α} :
    ¬IsSubformulaInstance (∅ : Set (L.Formula α)) φ := fun h => by
  induction h with
  | mem h => exact h
  | impLeft _ ih | impRight _ ih | inst _ _ ih => exact ih

/-- The subformula instances of a union are those of either part, since each step from a
subformula instance to another has a single premise. -/
@[simp]
theorem isSubformulaInstance_union_iff {S T : Set (L.Formula α)} {φ : L.Formula α} :
    IsSubformulaInstance (S ∪ T) φ ↔ IsSubformulaInstance S φ ∨ IsSubformulaInstance T φ := by
  refine ⟨fun h => ?_, fun h => h.elim (·.mono Set.subset_union_left)
    (·.mono Set.subset_union_right)⟩
  induction h with
  | mem h => exact h.imp .mem .mem
  | impLeft _ ih => exact ih.imp .impLeft .impLeft
  | impRight _ ih => exact ih.imp .impRight .impRight
  | inst t _ ih => exact ih.imp (.inst t) (.inst t)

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
    | impLeft _ ih =>
      exact .inr (ih.elim (fun h => .inl (.mem (imp.inj h).1)) (Or.imp .impLeft .impLeft))
    | impRight _ ih =>
      exact .inr (ih.elim (fun h => .inr (.mem (imp.inj h).2)) (Or.imp .impRight .impRight))
    | inst t _ ih =>
      exact .inr (ih.elim (fun h => by cases h) (Or.imp (.inst t) (.inst t)))
  · rintro (rfl | h | h)
    · exact .mem rfl
    · exact h.trans (by rintro _ rfl; exact (IsSubformulaInstance.mem rfl).impLeft)
    · exact h.trans (by rintro _ rfl; exact (IsSubformulaInstance.mem rfl).impRight)

/-- The subformula instances of a universal formula `∀'φ` are the formula itself and the
subformula instances of its instances `φ[t]`. -/
@[simp]
theorem isSubformulaInstance_singleton_all_iff {φ : L.BoundedFormula α 1} {χ : L.Formula α} :
    IsSubformulaInstance {φ.all} χ ↔ χ = φ.all ∨ ∃ t, IsSubformulaInstance {φ.inst ![t]} χ := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | mem h => exact .inl h
    | impLeft _ ih => exact .inr (ih.elim (fun h => by cases h) fun ⟨t, h⟩ => ⟨t, h.impLeft⟩)
    | impRight _ ih => exact .inr (ih.elim (fun h => by cases h) fun ⟨t, h⟩ => ⟨t, h.impRight⟩)
    | inst t _ ih =>
      exact .inr (ih.elim (fun h => ⟨t, .mem (by rw [all.inj h]; rfl)⟩) fun ⟨s, h⟩ =>
        ⟨s, h.inst t⟩)
  · rintro (rfl | ⟨t, h⟩)
    · exact .mem rfl
    · exact h.trans (by rintro _ rfl; exact (IsSubformulaInstance.mem rfl).inst t)

namespace LKDerivation

variable {Γ Δ : Finset (L.Formula ℕ)}

/-- The formulas of a sequent are subformula instances of it. -/
private theorem union_subset_isAtomic_or :
    (↑Γ ∪ ↑Δ : Set (L.Formula ℕ)) ⊆ {ψ | ψ.IsAtomic ∨ IsSubformulaInstance (↑Γ ∪ ↑Δ) ψ} :=
  fun _ hψ => .inr (.mem hψ)

/-- If every formula of `Γ' ∪ Δ'` is atomic or a subformula instance of `Γ ∪ Δ`, then so is every
formula that is atomic or a subformula instance of `Γ' ∪ Δ'`: the step from the formulas of a
premise to those of the conclusion. -/
private theorem isAtomic_or_subset_of_subset {Γ' Δ' : Finset (L.Formula ℕ)}
    (h : (↑Γ' ∪ ↑Δ' : Set (L.Formula ℕ)) ⊆
      {ψ | ψ.IsAtomic ∨ IsSubformulaInstance (↑Γ ∪ ↑Δ) ψ}) :
    {ψ | ψ.IsAtomic ∨ IsSubformulaInstance (↑Γ' ∪ ↑Δ' : Set (L.Formula ℕ)) ψ} ⊆
      {ψ | ψ.IsAtomic ∨ IsSubformulaInstance (↑Γ ∪ ↑Δ) ψ} :=
  fun _ hψ => hψ.elim .inl fun hψ => hψ.isAtomic_or h

/-- The formulas of a derivation whose last rule has a premise `Γ' ⇒ Δ'` with formulas `F` are
atomic or subformula instances of the conclusion `Γ ⇒ Δ`, when those of `F` are atomic or subformula
instances of the premise and those of the premise are atomic or subformula instances of the
conclusion. -/
private theorem union_subset_isAtomic_or_of_premise {Γ' Δ' : Finset (L.Formula ℕ)}
    {F : Set (L.Formula ℕ)}
    (hF : F ⊆ {ψ | ψ.IsAtomic ∨ IsSubformulaInstance (↑Γ' ∪ ↑Δ' : Set (L.Formula ℕ)) ψ})
    (h : (↑Γ' ∪ ↑Δ' : Set (L.Formula ℕ)) ⊆
      {ψ | ψ.IsAtomic ∨ IsSubformulaInstance (↑Γ ∪ ↑Δ) ψ}) :
    ↑Γ ∪ ↑Δ ∪ F ⊆ {ψ | ψ.IsAtomic ∨ IsSubformulaInstance (↑Γ ∪ ↑Δ) ψ} :=
  Set.union_subset union_subset_isAtomic_or (hF.trans (isAtomic_or_subset_of_subset h))

/-- The subformula property: every formula occurring in a derivation of `Γ ⇒ Δ` without cuts is
atomic or a subformula instance of a formula of `Γ ∪ Δ`. -/
theorem subformula_property (d : LKDerivation Γ Δ) (hd : d.cutRank = 0) :
    ∀ ψ ∈ d.formulas, ψ.IsAtomic ∨ IsSubformulaInstance (↑Γ ∪ ↑Δ) ψ := by
  suffices d.formulas ⊆ {ψ | ψ.IsAtomic ∨ IsSubformulaInstance (↑Γ ∪ ↑Δ) ψ} from
    fun ψ hψ => this hψ
  classical
  -- Each premise adds to the sequent subformula instances of its principal formula, or atomic
  -- formulas for the equality rules; the formulas of the premise then stay among those of the
  -- conclusion that are atomic or subformula instances of it.
  induction d with
  | ax => rw [formulas_ax]; exact union_subset_isAtomic_or
  | botL => rw [formulas_botL]; exact union_subset_isAtomic_or
  | @impL Γ Δ φ ψ h _ _ ih₁ ih₂ =>
    simp only [cutRank_impL, Nat.max_eq_zero_iff] at hd
    have himp : IsSubformulaInstance (↑Γ ∪ ↑Δ) (φ.imp ψ) := .mem (by simp [h])
    rw [formulas_impL]
    refine Set.union_subset (union_subset_isAtomic_or_of_premise (ih₁ hd.1) ?_)
      ((ih₂ hd.2).trans (isAtomic_or_subset_of_subset ?_)) <;>
    simp only [Finset.coe_insert, Set.union_insert, Set.insert_union, Set.insert_subset_iff]
    exacts [⟨.inr himp.impLeft, union_subset_isAtomic_or⟩,
      ⟨.inr himp.impRight, union_subset_isAtomic_or⟩]
  | @impR Γ Δ φ ψ h _ ih =>
    have himp : IsSubformulaInstance (↑Γ ∪ ↑Δ) (φ.imp ψ) := .mem (by simp [h])
    rw [cutRank_impR] at hd; rw [formulas_impR]
    refine union_subset_isAtomic_or_of_premise (ih hd) ?_
    simp only [Finset.coe_insert, Set.union_insert, Set.insert_union, Set.insert_subset_iff]
    exact ⟨.inr himp.impRight, .inr himp.impLeft, union_subset_isAtomic_or⟩
  | allL φ t h _ ih =>
    rw [cutRank_allL] at hd; rw [formulas_allL]
    refine union_subset_isAtomic_or_of_premise (ih hd) ?_
    simp only [Finset.coe_insert, Set.insert_union, Set.insert_subset_iff]
    exact ⟨.inr ((IsSubformulaInstance.mem (by simp [h])).inst t), union_subset_isAtomic_or⟩
  | allR φ y h _ _ ih =>
    rw [cutRank_allR] at hd; rw [formulas_allR]
    refine union_subset_isAtomic_or_of_premise (ih hd) ?_
    simp only [Finset.coe_insert, Set.union_insert, Set.insert_subset_iff]
    exact ⟨.inr ((IsSubformulaInstance.mem (by simp [h])).inst _), union_subset_isAtomic_or⟩
  | ref t _ ih =>
    rw [cutRank_ref] at hd; rw [formulas_ref]
    refine union_subset_isAtomic_or_of_premise (ih hd) ?_
    simp only [Finset.coe_insert, Set.insert_union, Set.insert_subset_iff]
    exact ⟨.inl (Formula.isAtomic_equal t t), union_subset_isAtomic_or⟩
  | repl φ hφ s t _ _ _ ih =>
    rw [cutRank_repl] at hd; rw [formulas_repl]
    refine union_subset_isAtomic_or_of_premise (ih hd) ?_
    simp only [Finset.coe_insert, Set.insert_union, Set.insert_subset_iff]
    exact ⟨.inl (hφ.inst _), union_subset_isAtomic_or⟩
  | cut => simp at hd

end LKDerivation

end TauCeti.SequentCalculus
