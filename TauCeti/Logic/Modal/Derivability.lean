/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.Order.Directed
public import TauCeti.Logic.Modal.Formula
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Card

/-!
# Derivability in normal modal logic

In a tautological instance, every boxed formula acts as a single propositional atom.
For an infinite variable type this agrees with substitution in modal-free tautologies.

`Proves` closes the axioms under modus ponens and necessitation. `Derives` encodes a
finite list of local hypotheses as antecedents of a theorem. This keeps necessitation
from applying to local hypotheses. The deduction theorem discharges all occurrences
of one hypothesis, regardless of their position in the list.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Definitions 1.14, 3.1–3.3, 3.10 and 3.36,
  Propositions 3.6 and 3.37.
-/

public section

namespace TauCeti.Modal

open Formula

variable {α β : Type*}

/-- Classical evaluation, taking both variables and boxed formulas as atoms. -/
def boolEval (v : Formula α → Prop) : Formula α → Prop
  | var p => v (var p)
  | bot => False
  | imp φ ψ => boolEval v φ → boolEval v ψ
  | box φ => v (box φ)

@[simp] theorem boolEval_var (v : Formula α → Prop) (p : α) :
    boolEval v (var p) ↔ v (var p) := (Iff.rfl)

@[simp] theorem not_boolEval_bot (v : Formula α → Prop) : ¬ boolEval v bot := by
  simp [boolEval]

@[simp] theorem boolEval_imp (v : Formula α → Prop) (φ ψ : Formula α) :
    boolEval v (imp φ ψ) ↔ (boolEval v φ → boolEval v ψ) := (Iff.rfl)

@[simp] theorem boolEval_box (v : Formula α → Prop) (φ : Formula α) :
    boolEval v (box φ) ↔ v (box φ) := (Iff.rfl)

@[simp] theorem boolEval_neg (v : Formula α → Prop) (φ : Formula α) :
    boolEval v φ.neg ↔ ¬ boolEval v φ := by simp [neg_def]

@[simp] theorem boolEval_dia (v : Formula α → Prop) (φ : Formula α) :
    boolEval v φ.dia ↔ ¬ v (box φ.neg) := by simp [dia_def]

/-- Evaluation of an implication chain requires all its antecedents at once. -/
theorem boolEval_foldr_imp (v : Formula α → Prop) (l : List (Formula α)) (φ : Formula α) :
    boolEval v (l.foldr imp φ) ↔ ((∀ ψ ∈ l, boolEval v ψ) → boolEval v φ) := by
  induction l with
  | nil => simp
  | cons ψ l ih => simp only [List.foldr_cons, boolEval_imp, ih, List.forall_mem_cons, and_imp]

/-- A formula true for every assignment to its propositional atoms. -/
def IsTautology (φ : Formula α) : Prop := ∀ v, boolEval v φ

theorem isTautology_iff {φ : Formula α} : IsTautology φ ↔ ∀ v, boolEval v φ := (Iff.rfl)

/-- Substitution of formulas for variables in a modal-free source formula.
There is no box constructor, so a box in the result must come from the substitution. -/
inductive Formula.PropositionalSubst (σ : α → Formula β) : Formula α → Formula β → Prop where
  /-- Replace a variable by its assigned formula. -/
  | var (p : α) : PropositionalSubst σ (.var p) (σ p)
  /-- Keep falsity. -/
  | bot : PropositionalSubst σ .bot .bot
  /-- Substitute in both sides of an implication. -/
  | imp {φ ψ : Formula α} {φ' ψ' : Formula β} :
      PropositionalSubst σ φ φ' → PropositionalSubst σ ψ ψ' →
      PropositionalSubst σ (.imp φ ψ) (.imp φ' ψ')

namespace Formula.PropositionalSubst

variable {σ : α → Formula β} {ξ η : Formula α} {θ : Formula β}

@[simp] theorem var_iff {p : α} : PropositionalSubst σ (Formula.var p) θ ↔ θ = σ p := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ .var p⟩
  cases h
  rfl

@[simp] theorem bot_iff : PropositionalSubst σ Formula.bot θ ↔ θ = Formula.bot := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ .bot⟩
  cases h
  rfl

@[simp] theorem imp_iff : PropositionalSubst σ (Formula.imp ξ η) θ ↔
    ∃ ξ' η', θ = Formula.imp ξ' η' ∧ PropositionalSubst σ ξ ξ' ∧ PropositionalSubst σ η η' := by
  constructor
  · intro h
    cases h with
    | imp hξ hη => exact ⟨_, _, rfl, hξ, hη⟩
  · rintro ⟨_, _, h, hξ, hη⟩
    exact h.symm ▸ .imp hξ hη

@[simp] theorem not_box : ¬ PropositionalSubst σ (box ξ) θ := fun h => by cases h

end Formula.PropositionalSubst

/-- Substitution into a modal-free tautology gives a tautological instance. -/
theorem Formula.PropositionalSubst.isTautology {σ : α → Formula β} {φ : Formula α}
    {ψ : Formula β} (h : PropositionalSubst σ φ ψ) (hφ : IsTautology φ) : IsTautology ψ := by
  intro v
  let w : Formula α → Prop := fun χ => ∀ p, χ = Formula.var p → boolEval v (σ p)
  suffices boolEval w φ ↔ boolEval v ψ from this.mp (hφ w)
  clear hφ
  induction h with
  | var => simp [w]
  | bot => simp
  | imp _ _ ih₁ ih₂ => simp only [boolEval_imp, ih₁, ih₂]

private theorem exists_propositionalSubst [DecidableEq α] (φ : Formula α)
    (f : Formula α → α) (σ : α → Formula α) (hf : ∀ ψ ∈ φ.subformulas, σ (f ψ) = ψ) :
    ∃ χ, PropositionalSubst σ χ φ ∧
      ∀ v, boolEval v χ ↔ boolEval (fun ψ => v (var (f ψ))) φ := by
  induction φ with
  | var p =>
    refine ⟨var (f (var p)), ?_, fun v => by simp⟩
    simpa only [hf _ (mem_subformulas_self _)] using PropositionalSubst.var (σ := σ) (f (var p))
  | bot => exact ⟨bot, .bot, fun v => by simp⟩
  | box ψ _ =>
    refine ⟨var (f (box ψ)), ?_, fun v => by simp⟩
    simpa only [hf _ (mem_subformulas_self _)] using PropositionalSubst.var (σ := σ) (f (box ψ))
  | imp ψ θ ihψ ihθ =>
    obtain ⟨χ, hχ, eχ⟩ := ihψ fun ξ h => hf ξ (by simp [h])
    obtain ⟨η, hη, eη⟩ := ihθ fun ξ h => hf ξ (by simp [h])
    exact ⟨imp χ η, .imp hχ hη, fun v => by simp only [boolEval_imp, eχ, eη]⟩

/-- Over an infinite variable type, a formula is tautological exactly when it is a
substitution instance of a modal-free tautology. -/
theorem isTautology_iff_exists_propositionalSubst [Infinite α] (φ : Formula α) :
    IsTautology φ ↔ ∃ (χ : Formula α) (σ : α → Formula α),
      IsTautology χ ∧ PropositionalSubst σ χ φ := by
  classical
  refine ⟨fun h => ?_, fun ⟨_, _, hχ, hs⟩ => hs.isTautology hχ⟩
  let s : Set (Formula α) := ↑φ.subformulas
  have hle : s.encard ≤ (Set.univ : Set α).encard := by
    rw [Set.encard_eq_top Set.infinite_univ]
    exact le_top
  obtain ⟨f, _, hf⟩ := φ.subformulas.finite_toSet.exists_injOn_of_encard_le hle
  let : Nonempty (Formula α) := ⟨bot⟩
  obtain ⟨χ, hχ, eχ⟩ := exists_propositionalSubst φ f (Function.invFunOn f s)
    (fun _ h => hf.leftInvOn_invFunOn (Finset.mem_coe.mpr h))
  exact ⟨χ, _, fun v => (eχ v).mpr (h _), hχ⟩

/-- Theorems of the normal modal logic with extra axioms `Ax`. -/
inductive Proves (Ax : Set (Formula α)) : Formula α → Prop where
  /-- Tautological instances are theorems. -/
  | taut {φ} : IsTautology φ → Proves Ax φ
  /-- Distribution of necessity over implication. -/
  | distrib (φ ψ) : Proves Ax (imp (box (imp φ ψ)) (imp (box φ) (box ψ)))
  /-- An extra axiom. -/
  | ax {φ} : φ ∈ Ax → Proves Ax φ
  /-- Modus ponens. -/
  | mp {φ ψ} : Proves Ax (imp φ ψ) → Proves Ax φ → Proves Ax ψ
  /-- Necessitation applies to theorems. -/
  | nec {φ} : Proves Ax φ → Proves Ax (box φ)

/-- Local derivability uses a finite list of hypotheses, discharged inside a theorem. -/
def Derives (Ax Γ : Set (Formula α)) (φ : Formula α) : Prop :=
  ∃ l : List (Formula α), (∀ ψ ∈ l, ψ ∈ Γ) ∧ Proves Ax (l.foldr imp φ)

variable {Ax Ax' Γ Δ : Set (Formula α)} {φ ψ χ : Formula α}

theorem derives_iff : Derives Ax Γ φ ↔
    ∃ l : List (Formula α), (∀ ψ ∈ l, ψ ∈ Γ) ∧ Proves Ax (l.foldr imp φ) := (Iff.rfl)

/-- To transport a theorem, it suffices to prove the extra axioms of its system. -/
theorem Proves.of_axioms (h : Proves Ax φ) (hAx : ∀ ξ ∈ Ax, Proves Ax' ξ) : Proves Ax' φ := by
  induction h with
  | taut ht => exact .taut ht
  | distrib ξ η => exact .distrib ξ η
  | ax ha => exact hAx _ ha
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih

/-- Theorems persist under extension of the extra axiom set. -/
theorem Proves.mono (h : Proves Ax φ) (hAx : Ax ⊆ Ax') : Proves Ax' φ :=
  h.of_axioms fun _ hξ => .ax (hAx hξ)

/-- Composition of provable implications. -/
theorem Proves.imp_trans (h : Proves Ax (imp φ ψ)) (h' : Proves Ax (imp ψ χ)) :
    Proves Ax (imp φ χ) := by
  refine .mp (.mp (.taut ?_) h) h'
  intro v
  simp only [boolEval_imp]
  exact fun f g => g ∘ f

/-- Contraposition reverses a provable implication. -/
theorem Proves.contrapose (h : Proves Ax (imp φ ψ)) : Proves Ax (imp ψ.neg φ.neg) := by
  refine .mp (.taut ?_) h
  intro v
  simp only [boolEval_imp, boolEval_neg]
  exact mt

/-- Double negation introduction in any normal system. -/
theorem Proves.imp_neg_neg (φ : Formula α) : Proves Ax (imp φ φ.neg.neg) :=
  .taut fun v => by simp

/-- Double negation elimination in any normal system. -/
theorem Proves.neg_neg_imp (φ : Formula α) : Proves Ax (imp φ.neg.neg φ) :=
  .taut fun v => by simp

/-- Necessity preserves provable implications. -/
theorem Proves.box_imp_box (h : Proves Ax (imp φ ψ)) : Proves Ax (imp (box φ) (box ψ)) :=
  .mp (.distrib φ ψ) h.nec

/-- Possibility preserves provable implications. -/
theorem Proves.dia_imp_dia (h : Proves Ax (imp φ ψ)) : Proves Ax (imp φ.dia ψ.dia) := by
  rw [dia_def, dia_def]
  exact h.contrapose.box_imp_box.contrapose

/-- Iterated necessity preserves provable implications. -/
theorem Proves.box_iterate_imp_box_iterate (n : ℕ) (h : Proves Ax (imp φ ψ)) :
    Proves Ax (imp (box^[n] φ) (box^[n] ψ)) := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [Function.iterate_succ_apply'] using ih.box_imp_box

/-- Iterated possibility preserves provable implications. -/
theorem Proves.dia_iterate_imp_dia_iterate (n : ℕ) (h : Proves Ax (imp φ ψ)) :
    Proves Ax (imp (dia^[n] φ) (dia^[n] ψ)) := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [Function.iterate_succ_apply'] using ih.dia_imp_dia

/-- A provable implication chain with provable antecedents yields its conclusion. -/
theorem Proves.of_foldr_imp {l : List (Formula α)} (h : Proves Ax (l.foldr imp φ))
    (hl : ∀ ξ ∈ l, Proves Ax ξ) : Proves Ax φ := by
  induction l with
  | nil => exact h
  | cons ξ l ih =>
    obtain ⟨hξ, hl'⟩ := List.forall_mem_cons.mp hl
    exact ih (h.mp hξ) hl'

/-- A finite list of theorems entails all its propositional consequences. -/
theorem Proves.of_boolEval {l : List (Formula α)} (hl : ∀ ξ ∈ l, Proves Ax ξ)
    (h : ∀ v, (∀ ξ ∈ l, boolEval v ξ) → boolEval v χ) : Proves Ax χ :=
  (Proves.taut (fun v => (boolEval_foldr_imp v l χ).mpr (h v))).of_foldr_imp hl

/-- A boxed implication chain distributes over all of its antecedents. -/
theorem Proves.box_foldr_imp (l : List (Formula α)) (φ : Formula α) :
    Proves Ax (imp (box (l.foldr imp φ)) ((l.map box).foldr imp (box φ))) := by
  induction l with
  | nil => exact .taut fun v => by simp
  | cons ψ l ih =>
    refine Proves.of_boolEval (l := [imp (box (imp ψ (l.foldr imp φ)))
      (imp (box ψ) (box (l.foldr imp φ))),
      imp (box (l.foldr imp φ)) ((l.map box).foldr imp (box φ))]) ?_ ?_
    · exact List.forall_mem_cons.mpr ⟨Proves.distrib _ _, by simpa using ih⟩
    · intro v hv
      have ⟨hd, hi⟩ := (List.forall_mem_cons.mp hv).imp_right List.forall_mem_singleton.mp
      simp only [List.foldr_cons, List.map_cons, boolEval_imp] at hd hi ⊢
      exact fun hb hψ => hi (hd hb hψ)

/-- The rule rk boxes each premise and the conclusion of a provable implication chain. -/
theorem Proves.rk {l : List (Formula α)} (h : Proves Ax (l.foldr imp φ)) :
    Proves Ax ((l.map box).foldr imp (box φ)) :=
  .mp (.box_foldr_imp l φ) h.nec

/-- Every theorem is derivable in any context. -/
theorem Proves.derives (h : Proves Ax φ) : Derives Ax Γ φ :=
  ⟨[], by simp, h⟩

/-- Derivability without local hypotheses is theoremhood in the same axiom system. -/
@[simp] theorem derives_empty_iff : Derives Ax ∅ φ ↔ Proves Ax φ := by
  refine ⟨fun ⟨l, hl, h⟩ => ?_, Proves.derives⟩
  have he : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun ξ hξ => hl ξ hξ
  subst l
  exact h

/-- One may use a local hypothesis directly. -/
theorem Derives.of_mem (h : φ ∈ Γ) : Derives Ax Γ φ :=
  ⟨[φ], by simpa, .taut fun v => by simp⟩

/-- Weakening the context preserves a derivation. -/
theorem Derives.mono (h : Derives Ax Γ φ) (hΓ : Γ ⊆ Δ) : Derives Ax Δ φ := by
  obtain ⟨l, hl, hp⟩ := h
  exact ⟨l, fun ξ hξ => hΓ (hl ξ hξ), hp⟩

/-- Extending the axiom set preserves a derivation. -/
theorem Derives.mono_axioms (h : Derives Ax Γ φ) (hAx : Ax ⊆ Ax') : Derives Ax' Γ φ := by
  obtain ⟨l, hl, hp⟩ := h
  exact ⟨l, hl, hp.mono hAx⟩

/-- An implication and its antecedent derivable in the same context yield its consequent
in that context. -/
theorem Derives.mp (h : Derives Ax Γ (imp φ ψ)) (hφ : Derives Ax Γ φ) :
    Derives Ax Γ ψ := by
  obtain ⟨l, hl, hp⟩ := h
  obtain ⟨m, hm, hq⟩ := hφ
  refine ⟨l ++ m, List.forall_mem_append.mpr ⟨hl, hm⟩, ?_⟩
  refine Proves.of_boolEval (l := [l.foldr imp (imp φ ψ), m.foldr imp φ]) ?_ ?_
  · exact List.forall_mem_cons.mpr ⟨hp, by simpa using hq⟩
  · intro v h
    have ⟨h₁, h₂⟩ := (List.forall_mem_cons.mp h).imp_right List.forall_mem_singleton.mp
    simp only [boolEval_foldr_imp, boolEval_imp] at h₁ h₂ ⊢
    intro hv
    obtain ⟨hₗ, hₘ⟩ := List.forall_mem_append.mp hv
    exact h₁ hₗ (h₂ hₘ)

/-- Cut replaces each local hypothesis by a derivation from a new context. -/
theorem Derives.cut (h : Derives Ax Γ φ) (hΓ : ∀ ξ ∈ Γ, Derives Ax Δ ξ) :
    Derives Ax Δ φ := by
  obtain ⟨l, hl, hp⟩ := h
  have hd : Derives Ax Δ (l.foldr imp φ) := hp.derives
  clear hp
  induction l with
  | nil => exact hd
  | cons ξ l ih =>
    obtain ⟨hξ, hl'⟩ := List.forall_mem_cons.mp hl
    exact ih hl' (hd.mp (hΓ ξ hξ))

/-- If a formula follows from hypotheses whose boxes lie in the current context,
its box follows in that context by the rule rk. -/
theorem Derives.box (h : Derives Ax (Formula.box ⁻¹' Γ) φ) : Derives Ax Γ (Formula.box φ) := by
  obtain ⟨l, hl, hp⟩ := h
  refine ⟨l.map Formula.box, ?_, hp.rk⟩
  intro ψ hψ
  obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.mp hψ
  exact hl ξ hξ

/-- The rule rk for `n`-fold boxes: if a formula follows from hypotheses whose `n`-fold boxes lie
in the current context, its `n`-fold box follows in that context. -/
theorem Derives.box_iterate {n : ℕ} (h : Derives Ax (Formula.box^[n] ⁻¹' Γ) φ) :
    Derives Ax Γ (Formula.box^[n] φ) := by
  induction n generalizing φ with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ, Set.preimage_comp] at h
    rw [Function.iterate_succ_apply]
    exact ih h.box

/-- The deduction theorem for local consequence. -/
theorem derives_insert_iff : Derives Ax (insert ψ Γ) φ ↔ Derives Ax Γ (imp ψ φ) := by
  classical
  refine ⟨fun ⟨l, hl, hp⟩ => ?_, fun h =>
    (h.mono (Set.subset_insert ψ Γ)).mp (.of_mem (Set.mem_insert ψ Γ))⟩
  refine ⟨l.filter (· ≠ ψ), ?_, .mp (.taut ?_) hp⟩
  · intro ξ hξ
    simp only [List.mem_filter, decide_eq_true_eq] at hξ
    exact (Set.mem_insert_iff.mp (hl ξ hξ.1)).resolve_left hξ.2
  · intro v
    simp only [boolEval_imp, boolEval_foldr_imp]
    intro h hv hψ
    apply h
    intro ξ hξ
    by_cases he : ξ = ψ
    · exact he ▸ hψ
    · exact hv ξ (by simp [hξ, he])

/-- A derivation from `A ∪ B`, where `B` is nonempty and directed under reverse provable
implication (any two members of `B` are provably implied by a common member), needs only one member
of `B`: some `ψ ∈ B` has `ψ → φ` derivable from `A`. -/
theorem Derives.exists_imp_of_union {A B : Set (Formula α)} (hne : B.Nonempty)
    (hB : DirectedOn (fun ψ χ => Proves Ax (imp χ ψ)) B) (h : Derives Ax (A ∪ B) φ) :
    ∃ ψ ∈ B, Derives Ax A (imp ψ φ) := by
  obtain ⟨l, hl, hp⟩ := h
  have : IsTrans (Formula α) (fun ψ χ => Proves Ax (imp χ ψ)) :=
    ⟨fun _ _ _ h h' => h'.imp_trans h⟩
  have := hne.to_subtype
  obtain ⟨⟨θ, hθ⟩, hθl⟩ :=
    hB.directed_val.finite_set_le (l.finite_toSet.preimage Subtype.val_injective.injOn)
  refine ⟨θ, hθ, derives_insert_iff.mp (Derives.cut (Γ := {ξ | ξ ∈ l}) ⟨l, fun _ h => h, hp⟩ ?_)⟩
  intro ξ hξ
  rcases hl ξ hξ with hA | hB
  · exact .of_mem (Set.mem_insert_of_mem θ hA)
  · exact (hθl ⟨ξ, hB⟩ hξ).derives.mp (.of_mem (Set.mem_insert θ A))

/-- A set closed under derivation is nonempty: it contains every theorem. -/
theorem nonempty_of_forall_derives_mem (hΓ : ∀ φ, Derives Ax Γ φ → φ ∈ Γ) : Γ.Nonempty :=
  ⟨_, hΓ (imp bot bot) (Proves.taut fun v => by simp only [boolEval_imp]; exact id).derives⟩

/-- A set closed under derivation is directed under reverse provable implication: with any two
members it contains their conjunction, which provably implies both. -/
theorem directedOn_of_forall_derives_mem (hΓ : ∀ φ, Derives Ax Γ φ → φ ∈ Γ) :
    DirectedOn (fun ψ χ => Proves Ax (imp χ ψ)) Γ := by
  intro φ hφ ψ hψ
  refine ⟨(imp φ ψ.neg).neg, hΓ _ (.mp (.mp (Proves.taut ?_).derives (.of_mem hφ)) (.of_mem hψ)),
    .taut ?_, .taut ?_⟩ <;>
  · intro v
    simp only [boolEval_imp, boolEval_neg]
    tauto

end TauCeti.Modal
