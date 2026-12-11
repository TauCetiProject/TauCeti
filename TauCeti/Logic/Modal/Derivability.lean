/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Modal.Formula
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Function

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

/-- With infinitely many variables, name the distinct maximal atoms by fresh variables.
Substituting the atoms back recovers the original formula. -/
theorem isTautology_iff_exists_propositionalSubst [Infinite α] (φ : Formula α) :
    IsTautology φ ↔ ∃ (χ : Formula α) (σ : α → Formula α),
      IsTautology χ ∧ PropositionalSubst σ χ φ := by
  classical
  refine ⟨fun h => ?_, fun ⟨_, _, hχ, hs⟩ => hs.isTautology hχ⟩
  let s : Set (Formula α) := ↑φ.subformulas
  let : Fintype s := inferInstanceAs (Fintype ↥φ.subformulas)
  have hinj : ∃ f : Formula α → α, Set.InjOn f s :=
    Set.exists_injOn_iff_injective.mpr
      ⟨_, (Infinite.natEmbedding α).injective.comp
        (Fin.val_injective.comp (Fintype.equivFin s).injective)⟩
  obtain ⟨f, hf⟩ := hinj
  let : Nonempty (Formula α) := ⟨bot⟩
  obtain ⟨χ, hχ, eχ⟩ :=
    exists_propositionalSubst φ f (Function.invFunOn f s) (fun _ h => hf.leftInvOn_invFunOn h)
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

/-- Two theorems imply any propositional consequence of them. -/
theorem Proves.of_boolEval (hφ : Proves Ax φ) (hψ : Proves Ax ψ)
    (h : ∀ v, boolEval v φ → boolEval v ψ → boolEval v χ) : Proves Ax χ :=
  .mp (.mp (.taut (fun v => (boolEval_imp ..).mpr fun hv =>
    (boolEval_imp ..).mpr (h v hv))) hφ) hψ

/-- A boxed implication chain distributes over all of its antecedents. -/
theorem Proves.box_foldr_imp (l : List (Formula α)) (φ : Formula α) :
    Proves Ax (imp (box (l.foldr imp φ)) ((l.map box).foldr imp (box φ))) := by
  induction l with
  | nil => exact .taut fun v => by simp
  | cons ψ l ih =>
    refine (Proves.distrib ψ (l.foldr imp φ)).of_boolEval ih ?_
    intro v
    simp only [List.foldr_cons, List.map_cons, boolEval_imp]
    exact fun hd hi hb hψ => hi (hd hb hψ)

/-- The rule rk boxes each premise and the conclusion of a provable implication chain. -/
theorem Proves.rk {l : List (Formula α)} (h : Proves Ax (l.foldr imp φ)) :
    Proves Ax ((l.map box).foldr imp (box φ)) :=
  .mp (.box_foldr_imp l φ) h.nec

/-- Every theorem is derivable in any context. -/
theorem Proves.derives (h : Proves Ax φ) : Derives Ax Γ φ :=
  ⟨[], by simp, h⟩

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

/-- Modus ponens concatenates the lists of local hypotheses. -/
theorem Derives.mp (h : Derives Ax Γ (imp φ ψ)) (hφ : Derives Ax Γ φ) :
    Derives Ax Γ ψ := by
  obtain ⟨l, hl, hp⟩ := h
  obtain ⟨m, hm, hq⟩ := hφ
  refine ⟨l ++ m, ?_, hp.of_boolEval hq ?_⟩
  · exact fun ξ hξ => (List.mem_append.mp hξ).elim (hl ξ) (hm ξ)
  · intro v
    simp only [boolEval_foldr_imp, boolEval_imp]
    exact fun h₁ h₂ hv => h₁ (fun ξ hx => hv ξ (List.mem_append_left _ hx))
      (h₂ fun ξ hx => hv ξ (List.mem_append_right _ hx))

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

end TauCeti.Modal
