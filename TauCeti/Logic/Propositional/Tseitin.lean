/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Logic.Propositional.Formula
public import TauCeti.Logic.Propositional.Clause

/-!
# Definitional clauses named by propositional subformulas

Naming subformulas lets clause constraints describe evaluation without distributing
disjunctions over conjunctions. The root is asserted true, and the definitional clauses
give exactly the extensions of satisfying assignments on the original variables.
Positive polarity states that a subformula's name implies its definition; negative
polarity states the converse. Repeated subformulas use the same variable.

The full transformation contributes at most three clauses per connective or constant
across both polarities, plus a unit asserting the root. Every clause has width at most
three, contains no complementary pair and uses only names of subformulas.

## References

G. S. Tseitin, *On the complexity of derivation in propositional calculus* (1968).
-/

public section

namespace TauCeti.Propositional.PropForm

variable {V : Type*} [DecidableEq V]

/-- Definitional clauses at a polarity, with each subformula named by itself. -/
def defClauses : Bool → PropForm V → CNF (PropForm V)
  | _, var _ => ∅
  | true, tru => ∅
  | false, tru => {{(tru, true)}}
  | true, fls => {{(fls, false)}}
  | false, fls => ∅
  | true, neg φ => insert {(neg φ, false), (φ, false)} (φ.defClauses false)
  | false, neg φ => insert {(neg φ, true), (φ, true)} (φ.defClauses true)
  | true, and φ ψ =>
      insert {(and φ ψ, false), (φ, true)}
        (insert {(and φ ψ, false), (ψ, true)} (φ.defClauses true ∪ ψ.defClauses true))
  | false, and φ ψ =>
      insert {(and φ ψ, true), (φ, false), (ψ, false)}
        (φ.defClauses false ∪ ψ.defClauses false)
  | true, or φ ψ =>
      insert {(or φ ψ, false), (φ, true), (ψ, true)}
        (φ.defClauses true ∪ ψ.defClauses true)
  | false, or φ ψ =>
      insert {(or φ ψ, true), (φ, false)}
        (insert {(or φ ψ, true), (ψ, false)} (φ.defClauses false ∪ ψ.defClauses false))

/-- Full definitional clauses with the root asserted true. -/
def tseitin (φ : PropForm V) : CNF (PropForm V) :=
  insert {(φ, true)} (φ.defClauses true ∪ φ.defClauses false)

/-- A variable contributes no definitional clauses at either polarity. -/
@[simp]
theorem defClauses_var (v : V) (b : Bool) : (var v).defClauses b = ∅ := (rfl)

/-- Truth contributes no clauses at positive polarity. -/
@[simp]
theorem defClauses_true_tru : (tru : PropForm V).defClauses true = ∅ := (rfl)

/-- Truth at negative polarity asserts its name. -/
@[simp]
theorem defClauses_false_tru : (tru : PropForm V).defClauses false = {{(tru, true)}} := (rfl)

/-- Falsehood at positive polarity denies its name. -/
@[simp]
theorem defClauses_true_fls : (fls : PropForm V).defClauses true = {{(fls, false)}} := (rfl)

/-- Falsehood contributes no clauses at negative polarity. -/
@[simp]
theorem defClauses_false_fls : (fls : PropForm V).defClauses false = ∅ := (rfl)

/-- Positive negation relates the two negative names and reverses the child polarity. -/
@[simp]
theorem defClauses_true_neg (φ : PropForm V) :
    (neg φ).defClauses true = insert {(neg φ, false), (φ, false)} (φ.defClauses false) :=
  (rfl)

/-- Negative negation relates the two positive names and reverses the child polarity. -/
@[simp]
theorem defClauses_false_neg (φ : PropForm V) :
    (neg φ).defClauses false = insert {(neg φ, true), (φ, true)} (φ.defClauses true) :=
  (rfl)

/-- Positive conjunction requires both child names and their positive definitions. -/
@[simp]
theorem defClauses_true_and (φ ψ : PropForm V) :
    (and φ ψ).defClauses true = insert {(and φ ψ, false), (φ, true)}
      (insert {(and φ ψ, false), (ψ, true)} (φ.defClauses true ∪ ψ.defClauses true)) := (rfl)

/-- Negative conjunction requires one negative child name and both negative definitions. -/
@[simp]
theorem defClauses_false_and (φ ψ : PropForm V) :
    (and φ ψ).defClauses false = insert {(and φ ψ, true), (φ, false), (ψ, false)}
      (φ.defClauses false ∪ ψ.defClauses false) := (rfl)

/-- Positive disjunction requires one positive child name and both positive definitions. -/
@[simp]
theorem defClauses_true_or (φ ψ : PropForm V) :
    (or φ ψ).defClauses true = insert {(or φ ψ, false), (φ, true), (ψ, true)}
      (φ.defClauses true ∪ ψ.defClauses true) := (rfl)

/-- Negative disjunction requires both negative child names and their negative definitions. -/
@[simp]
theorem defClauses_false_or (φ ψ : PropForm V) :
    (or φ ψ).defClauses false = insert {(or φ ψ, true), (φ, false)}
      (insert {(or φ ψ, true), (ψ, false)} (φ.defClauses false ∪ ψ.defClauses false)) := (rfl)

/-- At either polarity each connective or constant contributes at most two clauses. -/
theorem card_defClauses_le (b : Bool) (φ : PropForm V) :
    (φ.defClauses b).card ≤ 2 * φ.size := by
  induction φ generalizing b with
  | var => simp
  | tru | fls => cases b <;> simp
  | neg φ ih =>
    cases b <;> simp only [defClauses_true_neg, defClauses_false_neg, size_neg] <;>
      refine (Finset.card_insert_le _ _).trans ?_ <;>
      have := ih true <;> have := ih false <;> omega
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    have h (b : Bool) : (φ.defClauses b ∪ ψ.defClauses b).card ≤ 2 * φ.size + 2 * ψ.size :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (ihφ b) (ihψ b))
    cases b <;> simp only [defClauses_true_and, defClauses_false_and, defClauses_true_or,
      defClauses_false_or, size_and, size_or] <;>
      refine (Finset.card_insert_le _ _).trans ?_ <;>
      try refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
    all_goals have := h true; have := h false; omega

/-- Unfold the full transformation into its root assertion and both definition polarities. -/
theorem tseitin_def (φ : PropForm V) :
    φ.tseitin = insert {(φ, true)} (φ.defClauses true ∪ φ.defClauses false) := (rfl)

/-- A name at its defining polarity agrees with evaluation on the original variables. -/
theorem eval_eq_of_models_defClauses (σ : PropForm V → Bool) (b : Bool) (φ : PropForm V)
    (h : Models σ (φ.defClauses b)) (hσ : σ φ = b) : φ.eval (σ ∘ var) = b := by
  induction φ generalizing b with
  | var v => simpa only [eval_var, Function.comp_apply] using hσ
  | tru => cases b <;> simp_all [defClauses]
  | fls => cases b <;> simp_all [defClauses]
  | neg φ ih =>
    cases b
    · have hc : σ φ = true ∧ Models σ (φ.defClauses true) := by
        simpa [defClauses, hσ] using h
      rw [eval_neg, ih true hc.2 hc.1]; rfl
    · have hc : σ φ = false ∧ Models σ (φ.defClauses false) := by
        simpa [defClauses, hσ] using h
      rw [eval_neg, ih false hc.2 hc.1]; rfl
  | and φ ψ ihφ ihψ =>
    cases b
    · have hc : (σ φ = false ∨ σ ψ = false) ∧
          Models σ (φ.defClauses false) ∧ Models σ (ψ.defClauses false) := by
        simpa [defClauses, hσ] using h
      rcases hc.1 with hφ | hψ
      · rw [eval_and, ihφ false hc.2.1 hφ]; rfl
      · rw [eval_and, ihψ false hc.2.2 hψ]; simp
    · have hc : σ φ = true ∧ σ ψ = true ∧
          Models σ (φ.defClauses true) ∧ Models σ (ψ.defClauses true) := by
        simpa [defClauses, hσ, and_assoc] using h
      rw [eval_and, ihφ true hc.2.2.1 hc.1, ihψ true hc.2.2.2 hc.2.1]; rfl
  | or φ ψ ihφ ihψ =>
    cases b
    · have hc : σ φ = false ∧ σ ψ = false ∧
          Models σ (φ.defClauses false) ∧ Models σ (ψ.defClauses false) := by
        simpa [defClauses, hσ, and_assoc] using h
      rw [eval_or, ihφ false hc.2.2.1 hc.1, ihψ false hc.2.2.2 hc.2.1]; rfl
    · have hc : (σ φ = true ∨ σ ψ = true) ∧
          Models σ (φ.defClauses true) ∧ Models σ (ψ.defClauses true) := by
        simpa [defClauses, hσ] using h
      rcases hc.1 with hφ | hψ
      · rw [eval_or, ihφ true hc.2.1 hφ]; rfl
      · rw [eval_or, ihψ true hc.2.2 hψ]; simp

/-- The two polarities of negation enforce the root equation and both child polarities. -/
private theorem models_defClauses_both_neg_iff (σ : PropForm V → Bool) (φ : PropForm V) :
    Models σ ((neg φ).defClauses true ∪ (neg φ).defClauses false) ↔
      σ (neg φ) = !σ φ ∧ Models σ (φ.defClauses true ∪ φ.defClauses false) := by
  cases hroot : σ (neg φ) <;> cases hφ : σ φ <;>
    simp [defClauses, hroot, hφ, and_comm]

/-- The two polarities of conjunction enforce its equation and both child definitions. -/
private theorem models_defClauses_both_and_iff (σ : PropForm V → Bool) (φ ψ : PropForm V) :
    Models σ ((and φ ψ).defClauses true ∪ (and φ ψ).defClauses false) ↔
      σ (and φ ψ) = (σ φ && σ ψ) ∧
        Models σ (φ.defClauses true ∪ φ.defClauses false) ∧
        Models σ (ψ.defClauses true ∪ ψ.defClauses false) := by
  cases hroot : σ (and φ ψ) <;> cases hφ : σ φ <;> cases hψ : σ ψ <;>
    simp [defClauses, hroot, hφ, hψ, and_assoc, and_left_comm, and_comm]

/-- The two polarities of disjunction enforce its equation and both child definitions. -/
private theorem models_defClauses_both_or_iff (σ : PropForm V → Bool) (φ ψ : PropForm V) :
    Models σ ((or φ ψ).defClauses true ∪ (or φ ψ).defClauses false) ↔
      σ (or φ ψ) = (σ φ || σ ψ) ∧
        Models σ (φ.defClauses true ∪ φ.defClauses false) ∧
        Models σ (ψ.defClauses true ∪ ψ.defClauses false) := by
  cases hroot : σ (or φ ψ) <;> cases hφ : σ φ <;> cases hψ : σ ψ <;>
    simp [defClauses, hroot, hφ, hψ, and_assoc, and_left_comm, and_comm]

/-- Both polarities express precisely evaluation on every named subformula. -/
theorem models_defClauses_both_iff (σ : PropForm V → Bool) (φ : PropForm V) :
    Models σ (φ.defClauses true ∪ φ.defClauses false) ↔
      ∀ ψ ∈ φ.subformulas, σ ψ = ψ.eval (σ ∘ var) := by
  induction φ with
  | var v => simp [defClauses, Function.comp_def]
  | tru => simp [defClauses]
  | fls => simp [defClauses]
  | neg φ ih =>
    rw [models_defClauses_both_neg_iff, ih]
    simp only [subformulas_neg, Finset.forall_mem_insert, eval_neg]
    apply and_congr_left
    intro h
    rw [h φ (mem_subformulas_self φ)]
  | and φ ψ ihφ ihψ =>
    rw [models_defClauses_both_and_iff, ihφ, ihψ]
    simp only [subformulas_and, Finset.forall_mem_insert, Finset.forall_mem_union, eval_and]
    apply and_congr_left
    rintro ⟨hφ, hψ⟩
    rw [hφ φ (mem_subformulas_self φ), hψ ψ (mem_subformulas_self ψ)]
  | or φ ψ ihφ ihψ =>
    rw [models_defClauses_both_or_iff, ihφ, ihψ]
    simp only [subformulas_or, Finset.forall_mem_insert, Finset.forall_mem_union, eval_or]
    apply and_congr_left
    rintro ⟨hφ, hψ⟩
    rw [hφ φ (mem_subformulas_self φ), hψ ψ (mem_subformulas_self ψ)]

/-- A Tseitin model agrees with evaluation on the subformulas and makes the root true. -/
@[simp]
theorem models_tseitin_iff (σ : PropForm V → Bool) (φ : PropForm V) :
    Models σ φ.tseitin ↔
      (∀ ψ ∈ φ.subformulas, σ ψ = ψ.eval (σ ∘ var)) ∧ φ.eval (σ ∘ var) = true := by
  have hmem : Models σ φ.tseitin ↔
      σ φ = true ∧ ∀ ψ ∈ φ.subformulas, σ ψ = ψ.eval (σ ∘ var) := by
    simp only [tseitin, Finset.coe_insert, models_insert, satisfies_singleton, Finset.coe_union]
    exact and_congr_right fun _ ↦ models_defClauses_both_iff σ φ
  rw [hmem]
  constructor
  · rintro ⟨hφ, h⟩
    exact ⟨h, (h φ (mem_subformulas_self φ)).symm.trans hφ⟩
  · rintro ⟨h, hφ⟩
    exact ⟨(h φ (mem_subformulas_self φ)).trans hφ, h⟩

/-- Evaluation gives a model of the definitional clauses at either polarity. -/
theorem models_defClauses_eval (τ : V → Bool) (b : Bool) (φ : PropForm V) :
    Models (fun ψ : PropForm V ↦ ψ.eval τ) (φ.defClauses b) := by
  have h := (models_defClauses_both_iff (fun ψ : PropForm V ↦ ψ.eval τ) φ).mpr
    (by intro ψ _; simp [Function.comp_def])
  have hboth : Models (fun ψ : PropForm V ↦ ψ.eval τ) (φ.defClauses true) ∧
      Models (fun ψ : PropForm V ↦ ψ.eval τ) (φ.defClauses false) := by
    simpa only [Finset.coe_union, models_union] using h
  cases b
  · exact hboth.2
  · exact hboth.1

/-- A true formula has its evaluation assignment as a model of the full transformation. -/
theorem models_tseitin_eval (τ : V → Bool) (φ : PropForm V) (hφ : φ.eval τ = true) :
    Models (fun ψ : PropForm V ↦ ψ.eval τ) (φ.tseitin) := by
  apply (models_tseitin_iff _ φ).mpr
  constructor
  · intro ψ _
    simp [Function.comp_def]
  · simpa [Function.comp_def] using hφ

/-- A true assignment extends to a Tseitin model, and every such model reflects truth. -/
theorem eval_eq_true_iff_exists_models_tseitin (τ : V → Bool) (φ : PropForm V) :
    φ.eval τ = true ↔ ∃ σ, Models σ φ.tseitin ∧ σ ∘ var = τ := by
  constructor
  · intro hφ
    refine ⟨fun ψ ↦ ψ.eval τ, models_tseitin_eval τ φ hφ, ?_⟩
    funext v
    simp
  · rintro ⟨σ, hσ, hτ⟩
    simpa only [hτ] using ((models_tseitin_iff σ φ).mp hσ).2

/-- The definitional transformation preserves satisfiability. -/
@[simp]
theorem satisfiable_tseitin_iff (φ : PropForm V) :
    TauCeti.Propositional.Satisfiable (φ.tseitin : Set (Clause (PropForm V))) ↔
      φ.Satisfiable := by
  simp only [TauCeti.Propositional.satisfiable_iff, PropForm.satisfiable_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ ∘ var, ((models_tseitin_iff σ φ).mp hσ).2⟩
  · rintro ⟨τ, hφ⟩
    exact ⟨fun ψ ↦ ψ.eval τ, models_tseitin_eval τ φ hφ⟩

/-- Two Tseitin models agreeing on the root's original variables agree on its subformulas. -/
theorem eqOn_subformulas_of_models_tseitin (φ : PropForm V) (σ σ' : PropForm V → Bool)
    (hσ : Models σ φ.tseitin) (hσ' : Models σ' φ.tseitin)
    (hvar : ∀ v ∈ φ.vars, σ (var v) = σ' (var v)) :
    Set.EqOn σ σ' (φ.subformulas : Set (PropForm V)) := by
  intro ψ hψ
  calc
    σ ψ = ψ.eval (σ ∘ var) := ((models_tseitin_iff σ φ).mp hσ).1 ψ hψ
    _ = ψ.eval (σ' ∘ var) := by
      apply eval_congr
      intro v hv
      exact hvar v ((var_mem_subformulas_iff (φ := φ) v).mp
        (subformulas_subset_of_mem hψ ((var_mem_subformulas_iff (φ := ψ) v).mpr hv)))
    _ = σ' ψ := (((models_tseitin_iff σ' φ).mp hσ').1 ψ hψ).symm

/-! ### Size and shape of the clauses -/

/-- Both polarities together use at most three defining clauses per connective or constant. -/
theorem card_defClauses_add_card_defClauses_le (φ : PropForm V) :
    (φ.defClauses true).card + (φ.defClauses false).card ≤ 3 * φ.size := by
  induction φ with
  | var => simp
  | tru | fls => simp
  | neg φ ih =>
    rw [defClauses_true_neg, defClauses_false_neg, size_neg]
    refine (Nat.add_le_add (Finset.card_insert_le _ _) (Finset.card_insert_le _ _)).trans ?_
    omega
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    simp only [defClauses_true_and, defClauses_false_and, defClauses_true_or,
      defClauses_false_or, size_and, size_or]
    grind only [Finset.card_insert_le, Finset.card_union_le]

/-- The Tseitin encoding uses at most three clauses per connective or constant
and one root assertion. -/
theorem card_tseitin_le (φ : PropForm V) : φ.tseitin.card ≤ 3 * φ.size + 1 := by
  rw [tseitin_def]
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_union_le _ _).trans (card_defClauses_add_card_defClauses_le φ)) 1)

variable {φ : PropForm V} {C : Clause (PropForm V)} {b : Bool}

private theorem defClauses_shape (φ : PropForm V) (b : Bool) :
    ∀ C ∈ φ.defClauses b, C.card ≤ 3 ∧ ¬C.IsTautology := by
  have hpair {l k : Std.Internal.Sat.Literal (PropForm V)} :
      ({l, k} : Clause (PropForm V)).card ≤ 3 := Finset.card_le_two.trans (by decide)
  induction φ generalizing b with
  | var => simp
  | tru | fls => cases b <;> simp [Clause.isTautology_iff, Std.Internal.Sat.Literal.negate_mk]
  | neg φ ih =>
    cases b <;> simp only [defClauses_true_neg, defClauses_false_neg, Finset.forall_mem_insert,
      hpair, true_and]
    all_goals exact ⟨by simp [Clause.isTautology_iff, Std.Internal.Sat.Literal.negate_mk], ih _⟩
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    cases b <;> simp only [defClauses_true_and, defClauses_false_and, defClauses_true_or,
      defClauses_false_or, Finset.forall_mem_insert, Finset.forall_mem_union,
      hpair, Finset.card_le_three, true_and]
    all_goals simp_all [Clause.isTautology_iff, Std.Internal.Sat.Literal.negate_mk]

/-- Every defining clause has at most three literals. -/
theorem card_le_three_of_mem_defClauses (hC : C ∈ φ.defClauses b) : C.card ≤ 3 :=
  (defClauses_shape φ b C hC).1

/-- No defining clause contains complementary literals. -/
theorem not_isTautology_of_mem_defClauses (hC : C ∈ φ.defClauses b) : ¬C.IsTautology :=
  (defClauses_shape φ b C hC).2

/-- No clause in the full Tseitin transformation is tautological. -/
theorem not_isTautology_of_mem_tseitin (hC : C ∈ φ.tseitin) : ¬C.IsTautology := by
  rw [tseitin_def, Finset.mem_insert, Finset.mem_union] at hC
  rcases hC with rfl | h | h
  · simp [Clause.isTautology_iff, Std.Internal.Sat.Literal.negate_mk]
  · exact not_isTautology_of_mem_defClauses h
  · exact not_isTautology_of_mem_defClauses h

/-- Each Tseitin clause has width at most three. -/
theorem card_le_three_of_mem_tseitin (hC : C ∈ φ.tseitin) : C.card ≤ 3 := by
  rw [tseitin_def, Finset.mem_insert, Finset.mem_union] at hC
  rcases hC with rfl | h | h
  · simp
  · exact card_le_three_of_mem_defClauses h
  · exact card_le_three_of_mem_defClauses h

/-- Only subformulas occur as variables of the defining clauses. -/
theorem vars_defClauses_subset_subformulas (φ : PropForm V) (b : Bool) :
    (φ.defClauses b).vars ⊆ φ.subformulas := by
  induction φ generalizing b with
  | var => simp
  | tru | fls => cases b <;> simp
  | neg φ ih =>
    have h (c : Bool) : (φ.defClauses c).vars ⊆ insert (neg φ) φ.subformulas :=
      (ih c).trans (Finset.subset_insert ..)
    cases b <;> simp [Finset.insert_subset_iff, mem_subformulas_self, h]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    have h (χ : PropForm V) (c : Bool) :
        (φ.defClauses c).vars ∪ (ψ.defClauses c).vars ⊆
          insert χ (φ.subformulas ∪ ψ.subformulas) :=
      (Finset.union_subset_union (ihφ c) (ihψ c)).trans (Finset.subset_insert ..)
    cases b <;> simp [Finset.insert_subset_iff, mem_subformulas_self, h]

/-- Every name used by the full Tseitin encoding is a subformula. -/
theorem vars_tseitin_subset_subformulas (φ : PropForm V) : φ.tseitin.vars ⊆ φ.subformulas := by
  simp [tseitin_def, Finset.insert_subset_iff, Finset.union_subset_iff, mem_subformulas_self,
    vars_defClauses_subset_subformulas]

end TauCeti.Propositional.PropForm
