/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Sups
public import Mathlib.Data.Finset.Union
public import TauCeti.Data.Bool.Lattice

/-!
# Clauses, models and entailment

This file sets up the semantics of clausal propositional logic over an arbitrary type `V` of
variables. A literal is an element of `TauCeti.Propositional.Literal V`, the product `V × Bool`,
in which `(v, true)` is the positive and `(v, false)` the negative literal of `v`; its negation is
`TauCeti.Propositional.Literal.negate`. A clause is a finite set of literals and a formula in
conjunctive normal form is a finite set of clauses, while a clause set is an arbitrary, possibly
infinite, set of clauses. An assignment `τ : V → Bool` makes the literal `l` true when
`τ l.1 = l.2`.

Clause sets are the standard input format for satisfiability procedures such as resolution and
unit propagation. No hypothesis is placed on `V` for the semantic notions; decidable equality is
assumed only where clauses are built (`cnfOfLists`, `Clause.vars`, `CNF.vars`, `Clause.relabel`).

The literal type and its negation follow the literal API of the SAT library of Lean core, which
Tau Ceti does not depend on: there too a literal is a variable paired with a polarity, and
negation flips the polarity.

## Main definitions

* `TauCeti.Propositional.Literal V`, `TauCeti.Propositional.Literal.negate`: literals and their
  negation.
* `TauCeti.Propositional.Clause V`, `TauCeti.Propositional.CNF V`: clauses and formulas in
  conjunctive normal form.
* `TauCeti.Propositional.CNF.occurrences F` records each literal together with its clause in `F`.
* `TauCeti.Propositional.Satisfies τ C`: some literal of `C` is true under `τ`.
* `TauCeti.Propositional.Models τ S`: `τ` satisfies every clause of the clause set `S`.
* `TauCeti.Propositional.Satisfiable S`: `S` has a model.
* `TauCeti.Propositional.infModels S`: the pointwise infimum of all models of `S`.
* `TauCeti.Propositional.Entails S C`: every model of `S` satisfies `C`.
* `TauCeti.Propositional.Clause.IsTautology C`: `C` contains a literal and its negation.
* `TauCeti.Propositional.Clause.vars`, `TauCeti.Propositional.CNF.vars`: the variables occurring
  in a clause and in a formula.
* `TauCeti.Propositional.Clause.relabel f C`: the clause obtained by renaming the variables of `C`
  along `f`.

## Main results

* `TauCeti.Propositional.not_satisfies_empty`, `TauCeti.Propositional.models_empty`,
  `TauCeti.Propositional.not_satisfiable_of_empty_mem`: the empty clause is satisfied by no
  assignment, the empty clause set by every assignment, and a clause set containing the empty
  clause is unsatisfiable.
* `TauCeti.Propositional.exists_clause_forall_satisfies_iff_ne`: over finitely many variables,
  a single clause can exclude exactly one specified assignment.
* `TauCeti.Propositional.Clause.isTautology_iff_forall_satisfies`: a clause is tautological
  exactly when every assignment satisfies it.
* `TauCeti.Propositional.satisfies_congr`, `TauCeti.Propositional.models_congr`: satisfaction of a
  clause and of a formula depends only on the values of the assignment at their variables.
* `TauCeti.Propositional.eq_of_mem_vars_of_not_satisfies`: two assignments that falsify a clause
  agree at its variables.
* `TauCeti.Propositional.infModels_eq_true_iff` and
  `TauCeti.Propositional.infModels_eq_false_iff`: the pointwise infimum of all models is
  characterized at each variable by the models that make it true or false.
* `TauCeti.Propositional.infModels_le`, `TauCeti.Propositional.le_infModels_iff`: the infimum of
  all models lies below every model and is the greatest such lower bound.
* `TauCeti.Propositional.Models.mono`, `TauCeti.Propositional.Satisfiable.mono`,
  `TauCeti.Propositional.Entails.mono_left`: models and satisfiability are antitone and
  entailment is monotone in the clause set.
* `TauCeti.Propositional.entails_of_mem_of_subset`, `TauCeti.Propositional.Entails.trans`: a clause
  with a subset in `S` is entailed by `S`, and entailment is transitive.
* `TauCeti.Propositional.entails_iff_not_satisfiable_union`: `S` entails `C` exactly when `S`
  together with the unit clauses of the negations of the literals of `C` is unsatisfiable;
  `TauCeti.Propositional.not_satisfiable_iff_entails_empty` is the case `C = ∅`.
* `TauCeti.Propositional.models_image_relabel`: `τ` is a model of the relabelled clause set
  exactly when `τ ∘ f` is a model of the original one.
-/

public section

namespace TauCeti.Propositional

/-- A **literal** over the variables `V`: the pair `(v, b)` is the positive literal of `v` when
`b = true` and the negative literal of `v` when `b = false`. This is the literal type of the SAT
library of Lean core, restated here. -/
abbrev Literal (V : Type*) : Type _ := V × Bool

namespace Literal

variable {V : Type*}

/-- The **negation** of a literal flips its polarity. -/
@[expose, grind =]
def negate (l : Literal V) : Literal V := (l.1, !l.2)

@[simp]
theorem negate_fst (l : Literal V) : l.negate.1 = l.1 := rfl

@[simp]
theorem negate_snd (l : Literal V) : l.negate.2 = !l.2 := rfl

@[simp]
theorem negate_mk (v : V) (b : Bool) : Literal.negate (v, b) = (v, !b) := rfl

@[simp]
theorem negate_negate (l : Literal V) : l.negate.negate = l := by
  simp [negate]

end Literal

open scoped SetFamily

/-- A **clause** over the variables `V` is a finite set of literals. -/
abbrev Clause (V : Type*) : Type _ := Finset (Literal V)

/-- A **formula in conjunctive normal form** over the variables `V` is a finite set of clauses.
It is used as a clause set through the coercion of `Finset` to `Set`. -/
abbrev CNF (V : Type*) : Type _ := Finset (Clause V)

variable {V W : Type*}

/-- The pairs of a clause of `F` and a literal belonging to that clause. -/
def CNF.occurrences (F : CNF V) : Finset (Clause V × Literal V) :=
  (F.sigma fun C ↦ C).map (Equiv.sigmaEquivProd _ _).toEmbedding

/-- An occurrence records a clause in the formula and a literal in that clause. -/
@[simp, grind =]
theorem CNF.mem_occurrences {F : CNF V} {p : Clause V × Literal V} :
    p ∈ F.occurrences ↔ p.1 ∈ F ∧ p.2 ∈ p.1 := by
  simp only [occurrences, Finset.mem_map_equiv, Equiv.sigmaEquivProd_symm_apply, Finset.mem_sigma]

/-- The number of literal occurrences is the sum of the clause sizes. -/
@[simp]
theorem CNF.card_occurrences (F : CNF V) :
    F.occurrences.card = ∑ C ∈ F, C.card := by
  simp [occurrences]

/-- The finite-set formula given by a list of lists of literals. -/
def cnfOfLists [DecidableEq V] (F : List (List (Literal V))) : CNF V :=
  (F.map List.toFinset).toFinset

@[simp]
theorem cnfOfLists_nil [DecidableEq V] : cnfOfLists (V := V) [] = ∅ := by
  simp [cnfOfLists]

@[simp]
theorem cnfOfLists_cons [DecidableEq V] (C : List (Literal V)) (F : List (List (Literal V))) :
    cnfOfLists (C :: F) = insert C.toFinset (cnfOfLists F) := by
  simp [cnfOfLists]

/-- Appending two presentations takes the union of their clause sets. -/
@[simp]
theorem cnfOfLists_append [DecidableEq V] (F G : List (List (Literal V))) :
    cnfOfLists (F ++ G) = cnfOfLists F ∪ cnfOfLists G := by
  simp [cnfOfLists]

/-- A clause belongs to a presentation exactly when one of its lists presents that clause. -/
@[simp]
theorem mem_cnfOfLists_iff [DecidableEq V] {F : List (List (Literal V))} {D : Clause V} :
    D ∈ cnfOfLists F ↔ ∃ C ∈ F, C.toFinset = D := by
  simp [cnfOfLists]

/-- Every finite CNF admits a list presentation. -/
theorem cnfOfLists_surjective [DecidableEq V] : Function.Surjective (cnfOfLists (V := V)) := by
  intro F
  refine ⟨F.toList.map Finset.toList, ?_⟩
  ext D
  simp

/-- The assignment `τ` **satisfies** the clause `C` when some literal `l` of `C` is true under
`τ`, that is `τ l.1 = l.2`. -/
def Satisfies (τ : V → Bool) (C : Clause V) : Prop := ∃ l ∈ C, τ l.1 = l.2

/-- The assignment `τ` is a **model** of the clause set `S` when it satisfies every clause of
`S`. -/
def Models (τ : V → Bool) (S : Set (Clause V)) : Prop := ∀ C ∈ S, Satisfies τ C

/-- A clause set is **satisfiable** when it has a model. -/
def Satisfiable (S : Set (Clause V)) : Prop := ∃ τ, Models τ S

/-- The clause set `S` **entails** the clause `C` when every model of `S` satisfies `C`. -/
def Entails (S : Set (Clause V)) (C : Clause V) : Prop := ∀ τ, Models τ S → Satisfies τ C

/-- A clause is **tautological** when it contains a literal together with its negation. -/
def Clause.IsTautology (C : Clause V) : Prop := ∃ l ∈ C, l.negate ∈ C

/-- The **variables** of a clause: the variables of its literals. -/
def Clause.vars [DecidableEq V] (C : Clause V) : Finset V := C.image Prod.fst

/-- The **variables** of a formula in conjunctive normal form: the union of the variables of its
clauses. -/
def CNF.vars [DecidableEq V] (F : CNF V) : Finset V := F.biUnion Clause.vars

/-- The **relabelling** of a clause along `f : V → W`: each literal `(v, b)` becomes
`(f v, b)`. -/
def Clause.relabel [DecidableEq W] (f : V → W) (C : Clause V) : Clause W :=
  C.image (Prod.map f id)

variable {τ τ' : V → Bool} {S T : Set (Clause V)} {C D : Clause V} {l : Literal V}

/-! ### Satisfaction of a clause -/

theorem satisfies_iff : Satisfies τ C ↔ ∃ l ∈ C, τ l.1 = l.2 := Iff.rfl

instance : Decidable (Satisfies τ C) :=
  inferInstanceAs (Decidable (∃ l ∈ C, τ l.1 = l.2))

theorem satisfies_of_mem (hl : l ∈ C) (h : τ l.1 = l.2) : Satisfies τ C := ⟨l, hl, h⟩

/-- An assignment makes the negation of `l` true exactly when it makes `l` false. -/
theorem apply_negate_fst_eq_negate_snd_iff : τ l.negate.1 = l.negate.2 ↔ τ l.1 ≠ l.2 := by
  rw [Literal.negate_fst, Literal.negate_snd, Bool.eq_not_iff]

/-- If a set of literals contains no complementary pair, there is an assignment that
makes every literal in the set true. -/
theorem exists_assignment_of_negate_notMem {L : Set (Literal V)}
    (hL : ∀ l ∈ L, l.negate ∉ L) :
    ∃ τ : V → Bool, ∀ l ∈ L, τ l.1 = l.2 := by
  classical
  refine ⟨fun v ↦ decide ((v, true) ∈ L), ?_⟩
  rintro ⟨v, _ | _⟩ hl
  · simpa using hL _ hl
  · simpa using hl

/-- The empty clause is satisfied by no assignment. -/
@[simp]
theorem not_satisfies_empty : ¬Satisfies τ ∅ := by
  simp [satisfies_iff]

@[simp]
theorem satisfies_singleton : Satisfies τ {l} ↔ τ l.1 = l.2 := by
  simp [satisfies_iff]

@[simp]
theorem satisfies_insert [DecidableEq V] :
    Satisfies τ (insert l C) ↔ τ l.1 = l.2 ∨ Satisfies τ C := by
  simp [satisfies_iff]

@[simp]
theorem satisfies_union [DecidableEq V] :
    Satisfies τ (C ∪ D) ↔ Satisfies τ C ∨ Satisfies τ D := by
  simp only [satisfies_iff, Finset.mem_union, or_and_right, exists_or]

/-- Satisfaction is monotone in the clause: a clause containing a satisfied clause is
satisfied. -/
theorem Satisfies.mono (h : Satisfies τ C) (hCD : C ⊆ D) : Satisfies τ D :=
  let ⟨l, hl, hτ⟩ := h
  ⟨l, hCD hl, hτ⟩

/-- Over finitely many variables a single clause can exclude exactly one specified
assignment. For an empty variable type this is the empty clause. -/
theorem exists_clause_forall_satisfies_iff_ne [Finite V] (τ : V → Bool) :
    ∃ D : Clause V, ∀ σ, Satisfies σ D ↔ σ ≠ τ := by
  -- Take all literals false under τ.
  obtain ⟨D, hD⟩ := (Set.finite_range fun v ↦ (v, !τ v)).exists_finset
  refine ⟨D, fun σ ↦ ?_⟩
  rw [Function.ne_iff]
  constructor
  · intro h
    obtain ⟨l, hl, ht⟩ := satisfies_iff.mp h
    obtain ⟨v, rfl⟩ := Set.mem_range.mp ((hD l).mp hl)
    exact ⟨v, Bool.eq_not_iff.mp ht⟩
  · rintro ⟨v, hv⟩
    exact satisfies_of_mem ((hD _).mpr (Set.mem_range_self v)) (Bool.eq_not_iff.mpr hv)

/-! ### Tautologies -/

namespace Clause

theorem isTautology_iff : C.IsTautology ↔ ∃ l ∈ C, l.negate ∈ C := Iff.rfl

instance [DecidableEq V] : DecidablePred (IsTautology (V := V)) := fun C ↦
  inferInstanceAs (Decidable (∃ l ∈ C, l.negate ∈ C))

@[simp]
theorem not_isTautology_empty : ¬(∅ : Clause V).IsTautology := by
  simp [isTautology_iff]

theorem IsTautology.mono (h : C.IsTautology) (hCD : C ⊆ D) : D.IsTautology :=
  let ⟨l, hl, hn⟩ := h
  ⟨l, hCD hl, hCD hn⟩

/-- A tautological clause is satisfied by every assignment. -/
theorem IsTautology.satisfies (h : C.IsTautology) (τ : V → Bool) : Satisfies τ C := by
  obtain ⟨l, hl, hn⟩ := h
  by_cases hτ : τ l.1 = l.2
  · exact satisfies_of_mem hl hτ
  · exact satisfies_of_mem hn (Bool.eq_not_of_ne hτ)

/-- A clause is tautological exactly when every assignment satisfies it. -/
theorem isTautology_iff_forall_satisfies : C.IsTautology ↔ ∀ τ : V → Bool, Satisfies τ C := by
  classical
  refine ⟨fun h τ ↦ h.satisfies τ, fun h ↦ ?_⟩
  -- If `C` is not tautological, `v ↦ decide ((v, false) ∈ C)` makes every literal of `C` false.
  obtain ⟨⟨v, b⟩, hl, hτ⟩ := h fun v ↦ decide ((v, false) ∈ C)
  refine ⟨(v, b), hl, ?_⟩
  cases b <;> simp_all

end Clause

/-! ### Variables -/

namespace Clause

variable [DecidableEq V]

@[simp]
theorem mem_vars {v : V} : v ∈ C.vars ↔ ∃ b, (v, b) ∈ C := by
  simp [vars]

theorem mem_vars_of_mem (hl : l ∈ C) : l.1 ∈ C.vars :=
  mem_vars.2 ⟨l.2, hl⟩

@[simp]
theorem vars_empty : (∅ : Clause V).vars = ∅ := by
  simp [vars]

@[simp]
theorem vars_singleton : ({l} : Clause V).vars = {l.1} := by
  simp [vars]

@[simp]
theorem vars_insert : (insert l C).vars = insert l.1 C.vars := by
  simp [vars]

@[simp]
theorem vars_union : (C ∪ D).vars = C.vars ∪ D.vars := by
  simp [vars, Finset.image_union]

theorem vars_mono (h : C ⊆ D) : C.vars ⊆ D.vars :=
  Finset.image_subset_image h

/-- The variable of `l` still occurs in `C` after erasing `l` exactly when `C` contains the
negation of `l`. -/
theorem fst_mem_vars_erase_iff : l.1 ∈ vars (C.erase l) ↔ l.negate ∈ C := by
  obtain ⟨v, b⟩ := l
  simp only [mem_vars, Finset.mem_erase, Literal.negate_mk]
  constructor
  · rintro ⟨c, hcb, hc⟩
    cases b <;> cases c <;> simp_all
  · exact fun h ↦ ⟨!b, by simp, h⟩

end Clause

namespace CNF

variable [DecidableEq V] {F G : CNF V} {v : V}

@[simp]
theorem mem_vars : v ∈ F.vars ↔ ∃ C ∈ F, v ∈ C.vars := by
  simp [vars]

@[simp]
theorem vars_empty : (∅ : CNF V).vars = ∅ := by
  simp [vars]

@[simp]
theorem vars_singleton : ({C} : CNF V).vars = C.vars := by
  simp [vars]

@[simp]
theorem vars_insert : (insert C F).vars = C.vars ∪ F.vars := by
  simp [vars, Finset.biUnion_insert]

@[simp]
theorem vars_union : (F ∪ G).vars = F.vars ∪ G.vars := by
  simp [vars, Finset.union_biUnion]

theorem vars_mono (h : F ⊆ G) : F.vars ⊆ G.vars :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- The variables of a clause of a formula are variables of the formula. -/
theorem subset_vars_of_mem (h : C ∈ F) : C.vars ⊆ F.vars :=
  Finset.subset_biUnion_of_mem _ h

end CNF

/-- Satisfaction of a clause depends only on the values of the assignment at the variables of the
clause. -/
theorem satisfies_congr [DecidableEq V] (h : ∀ v ∈ C.vars, τ v = τ' v) :
    Satisfies τ C ↔ Satisfies τ' C :=
  exists_congr fun l ↦ and_congr_right fun hl ↦ by rw [h l.1 (Clause.mem_vars_of_mem hl)]

/-- Two assignments that both falsify a clause agree at each variable of the clause. -/
theorem eq_of_mem_vars_of_not_satisfies [DecidableEq V] {v : V} (hv : v ∈ C.vars)
    (h : ¬Satisfies τ C) (h' : ¬Satisfies τ' C) : τ v = τ' v := by
  obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
  have hτ : τ v ≠ b := fun hτ ↦ h (satisfies_of_mem hb hτ)
  have hτ' : τ' v ≠ b := fun hτ' ↦ h' (satisfies_of_mem hb hτ')
  exact (Bool.eq_not_of_ne hτ).trans (Bool.eq_not_of_ne hτ').symm

/-- Changing an assignment at a variable that does not occur in a clause does not change whether
the clause is satisfied. -/
theorem satisfies_update_iff_of_notMem_vars [DecidableEq V] {v : V} {b : Bool}
    (hv : v ∉ C.vars) : Satisfies (Function.update τ v b) C ↔ Satisfies τ C :=
  satisfies_congr fun _ hw ↦ Function.update_of_ne (ne_of_mem_of_not_mem hw hv) _ _

/-- If `τ` satisfies `C` without the literal `l` and `C` does not contain the negation of `l`,
then `C` is satisfied however the value of `τ` at the variable of `l` is changed. -/
theorem satisfies_update_of_satisfies_erase [DecidableEq V] {l : Literal V} {b : Bool}
    (h : Satisfies τ (C.erase l)) (hl : l.negate ∉ C) : Satisfies (Function.update τ l.1 b) C :=
  ((satisfies_update_iff_of_notMem_vars (mt Clause.fst_mem_vars_erase_iff.1 hl)).2 h).mono
    (Finset.erase_subset _ _)

/-! ### Models -/

theorem models_iff : Models τ S ↔ ∀ C ∈ S, Satisfies τ C := Iff.rfl

theorem Models.satisfies (h : Models τ S) (hC : C ∈ S) : Satisfies τ C := h C hC

/-- Satisfaction of a list presentation is checked clause by clause and literal by literal. -/
theorem models_cnfOfLists_iff [DecidableEq V] {F : List (List (Literal V))} :
    Models τ (cnfOfLists F : Set (Clause V)) ↔ ∀ C ∈ F, ∃ l ∈ C, τ l.1 = l.2 := by
  simp [models_iff, satisfies_iff]

/-- The empty clause set is modelled by every assignment. -/
@[simp]
theorem models_empty : Models τ (∅ : Set (Clause V)) := by
  simp [models_iff]

@[simp]
theorem models_singleton : Models τ {C} ↔ Satisfies τ C := by
  simp [models_iff]

@[simp]
theorem models_insert : Models τ (insert C S) ↔ Satisfies τ C ∧ Models τ S := by
  simp [models_iff]

@[simp]
theorem models_union : Models τ (S ∪ T) ↔ Models τ S ∧ Models τ T := by
  simp only [models_iff, Set.mem_union, or_imp, forall_and]

/-- Models of distributed disjunction are exactly models of either input. -/
@[simp]
theorem models_sups_iff [DecidableEq V] (τ : V → Bool) (F G : Set (Clause V)) :
    Models τ (F ⊻ G) ↔ Models τ F ∨ Models τ G := by
  classical
  simp only [models_iff, Set.forall_sups_iff, satisfies_union]
  conv_lhs =>
    enter [C, hC]
    simp only [forall_or_left]
  simp only [forall_or_right]

/-- Models after conjunction extension are exactly the original models satisfying the
conjunction equation for the extension variable. No freshness hypothesis is needed. -/
theorem models_conjunction_extension [DecidableEq V] {x : V} {a b : Literal V} :
    Models τ (S ∪ {({(x, false), a} : Clause V), {(x, false), b},
      {(x, true), a.negate, b.negate}}) ↔
      Models τ S ∧ τ x = ((τ a.1 == a.2) && (τ b.1 == b.2)) := by
  rw [models_union]
  apply and_congr_right
  intro _
  simp only [models_insert, models_singleton, satisfies_insert, satisfies_singleton,
    Literal.negate_fst, Literal.negate_snd]
  conv_rhs => rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true_iff, beq_iff_eq, Bool.eq_not, Bool.eq_false_iff]
  grind

/-- Being a model is antitone in the clause set. -/
theorem Models.mono (h : Models τ T) (hST : S ⊆ T) : Models τ S :=
  fun _ hC ↦ h _ (hST hC)

/-- Whether an assignment is a model of a formula depends only on its values at the variables of
the formula. -/
theorem models_congr [DecidableEq V] {F : CNF V} (h : ∀ v ∈ F.vars, τ v = τ' v) :
    Models τ (F : Set (Clause V)) ↔ Models τ' (F : Set (Clause V)) :=
  forall₂_congr fun _ hC ↦ satisfies_congr fun v hv ↦
    h v (CNF.subset_vars_of_mem (Finset.mem_coe.1 hC) hv)

/-! ### Satisfiability -/

theorem satisfiable_iff : Satisfiable S ↔ ∃ τ, Models τ S := Iff.rfl

theorem Models.satisfiable (h : Models τ S) : Satisfiable S := ⟨τ, h⟩

/-- The empty clause set is satisfiable. -/
@[simp]
theorem satisfiable_empty : Satisfiable (∅ : Set (Clause V)) :=
  ⟨fun _ ↦ true, models_empty⟩

/-- Satisfiability is antitone in the clause set. -/
theorem Satisfiable.mono (h : Satisfiable T) (hST : S ⊆ T) : Satisfiable S :=
  let ⟨τ, hτ⟩ := h
  ⟨τ, hτ.mono hST⟩

/-- A clause set containing the empty clause is unsatisfiable. -/
theorem not_satisfiable_of_empty_mem (h : ∅ ∈ S) : ¬Satisfiable S :=
  fun ⟨_, hτ⟩ ↦ not_satisfies_empty (hτ.satisfies h)

/-! ### Infimum of models -/

/-- The pointwise infimum of all models of a clause set. -/
noncomputable def infModels (S : Set (Clause V)) : V → Bool :=
  sInf {τ : V → Bool | Models τ S}

/-- The infimum assignment is the ordinary infimum of the set of models. -/
theorem infModels_def : infModels S = sInf {τ : V → Bool | Models τ S} := by rfl

/-- A variable is true in the infimum exactly when it is true in every model. -/
@[simp]
theorem infModels_eq_true_iff (v : V) :
    infModels S v = true ↔ ∀ τ, Models τ S → τ v = true := by
  rw [infModels_def, Pi.sInf_apply_eq_true_iff]
  simp only [Set.mem_ofPred_eq]

/-- A variable is false in the infimum exactly when some model makes it false. -/
@[simp]
theorem infModels_eq_false_iff (v : V) :
    infModels S v = false ↔ ∃ τ, Models τ S ∧ τ v = false := by
  rw [infModels_def, Pi.sInf_apply_eq_false_iff]
  simp only [Set.mem_ofPred_eq]

/-- Every model lies above the pointwise infimum of all models. -/
theorem infModels_le (hτ : Models τ S) : infModels S ≤ τ :=
  sInf_le hτ

/-- A lower bound of all models lies below their pointwise infimum. -/
theorem le_infModels_iff {ρ : V → Bool} :
    ρ ≤ infModels S ↔ ∀ τ, Models τ S → ρ ≤ τ := by
  rw [infModels_def]
  exact le_sInf_iff

/-! ### Entailment -/

theorem entails_iff : Entails S C ↔ ∀ τ, Models τ S → Satisfies τ C := Iff.rfl

theorem Entails.satisfies (h : Entails S C) (hτ : Models τ S) : Satisfies τ C := h τ hτ

/-- Every clause of a clause set is entailed by it. -/
theorem entails_of_mem (h : C ∈ S) : Entails S C := fun _ hτ ↦ hτ.satisfies h

/-- Entailment is monotone in the clause set. -/
theorem Entails.mono_left (h : Entails S C) (hST : S ⊆ T) : Entails T C :=
  fun τ hτ ↦ h τ (hτ.mono hST)

/-- An entailed clause stays entailed when literals are added to it. -/
theorem Entails.mono_right (h : Entails S C) (hCD : C ⊆ D) : Entails S D :=
  fun τ hτ ↦ (h τ hτ).mono hCD

/-- A clause with a subset in `S` is entailed by `S`. -/
theorem entails_of_mem_of_subset (hD : D ∈ S) (hDC : D ⊆ C) : Entails S C :=
  (entails_of_mem hD).mono_right hDC

/-- A tautological clause is entailed by every clause set. -/
theorem Clause.IsTautology.entails (h : C.IsTautology) : Entails S C :=
  fun τ _ ↦ h.satisfies τ

/-- A model of `S` is a model of every clause set all of whose clauses `S` entails. -/
theorem Models.of_forall_entails (hτ : Models τ S) (h : ∀ D ∈ T, Entails S D) : Models τ T :=
  fun D hD ↦ h D hD τ hτ

/-- Entailment is transitive: if `S` entails every clause of `T` and `T` entails `C`, then `S`
entails `C`. -/
theorem Entails.trans (hC : Entails T C) (h : ∀ D ∈ T, Entails S D) : Entails S C :=
  fun τ hτ ↦ hC τ (hτ.of_forall_entails h)

/-- An assignment is a model of the unit clauses `{¬l}`, `l ∈ C`, exactly when it does not
satisfy `C`. -/
theorem models_image_singleton_negate_iff :
    Models τ ((fun l ↦ ({l.negate} : Clause V)) '' (C : Set (Literal V))) ↔ ¬Satisfies τ C := by
  simp only [models_iff, Set.forall_mem_image, satisfies_singleton, Finset.mem_coe,
    Literal.negate_fst, Literal.negate_snd]
  rw [satisfies_iff]
  push Not
  exact forall₂_congr fun _ _ ↦ Bool.eq_not

/-- Entailment as refutation: `S` entails `C` exactly when `S` together with the unit clauses
`{¬l}`, `l ∈ C`, is unsatisfiable. -/
theorem entails_iff_not_satisfiable_union :
    Entails S C ↔
      ¬Satisfiable (S ∪ (fun l ↦ ({l.negate} : Clause V)) '' (C : Set (Literal V))) := by
  simp [entails_iff, satisfiable_iff, models_image_singleton_negate_iff]

/-- A clause set is unsatisfiable exactly when it entails the empty clause. -/
theorem not_satisfiable_iff_entails_empty : ¬Satisfiable S ↔ Entails S ∅ := by
  simp [entails_iff, satisfiable_iff]

/-! ### Relabelling -/

namespace Clause

variable [DecidableEq W] {f : V → W}

/-- Relabelling maps the variable of each literal and preserves its sign. -/
theorem relabel_eq_image : C.relabel f = C.image (Prod.map f id) := (rfl)

@[simp]
theorem mem_relabel {l : Literal W} : l ∈ C.relabel f ↔ ∃ v, (v, l.2) ∈ C ∧ f v = l.1 := by
  obtain ⟨w, b⟩ := l
  simp [relabel]

@[simp]
theorem relabel_empty : (∅ : Clause V).relabel f = ∅ := by
  simp [relabel]

@[simp]
theorem relabel_singleton : ({l} : Clause V).relabel f = {(f l.1, l.2)} :=
  Finset.image_singleton _ _

@[simp]
theorem relabel_insert [DecidableEq V] :
    (insert l C).relabel f = insert (f l.1, l.2) (C.relabel f) :=
  Finset.image_insert _ _ _

@[simp]
theorem relabel_union [DecidableEq V] : (C ∪ D).relabel f = C.relabel f ∪ D.relabel f := by
  simp [relabel, Finset.image_union]

@[simp]
theorem relabel_id [DecidableEq V] : C.relabel id = C := by
  simp [relabel]

@[simp]
theorem relabel_relabel {X : Type*} [DecidableEq X] {g : W → X} :
    (C.relabel f).relabel g = C.relabel (g ∘ f) := by
  simp [relabel, Finset.image_image, Prod.map_comp_map]

@[simp]
theorem vars_relabel [DecidableEq V] : (C.relabel f).vars = C.vars.image f := by
  ext w
  simp only [mem_vars, mem_relabel, Finset.mem_image]
  grind

end Clause

/-- The relabelled clause `C.relabel f` is satisfied by `τ` exactly when `C` is satisfied by
`τ ∘ f`. -/
@[simp]
theorem satisfies_relabel [DecidableEq W] {f : V → W} {τ : W → Bool} :
    Satisfies τ (C.relabel f) ↔ Satisfies (τ ∘ f) C := by
  simp only [satisfies_iff, Clause.relabel, Finset.mem_image, exists_exists_and_eq_and,
    Prod.map_fst, Prod.map_snd, id_eq, Function.comp_apply]

/-- Relabelling: the image of `S` under the relabelling along `f` has `τ` as a model exactly when
`S` has `τ ∘ f` as a model. -/
@[simp]
theorem models_image_relabel [DecidableEq W] {f : V → W} {τ : W → Bool} :
    Models τ (Clause.relabel f '' S) ↔ Models (τ ∘ f) S := by
  simp [models_iff]

/-- Relabelling a list presentation relabels its clauses. -/
theorem cnfOfLists_map [DecidableEq V] [DecidableEq W] (f : V → W)
    (F : List (List (Literal V))) :
    (cnfOfLists (F.map fun C => C.map (Prod.map f id)) : Set (Clause W)) =
      Clause.relabel f '' (cnfOfLists F : Set (Clause V)) := by
  ext C
  simp [Clause.relabel_eq_image, Set.mem_image, List.toFinset_map]

/-- Injective relabelling preserves satisfiability, since every assignment on the original
variables extends to the new alphabet. Simplify before `Set.image_insert_eq` distributes
the image over individual clauses. -/
@[simp↓]
theorem satisfiable_image_relabel [DecidableEq W] {f : V → W} (hf : Function.Injective f) :
    Satisfiable (Clause.relabel f '' S) ↔ Satisfiable S := by
  simp only [satisfiable_iff, models_image_relabel]
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨τ ∘ f, hτ⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨Function.extend f τ (fun _ => false), ?_⟩
    rw [Function.extend_comp hf τ (fun _ => false)]
    exact hτ

/-- The list presentation of the clause for a definite Horn rule. -/
def ruleClause {V : Type*} (rule : List V × V) : List (Literal V) :=
  (rule.1.map fun v => (v, false)) ++ [(rule.2, true)]

/-- Each hypothesis appears negatively and the conclusion appears positively. -/
theorem ruleClause_def {V : Type*} (r : List V × V) :
    ruleClause r = (r.1.map fun v => (v, false)) ++ [(r.2, true)] := (rfl)

/-- The rule's clause is satisfied exactly when its hypotheses imply its conclusion. -/
theorem exists_mem_ruleClause_iff {V : Type*} (τ : V → Bool) (r : List V × V) :
    (∃ l ∈ ruleClause r, τ l.1 = l.2) ↔
      (∀ v ∈ r.1, τ v = true) → τ r.2 = true := by
  simp only [ruleClause_def, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false, exists_or_eq_imp, ↓existsAndEq, and_true]
  grind

end TauCeti.Propositional

/-!
## Satisfiability-preserving clause addition

A clause can preserve satisfiability without being entailed. Suppose a literal `l` belongs to
`C`, and `S` entails `C ∪ D.erase l.negate` for every `D ∈ S` containing `l.negate`.
A model either already satisfies `C`, or setting the pivot variable to its polarity repairs
it while preserving all original clauses. This uses the whole `C`, including its pivot.

References: M. Järvisalo, M. J. H. Heule and A. Biere, *Inprocessing Rules*, IJCAR (2012),
Proposition 1; N. Wetzler, M. J. H. Heule and W. A. Hunt Jr., *DRAT-trim: Efficient Checking
and Trimming Using Expressive Clausal Proofs*, SAT (2014), Section 2.
-/

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V] {S : Set (Clause V)} {C : Clause V}
  {l : Literal V} {τ : V → Bool}

/-- If `l ∈ C` and every clause `D` of `S` containing `l.negate` gives an entailed clause
`C ∪ D.erase l.negate`, a model of `S` either already models `insert C S` or becomes a model
of it after assigning the polarity of `l` to its variable. -/
theorem models_insert_or_models_update (hl : l ∈ C)
    (hR : ∀ D ∈ S, l.negate ∈ D → Entails S (C ∪ D.erase l.negate))
    (hτ : Models τ S) :
    Models τ (insert C S) ∨ Models (Function.update τ l.1 l.2) (insert C S) := by
  by_cases hC : Satisfies τ C
  · exact Or.inl (models_insert.mpr ⟨hC, hτ⟩)
  obtain ⟨v, b⟩ := l
  right
  refine models_insert.mpr ⟨satisfies_of_mem hl (by simp), ?_⟩
  have hlfalse : τ v ≠ b := fun h ↦ hC (satisfies_of_mem hl h)
  apply models_iff.mpr
  intro D hD
  have hs : Satisfies τ (D.erase (Literal.negate (v, b))) := by
    by_cases hn : Literal.negate (v, b) ∈ D
    · exact (satisfies_union.mp ((hR D hD hn).satisfies hτ)).resolve_left hC
    · rw [Finset.erase_eq_of_notMem hn]
      exact hτ.satisfies hD
  obtain ⟨k, hk, hτk⟩ := satisfies_iff.mp hs
  obtain ⟨hkne, hk⟩ := Finset.mem_erase.mp hk
  rw [Literal.negate_mk] at hkne
  have hkv : k.1 ≠ v := by
    intro hkv
    have hkb : k.2 = !b := by
      rw [← hτk, hkv]
      exact Bool.eq_not_of_ne hlfalse
    exact hkne (Prod.ext hkv hkb)
  exact satisfies_of_mem hk (by simpa [Function.update_apply, hkv] using hτk)

/-- If `l ∈ C` and `S` entails `C ∪ D.erase l.negate` for each `D ∈ S` containing `l.negate`,
adding `C` preserves satisfiability. This need not preserve the original models: a model may
need its pivot variable reassigned. -/
theorem satisfiable_insert_iff_of_entails_union_erase (hl : l ∈ C)
    (hR : ∀ D ∈ S, l.negate ∈ D → Entails S (C ∪ D.erase l.negate)) :
    Satisfiable (insert C S) ↔ Satisfiable S := by
  constructor
  · intro h
    exact h.mono (Set.subset_insert C S)
  · intro h
    obtain ⟨τ, hτ⟩ := satisfiable_iff.mp h
    exact (models_insert_or_models_update hl hR hτ).elim
      Models.satisfiable Models.satisfiable

end TauCeti.Propositional
