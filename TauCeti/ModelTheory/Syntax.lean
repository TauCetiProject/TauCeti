/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Syntax

/-!
# First-order syntax under relabelling, substitution and language maps

Mathlib's `FirstOrder.Language.Term.varFinsetLeft` collects the variables of a term over `α ⊕ β`
that come from the left summand `α`. This file characterizes it through the full variable set
`Term.varFinset`, and computes it after `Term.relabel` and `Term.subst`. It also records that a
language map commutes with relabelling the variables of a term, and a language map that is
injective on function symbols acts injectively on terms. Constructor equations for
`BoundedFormula.constantsVarsEquiv` describe abstraction of constants in finitary formulas, and
defining equations unfold Mathlib's `⊤`, `⊓` and `⊔` on finitary formulas.
`BoundedFormula.toFormula` commutes with negation and existential quantification,
`BoundedFormula.liftAt` distributes over the formula constructors, and the reindexing of bound
variables by `BoundedFormula.liftAt` commutes with adding a bound variable.

## Main results

* `FirstOrder.Language.Term.mem_varFinsetLeft_iff`: `a` is a left variable of `t` exactly when
  `Sum.inl a` is a variable of `t`.
* `FirstOrder.Language.Term.mem_varFinsetLeft_relabel`: the left variables of a relabelled term.
* `FirstOrder.Language.Term.mem_varFinsetLeft_subst`: the left variables of a substituted term.
* `FirstOrder.Language.Term.instIsEmpty` rules out terms when there are neither variables
  nor constants.
* `FirstOrder.Language.Term.toVar`: in a relational language every term is a variable, and
  `Term.toVar` is that variable (`FirstOrder.Language.Term.var_toVar`); it commutes with
  relabelling and substitution.
* `FirstOrder.Language.Term.exists_eq_var_of_isRelational`: in a relational language, every term
  is a variable.
* `FirstOrder.Language.Term.exists_eq_var_inr_of_isRelational`: in a relational language, a term
  over `α ⊕ β` with `α` empty is a variable `Sum.inr b`.
* `FirstOrder.Language.Term.sumElim_toVar_restrictVarLeft`: in a relational language, restricting
  a term to its left variables keeps its value under corresponding assignments.
* `FirstOrder.Language.LHom.onTerm_relabel`, `FirstOrder.Language.LHom.varFinset_onTerm` and
  `FirstOrder.Language.LHom.varFinsetLeft_onTerm`: a language map commutes with relabelling the
  variables of a term and preserves its occurring variables and left variables.
* `FirstOrder.Language.LHom.onTerm_injective`: a language map that is injective on function
  symbols acts injectively on terms; `FirstOrder.Language.LHom.Injective.onTerm_injective`
  specializes it to injective language maps.
* `FirstOrder.Language.LHom.constantsToVars_addConstants_onTerm`,
  `FirstOrder.Language.LHom.addConstants_onTerm_varsToConstants`,
  `FirstOrder.Language.Term.constantsToVars_lhomWithConstants_onTerm` and
  `FirstOrder.Language.Term.constantsToVars_lhomWithConstantsMap_onTerm` (with matching forms for
  `Term.constantsVarsEquivLeft`): constant abstraction on terms commutes with `LHom.addConstants`
  and translates `lhomWithConstants` and `lhomWithConstantsMap` into variable relabellings.
* `FirstOrder.Language.LHom.onBoundedFormula_not`, `FirstOrder.Language.LHom.onFormula_not`,
  `FirstOrder.Language.LHom.onSentence_not`, `FirstOrder.Language.LHom.id_onSentence`,
  `FirstOrder.Language.LHom.comp_onSentence`: language maps commute with negation and act
  functorially on sentences.
* `FirstOrder.Language.LHom.onFormula_equal`: a language map sends an equation of terms to the
  equation of the mapped terms.
* `FirstOrder.Language.LHom.onTheory_empty`, `FirstOrder.Language.LHom.onTheory_singleton`,
  `FirstOrder.Language.LHom.onTheory_insert`, `FirstOrder.Language.LHom.onTheory_union`,
  `FirstOrder.Language.LHom.onTheory_mono`, `FirstOrder.Language.LHom.id_onTheory`,
  `FirstOrder.Language.LHom.comp_onTheory`: set-operation and functoriality laws for
  `LHom.onTheory`.
* `FirstOrder.Language.BoundedFormula.top_def`, `FirstOrder.Language.BoundedFormula.inf_def`,
  `FirstOrder.Language.BoundedFormula.sup_def`: `⊤` is `⊥.not`, `φ ⊓ ψ` is `(φ.imp ψ.not).not`
  and `φ ⊔ ψ` is `φ.not.imp ψ`.
* `FirstOrder.Language.BoundedFormula.toFormula_not`,
  `FirstOrder.Language.BoundedFormula.toFormula_ex`: turning bound positions into free variables
  commutes with negation and existential quantification.
* `FirstOrder.Language.BoundedFormula.liftAt_falsum`,
  `FirstOrder.Language.BoundedFormula.liftAt_equal`,
  `FirstOrder.Language.BoundedFormula.liftAt_rel`,
  `FirstOrder.Language.BoundedFormula.liftAt_imp`,
  `FirstOrder.Language.BoundedFormula.liftAt_all`: `BoundedFormula.liftAt` on each constructor.
* `FirstOrder.Language.BoundedFormula.snoc_comp_liftAt_index`: the reindexing of bound variables
  by `BoundedFormula.liftAt` commutes with appending a new last bound variable, the step used
  under a quantifier when evaluating a lifted formula.
-/

public section

namespace FirstOrder

namespace Language

namespace Term

variable {L : Language} {α β γ δ : Type*}

/-- A left variable of a term over `α ⊕ β` is a variable `Sum.inl a` of the term. -/
theorem mem_varFinsetLeft_iff [DecidableEq α] [DecidableEq β] {t : L.Term (α ⊕ β)} {a : α} :
    a ∈ t.varFinsetLeft ↔ Sum.inl a ∈ t.varFinset := by
  induction t with
  | var x => cases x <;> simp
  | func f ts ih => simp [ih]

/-- The left variables of `t.relabel f` are the left values of `f` on the variables of `t`. -/
theorem mem_varFinsetLeft_relabel [DecidableEq α] [DecidableEq β] (f : α → β ⊕ γ)
    {t : L.Term α} {b : β} :
    b ∈ (t.relabel f).varFinsetLeft ↔ ∃ x ∈ t.varFinset, f x = Sum.inl b := by
  induction t with
  | var x =>
    rcases hx : f x with c | c <;> simp [hx, eq_comm]
  | func g ts ih =>
    simp only [relabel, varFinsetLeft, varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      ih]
    grind

/-- The left variables of `t.subst σ` are the left variables of `σ x` for the variables `x`
of `t`. -/
theorem mem_varFinsetLeft_subst [DecidableEq α] [DecidableEq β] (σ : α → L.Term (β ⊕ γ))
    {t : L.Term α} {b : β} :
    b ∈ (t.subst σ).varFinsetLeft ↔ ∃ x ∈ t.varFinset, b ∈ (σ x).varFinsetLeft := by
  induction t with
  | var x => simp
  | func g ts ih =>
    simp only [subst, varFinsetLeft, varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      ih]
    grind

/-- Without variables or constants there are no terms. -/
instance instIsEmpty [IsEmpty α] [IsEmpty L.Constants] : IsEmpty (L.Term α) where
  false t := by
    induction t with
    | var x => exact isEmptyElim x
    | @func n f ts ih =>
      cases n with
      | zero => exact isEmptyElim f
      | succ => exact ih 0

/-- In a relational language every term is a variable (`Term.var_toVar`): this is that
variable. -/
def toVar [L.IsRelational] : L.Term α → α
  | var a => a
  | func f _ => isEmptyElim f

@[simp]
theorem toVar_var [L.IsRelational] (a : α) : (var a : L.Term α).toVar = a :=
  (rfl)

@[simp]
theorem var_toVar [L.IsRelational] (t : L.Term α) : var t.toVar = t := by
  cases t with
  | var a => rfl
  | func f _ => exact isEmptyElim f

@[simp]
theorem toVar_relabel [L.IsRelational] (g : α → β) (t : L.Term α) :
    (t.relabel g).toVar = g t.toVar := by
  rw [← var_toVar t, relabel, toVar_var, toVar_var]

@[simp]
theorem toVar_subst [L.IsRelational] (σ : α → L.Term β) (t : L.Term α) :
    (t.subst σ).toVar = (σ t.toVar).toVar := by
  rw [← var_toVar t, subst, toVar_var]

/-- In a relational language, every term is a variable. -/
theorem exists_eq_var_of_isRelational [L.IsRelational] (t : L.Term α) : ∃ a, t = var a :=
  ⟨t.toVar, (var_toVar t).symm⟩

/-- In a relational language, a term whose left variables range over an empty type is a right
variable. -/
theorem exists_eq_var_inr_of_isRelational [L.IsRelational] [IsEmpty α] (t : L.Term (α ⊕ β)) :
    ∃ b, t = var (Sum.inr b) := by
  obtain ⟨a | b, rfl⟩ := t.exists_eq_var_of_isRelational
  exacts [isEmptyElim a, ⟨b, rfl⟩]

/-- In a relational language, restricting a term over `α ⊕ γ` to its left variables, renamed by
`f`, does not change the value it takes: an assignment `v` of the renamed variables agreeing with
`v'` through `f` gives it the value that `v'` gives the original term. -/
theorem sumElim_toVar_restrictVarLeft [L.IsRelational] [DecidableEq α]
    {t : L.Term (α ⊕ γ)} {f : t.varFinsetLeft → β} {v : β → δ} (v' : α → δ)
    (hv : ∀ a, v (f a) = v' a) (xs : γ → δ) :
    Sum.elim v xs (t.restrictVarLeft f).toVar = Sum.elim v' xs t.toVar := by
  obtain ⟨a | c, rfl⟩ := t.exists_eq_var_of_isRelational
  · exact hv ⟨a, Finset.mem_singleton_self a⟩
  · rfl

end Term

namespace LHom

variable {L : Language} {L' : Language}

/-- A language map commutes with relabelling the variables of a term. -/
@[simp]
theorem onTerm_relabel {β γ : Type*} (g : L →ᴸ L') (h : β → γ) (t : L.Term β) :
    g.onTerm (t.relabel h) = (g.onTerm t).relabel h := by
  induction t with
  | var => rfl
  | func f ts ih => simp [Term.relabel, ih]

/-- A language map preserves the variables occurring in a term; no injectivity on function
symbols is required. -/
@[simp]
theorem varFinset_onTerm {β : Type*} [DecidableEq β] (g : L →ᴸ L') (t : L.Term β) :
    (g.onTerm t).varFinset = t.varFinset := by
  induction t with
  | var => rfl
  | func f ts ih => simp [Term.varFinset, ih]

/-- A language map preserves the left variables occurring in a term over a sum type; no
injectivity on function symbols is required. -/
@[simp]
theorem varFinsetLeft_onTerm {β γ : Type*} [DecidableEq β] (g : L →ᴸ L') (t : L.Term (β ⊕ γ)) :
    (g.onTerm t).varFinsetLeft = t.varFinsetLeft := by
  induction t with
  | var x => cases x <;> rfl
  | func f ts ih => simp [Term.varFinsetLeft, ih]

/-- A language map that is injective on function symbols acts injectively on terms; terms
mention no relation symbols, so nothing is assumed about those. -/
theorem onTerm_injective {g : L →ᴸ L'}
    (hg : ∀ {n}, Function.Injective fun f : L.Functions n => g.onFunction f) {β : Type*} :
    Function.Injective (g.onTerm : L.Term β → L'.Term β) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | var a =>
    cases t₂ with
    | var b => simpa [onTerm] using h
    | func f ts => simp [onTerm] at h
  | func f ts ih =>
    cases t₂ with
    | var b => simp [onTerm] at h
    | func f' ts' =>
      simp only [onTerm, Term.func.injEq] at h
      obtain ⟨rfl, hf, hts⟩ := h
      rw [hg (eq_of_heq hf)]
      exact congrArg _ (funext fun i => ih i (congrFun (eq_of_heq hts) i))

/-- An injective language map acts injectively on terms. -/
theorem Injective.onTerm_injective {g : L →ᴸ L'} (hg : g.Injective) {β : Type*} :
    Function.Injective (g.onTerm : L.Term β → L'.Term β) :=
  LHom.onTerm_injective fun {_} => hg.onFunction

/-- Turning constants into variables commutes with extending a language map by `addConstants`. -/
@[simp]
theorem constantsToVars_addConstants_onTerm (g : L →ᴸ L') {γ α : Type*} (t : L[[γ]].Term α) :
    ((g.addConstants γ).onTerm t).constantsToVars = g.onTerm t.constantsToVars := by
  induction t with
  | var => rfl
  | @func n F ts ih =>
    cases n <;> rcases F with F | c
    · simp only [LHom.onTerm, Term.constantsToVars, ih]; simp [LHom.addConstants]
    · rfl
    · simp only [LHom.onTerm, Term.constantsToVars, ih]; simp [LHom.addConstants]
    · exact isEmptyElim c

/-- Restoring constants from variables commutes with extending a language map by `addConstants`. -/
@[simp]
theorem addConstants_onTerm_varsToConstants (g : L →ᴸ L') {γ α : Type*}
    (t : L.Term (γ ⊕ α)) :
    (g.addConstants γ).onTerm t.varsToConstants = (g.onTerm t).varsToConstants := by
  induction t with
  | var x =>
    rcases x with c | a
    · simp only [Term.varsToConstants, Constants.term, LHom.onTerm]
      congr
      exact funext fun i => i.elim0
    · rfl
  | func F ts ih =>
    simp only [LHom.onTerm, Term.varsToConstants, ih]
    simp [LHom.addConstants]

/-- Left constant abstraction on terms commutes with `LHom.addConstants`. -/
theorem constantsVarsEquivLeft_addConstants_onTerm (g : L →ᴸ L') {γ α β : Type*}
    (t : L[[γ]].Term (α ⊕ β)) :
    Term.constantsVarsEquivLeft ((g.addConstants γ).onTerm t) =
      g.onTerm (Term.constantsVarsEquivLeft t) := by
  simp only [Term.constantsVarsEquivLeft_apply, constantsToVars_addConstants_onTerm, onTerm_relabel]

/-- Inverse left constant abstraction on terms commutes with `LHom.addConstants`. -/
theorem addConstants_onTerm_constantsVarsEquivLeft_symm (g : L →ᴸ L') {γ α β : Type*}
    (t : L.Term ((γ ⊕ α) ⊕ β)) :
    (g.addConstants γ).onTerm (Term.constantsVarsEquivLeft.symm t) =
      Term.constantsVarsEquivLeft.symm (g.onTerm t) := by
  simp only [Term.constantsVarsEquivLeft_symm_apply, addConstants_onTerm_varsToConstants,
    onTerm_relabel]

section FormulasAndTheories

variable {L'' : Language} {α : Type*} {n : ℕ}

/-- A language homomorphism commutes with negation on bounded formulas. -/
theorem onBoundedFormula_not (g : L →ᴸ L') (φ : L.BoundedFormula α n) :
    g.onBoundedFormula φ.not = (g.onBoundedFormula φ).not :=
  (rfl)

/-- A language homomorphism commutes with negation on formulas. -/
@[simp]
theorem onFormula_not (g : L →ᴸ L') (φ : L.Formula α) :
    g.onFormula φ.not = (g.onFormula φ).not :=
  (rfl)

/-- A language homomorphism sends an equation of terms to the equation of the mapped terms. -/
@[simp]
theorem onFormula_equal (g : L →ᴸ L') (t₁ t₂ : L.Term α) :
    g.onFormula (t₁.equal t₂) = (g.onTerm t₁).equal (g.onTerm t₂) := by
  simp [onFormula, Term.equal, Term.bdEqual, onBoundedFormula, onTerm_relabel]

/-- A language homomorphism commutes with negation on sentences. -/
@[simp]
theorem onSentence_not (g : L →ᴸ L') (φ : L.Sentence) :
    g.onSentence φ.not = (g.onSentence φ).not :=
  (rfl)

/-- The identity language homomorphism fixes every sentence. -/
@[simp]
theorem id_onSentence (φ : L.Sentence) : (LHom.id L).onSentence φ = φ :=
  congrFun id_onBoundedFormula φ

/-- Composition of language homomorphisms acts by composition on sentences. -/
@[simp]
theorem comp_onSentence (h : L' →ᴸ L'') (g : L →ᴸ L') (φ : L.Sentence) :
    (h.comp g).onSentence φ = h.onSentence (g.onSentence φ) :=
  congrFun (comp_onBoundedFormula h g) φ

/-- Mapping the empty theory along a language homomorphism gives the empty theory. -/
@[simp]
theorem onTheory_empty (g : L →ᴸ L') : g.onTheory ∅ = ∅ :=
  Set.image_empty _

/-- Mapping a singleton theory along a language homomorphism maps its single sentence. -/
@[simp]
theorem onTheory_singleton (g : L →ᴸ L') (φ : L.Sentence) :
    g.onTheory {φ} = {g.onSentence φ} :=
  Set.image_singleton

/-- Mapping `insert φ T` along a language homomorphism inserts `g.onSentence φ` into
`g.onTheory T`. -/
@[simp]
theorem onTheory_insert (g : L →ᴸ L') (φ : L.Sentence) (T : L.Theory) :
    g.onTheory (insert φ T) = insert (g.onSentence φ) (g.onTheory T) :=
  Set.image_insert_eq

/-- Mapping a union of theories along a language homomorphism distributes over the union. -/
@[simp]
theorem onTheory_union (g : L →ᴸ L') (T₁ T₂ : L.Theory) :
    g.onTheory (T₁ ∪ T₂) = g.onTheory T₁ ∪ g.onTheory T₂ :=
  Set.image_union _ _ _

/-- `LHom.onTheory` is monotone with respect to inclusion of theories. -/
theorem onTheory_mono (g : L →ᴸ L') {T₁ T₂ : L.Theory} (h : T₁ ⊆ T₂) :
    g.onTheory T₁ ⊆ g.onTheory T₂ :=
  Set.image_mono h

/-- The identity language homomorphism acts as the identity on theories. -/
@[simp]
theorem id_onTheory (T : L.Theory) : (LHom.id L).onTheory T = T := by
  ext φ
  simp

/-- Composition of language homomorphisms acts by composition on theories. -/
theorem comp_onTheory (h : L' →ᴸ L'') (g : L →ᴸ L') (T : L.Theory) :
    (h.comp g).onTheory T = h.onTheory (g.onTheory T) := by
  ext φ
  simp [onTheory, Set.mem_image]

end FormulasAndTheories

end LHom

namespace Term

/-- Turning constants into variables on a term coming from `L` relabels its variables into the
right summand. -/
@[simp]
theorem constantsToVars_lhomWithConstants_onTerm {L : Language} {γ α : Type*} (t : L.Term α) :
    ((L.lhomWithConstants γ).onTerm t).constantsToVars = t.relabel Sum.inr := by
  induction t with
  | var => rfl
  | @func n F ts ih =>
    cases n <;> simp [LHom.onTerm, Term.constantsToVars, Term.relabel, ih]

/-- Left constant abstraction on a term coming from `L` relabels its left variables into the right
part of the left summand. -/
theorem constantsVarsEquivLeft_lhomWithConstants_onTerm {L : Language} {γ α β : Type*}
    (t : L.Term (α ⊕ β)) :
    constantsVarsEquivLeft ((L.lhomWithConstants γ).onTerm t) =
      t.relabel (Sum.map Sum.inr id) := by
  rw [constantsVarsEquivLeft_apply, constantsToVars_lhomWithConstants_onTerm, relabel_relabel]
  refine congrArg (fun h => t.relabel h) (funext fun x => ?_)
  cases x <;> rfl

/-- Turning constants into variables after mapping constants along `f` relabels the constant
summand by `f`. -/
@[simp]
theorem constantsToVars_lhomWithConstantsMap_onTerm {L : Language} {γ δ α : Type*}
    (t : L[[γ]].Term α) (f : γ → δ) :
    ((L.lhomWithConstantsMap f).onTerm t).constantsToVars =
      t.constantsToVars.relabel (Sum.map f id) := by
  induction t with
  | var => rfl
  | @func n F ts ih =>
    cases n <;> rcases F with F | c
    · simp only [LHom.onTerm, Term.constantsToVars, Term.relabel, ih]; simp [lhomWithConstantsMap]
    · rfl
    · simp only [LHom.onTerm, Term.constantsToVars, Term.relabel, ih]; simp [lhomWithConstantsMap]
    · exact isEmptyElim c

/-- Left constant abstraction after mapping constants along `f` relabels the constant summand by
`f`. -/
theorem constantsVarsEquivLeft_lhomWithConstantsMap_onTerm {L : Language} {γ δ α β : Type*}
    (t : L[[γ]].Term (α ⊕ β)) (f : γ → δ) :
    constantsVarsEquivLeft ((L.lhomWithConstantsMap f).onTerm t) =
      (constantsVarsEquivLeft t).relabel (Sum.map (Sum.map f id) id) := by
  rw [constantsVarsEquivLeft_apply, constantsVarsEquivLeft_apply,
    constantsToVars_lhomWithConstantsMap_onTerm, relabel_relabel, relabel_relabel]
  refine congrArg (fun h => t.constantsToVars.relabel h) (funext fun x => ?_)
  rcases x with c | (a | b) <;> rfl

end Term

namespace BoundedFormula

variable {L : Language} {α γ : Type*} {n : ℕ}

/-- `⊤` is the negation of `⊥`. -/
theorem top_def : (⊤ : L.BoundedFormula α n) = (⊥ : L.BoundedFormula α n).not := (rfl)

/-- The conjunction `φ ⊓ ψ` is `(φ.imp ψ.not).not`. -/
theorem inf_def (φ ψ : L.BoundedFormula α n) : φ ⊓ ψ = (φ.imp ψ.not).not := (rfl)

/-- The disjunction `φ ⊔ ψ` is `φ.not.imp ψ`. -/
theorem sup_def (φ ψ : L.BoundedFormula α n) : φ ⊔ ψ = φ.not.imp ψ := (rfl)

/-- Constant abstraction sends `⊥` to `⊥`. -/
@[simp]
theorem constantsVarsEquiv_falsum :
    constantsVarsEquiv (.falsum : L[[γ]].BoundedFormula α n) = .falsum := (rfl)

/-- Constant abstraction of an equation abstracts the constants of both sides. -/
@[simp]
theorem constantsVarsEquiv_equal (t₁ t₂ : L[[γ]].Term (α ⊕ Fin n)) :
    constantsVarsEquiv (.equal t₁ t₂ : L[[γ]].BoundedFormula α n) =
      .equal (Term.constantsVarsEquivLeft t₁) (Term.constantsVarsEquivLeft t₂) := (rfl)

/-- Constant abstraction of a relation atom keeps the relation symbol, now in `L`, and abstracts
the constants of each argument. -/
@[simp]
theorem constantsVarsEquiv_rel {l : ℕ} (R : L[[γ]].Relations l)
    (ts : Fin l → L[[γ]].Term (α ⊕ Fin n)) :
    constantsVarsEquiv (.rel R ts : L[[γ]].BoundedFormula α n) =
      .rel ((Equiv.sumEmpty _ _) R) (fun i => Term.constantsVarsEquivLeft (ts i)) := (rfl)

/-- Constant abstraction commutes with implication. -/
@[simp]
theorem constantsVarsEquiv_imp (φ ψ : L[[γ]].BoundedFormula α n) :
    constantsVarsEquiv (φ.imp ψ) =
      (constantsVarsEquiv φ).imp (constantsVarsEquiv ψ) := (rfl)

/-- Constant abstraction commutes with universal quantification. -/
@[simp]
theorem constantsVarsEquiv_all (φ : L[[γ]].BoundedFormula α (n + 1)) :
    constantsVarsEquiv φ.all = (constantsVarsEquiv φ).all := (rfl)

/-- Turning bound positions into free variables commutes with negation. -/
theorem toFormula_not (φ : L.BoundedFormula α n) : φ.not.toFormula = φ.toFormula.not := (rfl)

/-- Turning bound positions into free variables keeps the variable of an existential quantifier
bound: the opened body is relabelled exactly as for `BoundedFormula.toFormula` on `∀`. -/
theorem toFormula_ex (φ : L.BoundedFormula α (n + 1)) :
    φ.ex.toFormula =
      (relabel (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.map Sum.inr id ∘ finSumFinEquiv.symm))
        φ.toFormula).ex := by
  rw [BoundedFormula.ex, toFormula_not, toFormula, toFormula_not, relabel_not]
  rfl

/-- Shifting the bound variables of `⊥` yields `⊥`. -/
@[simp]
theorem liftAt_falsum (n' m : ℕ) :
    (falsum : L.BoundedFormula α n).liftAt n' m = falsum := (rfl)

/-- Shifting the bound variables of an equation shifts both sides. -/
@[simp]
theorem liftAt_equal (n' m : ℕ) (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂).liftAt n' m = equal (t₁.liftAt n' m) (t₂.liftAt n' m) := (rfl)

/-- Shifting the bound variables of a relation atom shifts each argument term. -/
@[simp]
theorem liftAt_rel (n' m : ℕ) {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).liftAt n' m = rel R fun i => (ts i).liftAt n' m := (rfl)

/-- Shifting the bound variables of an implication shifts both sides. -/
@[simp]
theorem liftAt_imp (n' m : ℕ) (φ ψ : L.BoundedFormula α n) :
    (φ.imp ψ).liftAt n' m = (φ.liftAt n' m).imp (ψ.liftAt n' m) := (rfl)

/-- Shifting the bound variables of a universal quantification shifts its body and casts the
bound-variable count. -/
@[simp]
theorem liftAt_all (n' m : ℕ) (φ : L.BoundedFormula α (n + 1)) :
    φ.all.liftAt n' m = ((φ.liftAt n' m).castLE (Nat.add_right_comm n 1 n').le).all := (rfl)

/-- The reindexing of bound variables done by `BoundedFormula.liftAt n' m` under a quantifier:
when `m ≤ k`, extending an assignment of the `k + n'` lifted bound variables by a value `x` for
the new last variable and then reading it through the reindexing of `k + 1` variables agrees
with reading it through the reindexing of `k` variables and then appending `x`. -/
theorem snoc_comp_liftAt_index {X : Type*} {k n' m : ℕ} (hmk : m ≤ k) (xs : Fin (k + n') → X)
    (x : X) :
    (Fin.snoc (α := fun _ ↦ X) xs x ∘ Fin.cast (Nat.add_right_comm k 1 n')) ∘
        (fun i : Fin (k + 1) ↦ if ↑i < m then Fin.castAdd n' i else Fin.addNat i n') =
      Fin.snoc (α := fun _ ↦ X)
        (xs ∘ fun i : Fin k ↦ if ↑i < m then Fin.castAdd n' i else Fin.addNat i n') x := by
  refine funext (Fin.lastCases ?_ fun i ↦ ?_)
  · simp only [Function.comp_apply, Fin.val_last, Fin.snoc_last]
    refine (congrArg _ (Fin.ext ?_)).trans (Fin.snoc_last _ _)
    split_ifs with hk
    · omega
    · simp
  · simp only [Function.comp_apply, Fin.snoc_castSucc]
    refine (congrArg _ (Fin.ext ?_)).trans (Fin.snoc_castSucc _ _ _)
    simp only [Fin.val_castSucc, Fin.val_cast]
    split_ifs <;> simp

end BoundedFormula

end Language

end FirstOrder
