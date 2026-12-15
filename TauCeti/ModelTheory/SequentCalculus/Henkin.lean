/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.ConstantAbstraction
public import TauCeti.ModelTheory.Infinitary.FirstOrderImage
public import TauCeti.ModelTheory.Infinitary.Subst.Open
public import TauCeti.ModelTheory.SequentCalculus.Instance

/-!
# Henkin sentences of first-order formulas

The sequent calculus `LK` works with first-order formulas whose free variables are natural
numbers, while a consistency property (`FirstOrder.Language.ConsistencyProperty`) is a family of
sets of `L_{ω₁ω}` sentences of the Henkin expansion `L[[ℕ]]`. This file matches the two, for an
arbitrary type `α` of variables. The *Henkin sentence* `φ.toHenkin` of a formula
`φ : L.BoundedFormula α n` reads each free variable `c` as the constant `L.con c` of `L[[α]]` and
embeds the result into `L_{ω₁ω}`, keeping the `n` bound positions; `t.toHenkin` does the same for
a term `t : L.Term α`.

The translation is injective, commutes with function symbols, falsum, implication and the universal
quantifier,
reaches every atomic formula and every closed term of `L[[α]]`, and preserves truth when the
free variables are interpreted by the Henkin constants. It also carries the instances
`φ.inst ts` of the quantifier rules of `LK` to the bound substitutions of the quantifier clauses
of consistency properties (`BoundedFormula.toHenkin_inst`); this is what turns the rules of the
calculus into the clauses of a consistency property. The finitary instance is defined by opening
the bound positions with Mathlib's `BoundedFormula.toFormula`, so the comparison goes through
`TauCeti.BoundedFormulaInf.subst_toFormula_eq_substBounds`.

For formulas without bound positions, the Henkin sentence is the image under
`BoundedFormula.toOmega` of Mathlib's `Formula.equivSentence`
(`BoundedFormula.toHenkin_eq_toOmega_equivSentence`). The translation is defined for every number
of bound positions because the quantifier clauses act on formulas with one bound position.

## Main definitions

* `FirstOrder.Language.Term.toHenkin`: the closed term of `L[[α]]` read off a term over `α`.
* `FirstOrder.Language.Term.toHenkinBounded`: the same reading for a term with bound positions.
* `FirstOrder.Language.BoundedFormula.toHenkin`: the Henkin sentence of a formula over `α`.

## Main results

* `FirstOrder.Language.BoundedFormula.toInf_inst`: embedding an instance into `L_{ω₁ω}` is bound
  substitution.
* `FirstOrder.Language.BoundedFormula.toHenkin_injective`: the translation is injective.
* `FirstOrder.Language.BoundedFormula.toHenkin_inst` and
  `FirstOrder.Language.BoundedFormula.toHenkin_inst₁`: the translation of an instance is the
  instance of the translation.
* `FirstOrder.Language.BoundedFormula.exists_of_toHenkin_eq_imp`,
  `FirstOrder.Language.BoundedFormula.exists_of_toHenkin_eq_not` and
  `FirstOrder.Language.BoundedFormula.exists_of_toHenkin_eq_all`: translations of implications,
  negations and universal formulas come only from implications, negations and universal formulas.
* `FirstOrder.Language.BoundedFormula.exists_toHenkin_eq_of_isAtomic` and
  `FirstOrder.Language.Term.toHenkin_surjective`: every atomic sentence and every closed term of
  `L[[α]]` is a translation.
* `FirstOrder.Language.BoundedFormula.realize_toHenkin`: truth of the Henkin sentence is truth of
  the formula under the interpretations of the Henkin constants.
-/

public section

universe u v uα

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type uα}

namespace BoundedFormula


/-- Embedding an instance into the infinitary syntax substitutes the terms for the bound
positions of the embedded formula. -/
theorem toInf_inst {ι : Type*} {k : ℕ} (φ : L.BoundedFormula α k) (ts : Fin k → L.Term α) :
    ((φ.inst ts).toInf : L.FormulaInf ι α) =
      BoundedFormulaInf.substBounds (fun i => (ts i).relabel Sum.inl) φ.toInf := by
  rw [inst_def, ← TauCeti.BoundedFormulaInf.subst_toInf, ← BoundedFormulaInf.toFormula_toInf,
    TauCeti.BoundedFormulaInf.subst_toFormula_eq_substBounds]

end BoundedFormula

namespace Term

/-- The closed term of the constant expansion `L[[α]]` obtained from a term with variables in `α`
by reading each variable `c` as the Henkin constant `L.con c`. -/
def toHenkin (t : L.Term α) : L[[α]].Term (Empty ⊕ Fin 0) :=
  constantsVarsEquivLeft.symm (t.relabel fun c => Sum.inl (Sum.inl c))

/-- The Henkin reading of the variable `c` is the Henkin constant `L.con c`. -/
@[simp]
theorem toHenkin_var (c : α) : (var c : L.Term α).toHenkin = (L.con c).term := by
  simp only [toHenkin, constantsVarsEquivLeft_symm_apply, relabel, Equiv.sumAssoc_apply_inl_inl,
    varsToConstants]
  -- `L.con c` is by definition the constant symbol `Sum.inr c` of `L[[α]]`.
  rfl

/-- The Henkin reading of a function application applies the function symbol, as a symbol of
`L[[α]]`, to the Henkin readings of the arguments. -/
@[simp]
theorem toHenkin_func {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term α) :
    (func f ts).toHenkin =
      func ((L.lhomWithConstants α).onFunction f) fun i => (ts i).toHenkin := by
  simp only [toHenkin, constantsVarsEquivLeft_symm_apply, relabel, varsToConstants]
  -- Both function symbols are `Sum.inl f`, since `lhomWithConstants` is the inclusion of `L` as
  -- the left summand.
  rfl

/-- The Henkin reading of a term with free variables in `α` and `n` bound positions: each free
variable `c` is read as the Henkin constant `L.con c` of `L[[α]]`, and the bound positions are
kept. For `n = 0` this is `Term.toHenkin` (`Term.toHenkinBounded_relabel_sumInl`). -/
def toHenkinBounded {n : ℕ} (t : L.Term (α ⊕ Fin n)) : L[[α]].Term (Empty ⊕ Fin n) :=
  constantsVarsEquivLeft.symm (t.relabel (Sum.map Sum.inl id))

/-- The Henkin reading of the free variable `c` is the Henkin constant `L.con c`. -/
@[simp]
theorem toHenkinBounded_var_inl {n : ℕ} (c : α) :
    (var (Sum.inl c) : L.Term (α ⊕ Fin n)).toHenkinBounded = (L.con c).term := by
  simp only [toHenkinBounded, constantsVarsEquivLeft_symm_apply, relabel, Sum.map_inl,
    Equiv.sumAssoc_apply_inl_inl, varsToConstants]
  -- `L.con c` is by definition the constant symbol `Sum.inr c` of `L[[α]]`.
  rfl

/-- The Henkin reading keeps the bound positions. -/
@[simp]
theorem toHenkinBounded_var_inr {n : ℕ} (i : Fin n) :
    (var (Sum.inr i) : L.Term (α ⊕ Fin n)).toHenkinBounded = var (Sum.inr i) := by
  simp only [toHenkinBounded, constantsVarsEquivLeft_symm_apply, relabel, Sum.map_inr,
    Equiv.sumAssoc_apply_inr, varsToConstants, id_eq]

/-- The Henkin reading of a function application applies the function symbol, as a symbol of
`L[[α]]`, to the Henkin readings of the arguments. -/
@[simp]
theorem toHenkinBounded_func {n l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (func f ts).toHenkinBounded =
      func ((L.lhomWithConstants α).onFunction f) fun i => (ts i).toHenkinBounded := by
  simp only [toHenkinBounded, constantsVarsEquivLeft_symm_apply, relabel, varsToConstants]
  -- Both function symbols are `Sum.inl f`, since `lhomWithConstants` is the inclusion of `L` as
  -- the left summand.
  rfl

/-- On a term with no bound positions, the Henkin reading of bounded terms is `Term.toHenkin`. -/
@[simp]
theorem toHenkinBounded_relabel_sumInl (t : L.Term α) :
    (t.relabel Sum.inl : L.Term (α ⊕ Fin 0)).toHenkinBounded = t.toHenkin := by
  simp only [toHenkinBounded, toHenkin, relabel_relabel, Function.comp_def, Sum.map_inl]

/-- Reading the Henkin constants of a term of `L[[α]]` back as free variables gives a right
inverse of the Henkin reading. -/
theorem toHenkinBounded_relabel_constantsVarsEquivLeft {n : ℕ}
    (t : L[[α]].Term (Empty ⊕ Fin n)) :
    ((constantsVarsEquivLeft t).relabel
      (Sum.map (Sum.elim id Empty.elim) id)).toHenkinBounded = t := by
  conv_rhs => rw [← constantsVarsEquivLeft.symm_apply_apply t]
  rw [toHenkinBounded, relabel_relabel]
  congr 1
  convert relabel_id (constantsVarsEquivLeft t)
  -- The composite relabelling is the identity: it fixes `Sum.inl (Sum.inl c)` and `Sum.inr i`
  -- by unfolding `Sum.map` and `Sum.elim`, and there are no variables in `Empty`.
  funext x
  rcases x with (c | e) | i
  · rfl
  · exact e.elim
  · rfl

/-- Every closed term of `L[[α]]` is the Henkin reading of a term with variables in `α`. -/
theorem toHenkin_surjective : Function.Surjective (toHenkin : L.Term α → _) := by
  intro t
  refine ⟨((constantsVarsEquivLeft t).relabel
    (Sum.map (Sum.elim id Empty.elim) id)).relabel (Sum.elim id Fin.elim0), ?_⟩
  rw [← toHenkinBounded_relabel_sumInl, relabel_relabel]
  conv_rhs => rw [← toHenkinBounded_relabel_constantsVarsEquivLeft t]
  congr 1
  convert relabel_id _
  -- `Sum.inl ∘ Sum.elim id Fin.elim0` is the identity of `α ⊕ Fin 0`, as `Fin 0` is empty.
  funext x
  rcases x with c | i
  · rfl
  · exact i.elim0

end Term

namespace BoundedFormula

/-- The **Henkin sentence** of a first-order formula with free variables in `α`: each free
variable `c` is read as the Henkin constant `L.con c` of `L[[α]]`, and the result is embedded into
`L_{ω₁ω}`. Bound positions are kept, so for a formula with `n` bound positions the result has `n`
bound positions. -/
def toHenkin {n : ℕ} (φ : L.BoundedFormula α n) : L[[α]].BoundedFormulaω Empty n :=
  BoundedFormulaInf.constantsVarsEquiv.symm
    (TauCeti.BoundedFormulaInf.subst φ.toInf fun c => Term.var (Sum.inl c))

variable {n : ℕ}

/-- The Henkin sentence of falsum is falsum. -/
@[simp]
theorem toHenkin_falsum : (falsum : L.BoundedFormula α n).toHenkin = .falsum := by
  simp [toHenkin]

/-- The Henkin sentence of `⊥` is `⊥`. -/
@[simp]
theorem toHenkin_bot : (⊥ : L.BoundedFormula α n).toHenkin = ⊥ :=
  toHenkin_falsum.trans BoundedFormulaInf.bot_def.symm

/-- The Henkin sentence of an implication is the implication of the Henkin sentences. -/
@[simp]
theorem toHenkin_imp (φ ψ : L.BoundedFormula α n) :
    (φ.imp ψ).toHenkin = φ.toHenkin.imp ψ.toHenkin := by
  simp [toHenkin]

/-- The Henkin sentence of a universal formula is the universal quantification of the
Henkin sentence of its body. -/
@[simp]
theorem toHenkin_all (φ : L.BoundedFormula α (n + 1)) : φ.all.toHenkin = φ.toHenkin.all := by
  simp [toHenkin]

/-- The Henkin sentence of a negation is the negation of the Henkin sentence. -/
@[simp]
theorem toHenkin_not (φ : L.BoundedFormula α n) : φ.not.toHenkin = φ.toHenkin.not := by
  rw [BoundedFormula.not, toHenkin_imp, toHenkin_bot, BoundedFormulaInf.not,
    BoundedFormulaInf.bot_def]

/-- The Henkin sentence of an equation of terms with bound positions is the equation of their
Henkin readings. -/
@[simp]
theorem toHenkin_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂).toHenkin = .equal t₁.toHenkinBounded t₂.toHenkinBounded := by
  simp only [toHenkin, toInf_equal, TauCeti.BoundedFormulaInf.subst_equal,
    BoundedFormulaInf.constantsVarsEquiv_symm_equal, Term.toHenkinBounded,
    Term.subst_sumElim_var_eq_relabel]

/-- The Henkin sentence of an equation of terms with bound positions, written with
`Term.bdEqual`, is the equation of their Henkin readings. -/
@[simp]
theorem toHenkin_bdEqual (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (t₁.bdEqual t₂).toHenkin = .equal t₁.toHenkinBounded t₂.toHenkinBounded :=
  toHenkin_equal t₁ t₂

/-- The Henkin sentence of a relation atom over terms with bound positions applies the relation
symbol, as a symbol of `L[[α]]`, to the Henkin readings of the terms. -/
@[simp]
theorem toHenkin_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).toHenkin =
      .rel ((L.lhomWithConstants α).onRelation R) fun i => (ts i).toHenkinBounded := by
  simp only [toHenkin, toInf_rel, TauCeti.BoundedFormulaInf.subst_rel,
    BoundedFormulaInf.constantsVarsEquiv_symm_rel, Term.toHenkinBounded,
    Term.subst_sumElim_var_eq_relabel]
  -- Both relation symbols are `Sum.inl R`, since `lhomWithConstants` is the inclusion of `L` as
  -- the left summand.
  rfl

/-- The Henkin sentence of a relation atom over terms with bound positions, written with
`Relations.boundedFormula`, applies the relation symbol, as a symbol of `L[[α]]`, to the Henkin
readings of the terms. -/
@[simp]
theorem toHenkin_boundedFormula {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (R.boundedFormula ts).toHenkin =
      .rel ((L.lhomWithConstants α).onRelation R) fun i => (ts i).toHenkinBounded :=
  toHenkin_rel R ts

/-- The Henkin sentence of a relation atom applies the relation symbol, as a symbol of `L[[α]]`,
to the Henkin readings of the terms. -/
@[simp]
theorem toHenkin_formula {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term α) :
    (R.formula ts).toHenkin =
      .rel ((L.lhomWithConstants α).onRelation R) fun i => (ts i).toHenkin := by
  simp [Relations.formula]

/-- Distinct formulas have distinct Henkin sentences. -/
theorem toHenkin_injective : Function.Injective (toHenkin : L.BoundedFormula α n → _) := by
  intro φ ψ h
  have h' := congrArg (fun χ => TauCeti.BoundedFormulaInf.subst
    (BoundedFormulaInf.constantsVarsEquiv χ) (Sum.elim Term.var Empty.elim)) h
  simp only [toHenkin, _root_.Equiv.apply_symm_apply, TauCeti.BoundedFormulaInf.subst_subst] at h'
  have hvar : (fun c : α => (Term.var (Sum.inl c) : L.Term (α ⊕ Empty)).subst
      (Sum.elim Term.var Empty.elim)) = Term.var := rfl
  rw [hvar, TauCeti.BoundedFormulaInf.subst_var, TauCeti.BoundedFormulaInf.subst_var] at h'
  exact toInf_injective h'

/-- Two formulas have the same Henkin sentence exactly when they are equal. -/
@[simp]
theorem toHenkin_inj {φ ψ : L.BoundedFormula α n} : φ.toHenkin = ψ.toHenkin ↔ φ = ψ :=
  toHenkin_injective.eq_iff

/-- The Henkin sentence of an instance substitutes the Henkin readings of the terms for the bound
positions of the Henkin sentence of the formula. -/
theorem toHenkin_inst {k : ℕ} (φ : L.BoundedFormula α k) (ts : Fin k → L.Term α) :
    (φ.inst ts).toHenkin =
      BoundedFormulaInf.substBounds (fun i => (ts i).toHenkin) φ.toHenkin := by
  rw [toHenkin, toInf_inst, TauCeti.BoundedFormulaInf.subst_substBounds,
    BoundedFormulaInf.constantsVarsEquiv_symm_substBounds, toHenkin]
  congr 2
  funext i
  simp [Term.toHenkin, Term.relabel_eq_subst, Function.comp_def]

/-- The Henkin sentence of an instance at one term is the instance of the Henkin sentence at the
Henkin reading of the term. -/
@[simp]
theorem toHenkin_inst₁ (φ : L.BoundedFormula α 1) (t : L.Term α) :
    (φ.inst ![t]).toHenkin = φ.toHenkin.inst t.toHenkin := by
  rw [toHenkin_inst, BoundedFormulaInf.inst_def]
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i, Matrix.cons_val_zero]

/-- No Henkin sentence is a countable conjunction. -/
theorem toHenkin_ne_iInf (φ : L.BoundedFormula α n) (φs : ℕ → L[[α]].BoundedFormulaω Empty n) :
    φ.toHenkin ≠ .iInf φs := by
  cases φ <;> simp [toHenkin]

/-- No Henkin sentence is a countable disjunction. -/
theorem toHenkin_ne_iSup (φ : L.BoundedFormula α n) (φs : ℕ → L[[α]].BoundedFormulaω Empty n) :
    φ.toHenkin ≠ .iSup φs := by
  cases φ <;> simp [toHenkin]

/-- A formula whose Henkin sentence is an implication is an implication. -/
theorem exists_of_toHenkin_eq_imp {φ : L.BoundedFormula α n}
    {ψ₁ ψ₂ : L[[α]].BoundedFormulaω Empty n} (h : φ.toHenkin = ψ₁.imp ψ₂) :
    ∃ χ₁ χ₂ : L.BoundedFormula α n, φ = χ₁.imp χ₂ ∧ χ₁.toHenkin = ψ₁ ∧ χ₂.toHenkin = ψ₂ := by
  cases φ with
  | imp χ₁ χ₂ =>
    rw [toHenkin_imp, BoundedFormulaInf.imp.injEq] at h
    exact ⟨χ₁, χ₂, rfl, h⟩
  | _ => simp [toHenkin] at h

/-- A formula whose Henkin sentence is a universal quantification is one. -/
theorem exists_of_toHenkin_eq_all {φ : L.BoundedFormula α n}
    {ψ : L[[α]].BoundedFormulaω Empty (n + 1)} (h : φ.toHenkin = ψ.all) :
    ∃ χ : L.BoundedFormula α (n + 1), φ = χ.all ∧ χ.toHenkin = ψ := by
  cases φ with
  | all χ =>
    rw [toHenkin_all, BoundedFormulaInf.all.injEq] at h
    exact ⟨χ, rfl, h⟩
  | _ => simp [toHenkin] at h

/-- A formula whose Henkin sentence is a negation is a negation. -/
theorem exists_of_toHenkin_eq_not {φ : L.BoundedFormula α n}
    {ψ : L[[α]].BoundedFormulaω Empty n} (h : φ.toHenkin = ψ.not) :
    ∃ χ : L.BoundedFormula α n, φ = χ.not ∧ χ.toHenkin = ψ := by
  obtain ⟨χ, χ', rfl, h₁, h₂⟩ := exists_of_toHenkin_eq_imp h
  rw [← toHenkin_falsum, toHenkin_inj] at h₂
  subst h₂
  exact ⟨χ, rfl, h₁⟩

/-- Every atomic formula of `L[[α]]` with no free variables is the Henkin sentence of an atomic
formula. -/
theorem exists_toHenkin_eq_of_isAtomic {φ : L[[α]].BoundedFormulaω Empty n}
    (h : φ.IsAtomic) : ∃ χ : L.BoundedFormula α n, χ.IsAtomic ∧ χ.toHenkin = φ := by
  cases h with
  | equal t₁ t₂ =>
    refine ⟨.equal ((Term.constantsVarsEquivLeft t₁).relabel (Sum.map (Sum.elim id Empty.elim) id))
      ((Term.constantsVarsEquivLeft t₂).relabel (Sum.map (Sum.elim id Empty.elim) id)),
      IsAtomic.equal _ _, ?_⟩
    rw [toHenkin_equal, Term.toHenkinBounded_relabel_constantsVarsEquivLeft,
      Term.toHenkinBounded_relabel_constantsVarsEquivLeft]
  | rel R ts =>
    refine ⟨.rel (Equiv.sumEmpty _ _ R)
      (fun i => (Term.constantsVarsEquivLeft (ts i)).relabel (Sum.map (Sum.elim id Empty.elim) id)),
      IsAtomic.rel _ _, ?_⟩
    simp only [toHenkin_rel, Term.toHenkinBounded_relabel_constantsVarsEquivLeft]
    congr 1
    exact (Equiv.sumEmpty _ _).symm_apply_apply R

/-- The Henkin sentence of `φ` holds in an expansion of an `L`-structure exactly when `φ` holds
under the assignment of the interpretations of the Henkin constants to the free variables. -/
@[simp]
theorem realize_toHenkin {M : Type*} [L.Structure M] [L[[α]].Structure M]
    [(L.lhomWithConstants α).IsExpansionOn M] (φ : L.BoundedFormula α n) (v : Empty → M)
    (xs : Fin n → M) : φ.toHenkin.Realize v xs ↔ φ.Realize (fun c => (L.con c : M)) xs := by
  rw [toHenkin, BoundedFormulaInf.realize_constantsVarsEquiv_symm,
    TauCeti.BoundedFormulaInf.realize_subst, realize_toInf]
  simp

/-- For a formula without bound positions, the Henkin sentence is the image under
`BoundedFormula.toOmega` of Mathlib's `Formula.equivSentence`, which reads free variables as
constants. -/
theorem toHenkin_eq_toOmega_equivSentence (φ : L.Formula α) :
    φ.toHenkin = (Formula.equivSentence φ).toOmega := by
  -- Mathlib's relabelling along `α ≃ α ⊕ Empty` is the substitution of the corresponding variables.
  have hrelabel {n : ℕ} (ψ : L.BoundedFormula α n) :
      (toInf (relabelEquiv (Equiv.sumEmpty α Empty).symm ψ) :
        L.BoundedFormulaω (α ⊕ Empty) n) =
        TauCeti.BoundedFormulaInf.subst ψ.toInf fun c => Term.var (Sum.inl c) := by
    induction ψ with
    | falsum => simp [relabelEquiv, mapTermRelEquiv, mapTermRel]
    -- On atoms, Mathlib relabels along the equivalence
    -- `Equiv.sumCongr (Equiv.sumEmpty α Empty).symm (Equiv.refl _)`, whose underlying function is
    -- by definition `Sum.map Sum.inl id`.
    | equal t₁ t₂ =>
      simp only [relabelEquiv, mapTermRelEquiv, _root_.Equiv.coe_fn_mk, mapTermRel, toInf_equal,
        TauCeti.BoundedFormulaInf.subst_equal, Term.relabelEquiv_apply,
        Term.subst_sumElim_var_eq_relabel]
      rfl
    | rel R ts =>
      simp only [relabelEquiv, mapTermRelEquiv, _root_.Equiv.coe_fn_mk, mapTermRel, toInf_rel,
        TauCeti.BoundedFormulaInf.subst_rel, Term.relabelEquiv_apply,
        Term.subst_sumElim_var_eq_relabel]
      rfl
    | imp φ ψ ihφ ihψ => simp_all [relabelEquiv, mapTermRelEquiv, mapTermRel]
    | all φ ih => simp_all [relabelEquiv, mapTermRelEquiv, mapTermRel]
  rw [toHenkin, Formula.equivSentence, Equiv.symm_trans_apply, toOmega,
    ← BoundedFormulaInf.constantsVarsEquiv_symm_toInf]
  exact congrArg _ (hrelabel φ).symm

end BoundedFormula

namespace Formula

/-- The Henkin sentence of an equation of terms is the equation of their Henkin readings. -/
@[simp]
theorem toHenkin_equal (s t : L.Term α) :
    (s.equal t).toHenkin = .equal s.toHenkin t.toHenkin := by
  simp [Term.equal]

end Formula

end FirstOrder.Language
