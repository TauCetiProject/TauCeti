/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import TauCeti.ModelTheory.Syntax
import TauCeti.Order.Hom.Basic
import TauCeti.Data.Fin.SuccAbove

/-!
# Substitution in first-order terms

Mathlib's `FirstOrder.Language.Term.subst` replaces each variable of a term by a term. This file
records its algebra: substituting variables for themselves is the identity, two substitutions
compose to one, relabelling is the substitution of variables, and both relabelling and
language maps commute with substitution. These are the term cases of the corresponding laws for
substitution into formulas. Relabelling the right summand of the variables of a term over a sum
commutes with substituting for the left summand. Relabelling along an injective map is injective,
and a term is a relabelling along `g` exactly when its variables lie in the range of `g`; in
particular every finite tuple of terms over a linear order `J` is the relabelling of terms in `k`
bound positions along an increasing `k`-tuple of `J`, for instance along the increasing enumeration
of the variables of the tuple. Reading
the bound-variable slots `Fin k` of a term as natural numbers turns the shift `Term.liftAt` and the
relabelling `BoundedFormula.relabelAux`, which `BoundedFormula.relabel` performs on terms, into
relabellings.
The inverse of Mathlib's `Term.constantsVarsEquivLeft`, which reads variables of a left summand as
constants, commutes with substituting for and relabelling the bound-variable slots.
Substitution fixes constants and acts argument by argument on unary and binary applications.

## Main results

* `FirstOrder.Language.Term.subst_constants`, `FirstOrder.Language.Term.subst_functions_apply₁`,
  `FirstOrder.Language.Term.subst_functions_apply₂`:
  substitution on constants, and on unary and binary applications.
* `FirstOrder.Language.Term.subst_var`: substituting each variable by itself.
* `FirstOrder.Language.Term.subst_subst`: two substitutions compose to one.
* `FirstOrder.Language.Term.varFinset_subst`: the variables of a substituted term.
* `FirstOrder.Language.Term.subst_congr`: substitutions agreeing on the variables of a term agree
  on the term.
* `FirstOrder.Language.Term.relabel_eq_subst`: relabelling is substitution of variables.
* `FirstOrder.Language.Term.relabel_subst`, `FirstOrder.Language.Term.subst_relabel`:
  relabelling after and before a substitution.
* `FirstOrder.Language.Term.relabel_sumMap_subst`: relabelling the right summand of the
  variables commutes with substituting for the left summand.
* `FirstOrder.Language.Term.subst_sumElim_subst_sumElim_var_inl`,
  `FirstOrder.Language.Term.subst_sumElim_relabel_inl_subst_sumElim_var_inl`:
  composing and commuting substitutions on a sum of variables.
* `FirstOrder.Language.Term.liftSubst`, `FirstOrder.Language.Term.liftSubst_castSucc`,
  `FirstOrder.Language.Term.liftSubst_last`, `FirstOrder.Language.Term.liftSubst_var`,
  `FirstOrder.Language.Term.liftSubst_var_succAbove`,
  `FirstOrder.Language.Term.subst_liftSubst_liftSubst`,
  `FirstOrder.Language.Term.subst_liftSubst_sumElim_relabel_inl`:
  lifting a bound-variable substitution past a binder, composing lifted substitutions, and
  commuting lifting with free-variable substitution.
* `FirstOrder.Language.Term.liftAt_self`, `FirstOrder.Language.Term.liftAt_one_self`,
  `FirstOrder.Language.Term.liftAt_add_one`,
  `FirstOrder.Language.Term.exists_liftAt_self_var_inr_iff`,
  `FirstOrder.Language.Term.exists_liftAt_func_iff`,
  `FirstOrder.Language.Term.relabel_liftAt`,
  `FirstOrder.Language.Term.relabel_sumInr_finSumFinEquiv_liftAt_one`,
  `FirstOrder.Language.Term.relabel_sumInr_finSumFinEquiv_subst_succAbove`,
  `FirstOrder.Language.Term.subst_liftAt`,
  `FirstOrder.Language.Term.subst_liftAt_one_self_liftSubst`:
  expressing `Term.liftAt` at the boundary as relabelling, composing lifts, characterizing its
  image on variables and function applications, and commuting it with relabelling and
  substitution.
* `FirstOrder.Language.Term.subst_sumElim_var_eq_relabel`: substituting variables for the left
  summand of the variables is relabelling it.
* `FirstOrder.Language.Term.relabel_injective`: relabelling along an injective map is injective.
* `FirstOrder.Language.Term.equal_inj`: equations of terms agree exactly when both sides agree.
* `FirstOrder.Language.Term.exists_relabel_eq_iff`: the relabellings along `g` are the terms whose
  variables lie in the range of `g`; `FirstOrder.Language.Term.exists_relabel_var_iff` and
  `FirstOrder.Language.Term.exists_relabel_func_iff` give the `[DecidableEq]`-free variable and
  function-application characterizations.
* `FirstOrder.Language.Term.exists_forall_relabel_eq`: every finite tuple of terms over a linear
  order is presented along an increasing tuple; `exists_forall_relabel_eq_orderEmbOfFin` presents
  it along the increasing enumeration of its variables.
* `FirstOrder.Language.Term.exists_trans_eq_orderEmbOfFin`: the increasing enumeration of the
  variables of a tuple of terms factors through every increasing tuple along which it is presented.
* `FirstOrder.Language.BoundedFormula.relabelAux_inl`: `BoundedFormula.relabelAux` on a free
  variable.
* `FirstOrder.Language.Term.relabel_subst_eq_subst_relabel`: in a term under bound positions,
  substitution commutes with relabelling along `BoundedFormula.relabelAux` when the two agree on
  each variable.
* `FirstOrder.Language.Term.relabel_val_liftAt`, `FirstOrder.Language.Term.relabel_val_relabelAux`:
  reading bound-variable slots `Fin k` as numbers turns the shift `Term.liftAt` and the
  relabelling `BoundedFormula.relabelAux` into relabellings of terms over `α ⊕ ℕ`.
* `FirstOrder.Language.Term.constantsVarsEquivLeft_symm_subst`,
  `FirstOrder.Language.Term.constantsVarsEquivLeft_symm_relabel`: restoring constants commutes
  with substituting for and relabelling the bound-variable slots.
* `FirstOrder.Language.LHom.onTerm_subst`: language maps commute with substitution.
-/

public section

universe u v u' v' uα uβ uγ

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type uα} {β : Type uβ} {γ : Type uγ}

/-- `BoundedFormula.relabelAux` sends a free variable `x` where `g` sends it, with the old bound
positions placed after the new ones. -/
@[simp]
theorem BoundedFormula.relabelAux_inl {n : ℕ} (g : α → β ⊕ Fin n) (k : ℕ) (x : α) :
    BoundedFormula.relabelAux g k (Sum.inl x) = Sum.map id (Fin.castAdd k) (g x) := by
  rcases hx : g x with y | j <;> simp [BoundedFormula.relabelAux, hx]

namespace Term

/-- Substitution fixes constant symbols. -/
@[simp]
theorem subst_constants {c : L.Constants} {σ : α → L.Term β} :
    c.term.subst σ = c.term := by
  simp [Constants.term, eq_iff_true_of_subsingleton]

/-- Substitution acts on the argument of a unary function. -/
@[simp]
theorem subst_functions_apply₁ {f : L.Functions 1} {t : L.Term α} {σ : α → L.Term β} :
    (f.apply₁ t).subst σ = f.apply₁ (t.subst σ) := by
  simp [Functions.apply₁, funext_iff]

/-- Substitution acts on the two arguments of a binary function in order. -/
@[simp]
theorem subst_functions_apply₂ {f : L.Functions 2} {s t : L.Term α} {σ : α → L.Term β} :
    (f.apply₂ s t).subst σ = f.apply₂ (s.subst σ) (t.subst σ) := by
  simp [Functions.apply₂, funext_iff, Fin.forall_fin_two]

/-- Substituting each variable by itself leaves a term unchanged. -/
@[simp]
theorem subst_var (t : L.Term α) : t.subst var = t := by
  induction t with
  | var => rfl
  | func f ts ih => simp [ih]

/-- Two successive substitutions are one substitution, by the substituted terms. -/
@[simp]
theorem subst_subst (t : L.Term α) (f : α → L.Term β) (g : β → L.Term γ) :
    (t.subst f).subst g = t.subst fun a => (f a).subst g := by
  induction t with
  | var => rfl
  | func F ts ih => simp [ih]

/-- The variables of a substituted term are the variables of the terms substituted for the
variables of the original term. -/
@[simp]
theorem varFinset_subst [DecidableEq α] [DecidableEq β] (t : L.Term α) (f : α → L.Term β) :
    (t.subst f).varFinset = t.varFinset.biUnion fun a => (f a).varFinset := by
  induction t with
  | var => simp [varFinset]
  | func F ts ih => simp [varFinset, ih, Finset.biUnion_biUnion]

/-- Two substitutions that agree on the variables of a term agree on the term. -/
theorem subst_congr [DecidableEq α] {t : L.Term α} {f g : α → L.Term β}
    (h : ∀ a ∈ t.varFinset, f a = g a) : t.subst f = t.subst g := by
  induction t with
  | var a => simpa [varFinset] using h
  | func F ts ih =>
    simp only [varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
    simp only [subst]
    congr 1
    funext i
    exact ih i fun a ha => h a ⟨i, ha⟩

/-- Relabelling the variables of a term is substituting variables for them. -/
theorem relabel_eq_subst (t : L.Term α) (f : α → β) : t.relabel f = t.subst (var ∘ f) := by
  induction t with
  | var => rfl
  | func F ts ih => simp [ih]

/-- Relabelling after a substitution relabels the substituted terms. -/
@[simp]
theorem relabel_subst (t : L.Term α) (f : α → L.Term β) (g : β → γ) :
    (t.subst f).relabel g = t.subst fun a => (f a).relabel g := by
  induction t with
  | var => rfl
  | func F ts ih => simp [ih]

/-- Substitution after a relabelling is substitution along the composite. -/
@[simp]
theorem subst_relabel (t : L.Term α) (f : α → β) (g : β → L.Term γ) :
    (t.relabel f).subst g = t.subst (g ∘ f) := by
  induction t with
  | var => rfl
  | func F ts ih => simp [ih]

/-- Relabelling the right summand of the variables commutes with substituting terms over `β` for
the left summand and keeping the right summand. -/
theorem relabel_sumMap_subst {δ : Type*} (f : α → L.Term β) (g : γ → δ)
    (t : L.Term (α ⊕ γ)) :
    (t.subst (Sum.elim (relabel Sum.inl ∘ f) (var ∘ Sum.inr))).relabel (Sum.map id g) =
      (t.relabel (Sum.map id g)).subst (Sum.elim (relabel Sum.inl ∘ f) (var ∘ Sum.inr)) := by
  rw [relabel_subst, subst_relabel]
  congr 1
  funext x
  rcases x with a | i <;> simp [Function.comp_def]

/-- Substituting, for each variable `a` of the left summand, the variable `f a` moved to the left
summand, and keeping the right summand, is relabelling the left summand along `f`. -/
theorem subst_sumElim_var_eq_relabel (f : α → β) (t : L.Term (α ⊕ γ)) :
    t.subst (Sum.elim (relabel Sum.inl ∘ fun a => var (f a)) (var ∘ Sum.inr)) =
      t.relabel (Sum.map f id) := by
  rw [relabel_eq_subst]
  congr 1
  funext x
  -- On each summand both maps send `x` to the same variable, by unfolding `Sum.elim`, `Sum.map`
  -- and `relabel` on a variable.
  rcases x with a | i <;> rfl

/-- Substituting `Sum.elim f τ` after a substitution `σ` for the right summand (keeping the left
summand unchanged) is a single substitution with `f` on the left and the substituted terms of
`σ` on the right. -/
theorem subst_sumElim_subst_sumElim_var_inl {δ ε : Type*} (σ : γ → L.Term (α ⊕ δ))
    (f : α → L.Term ε) (τ : δ → L.Term ε) (t : L.Term (α ⊕ γ)) :
    (t.subst (Sum.elim (var ∘ Sum.inl) σ)).subst (Sum.elim f τ) =
      t.subst (Sum.elim f fun i => (σ i).subst (Sum.elim f τ)) := by
  rw [subst_subst]
  congr 1
  funext x
  cases x <;> rfl

/-- Substituting `f` for the left summand and `τ` for the right summand after substituting `σ`
for the right summand factors through first substituting `f` for the left summand while keeping
the right summand unchanged. -/
theorem subst_sumElim_relabel_inl_subst_sumElim_var_inl {δ ε : Type*}
    (f : α → L.Term β) (σ : γ → L.Term (α ⊕ δ)) (τ : δ → L.Term (β ⊕ ε))
    (t : L.Term (α ⊕ γ)) :
    (t.subst (Sum.elim (var ∘ Sum.inl) σ)).subst (Sum.elim (relabel Sum.inl ∘ f) τ) =
      (t.subst (Sum.elim (relabel Sum.inl ∘ f) (var ∘ Sum.inr))).subst
        (Sum.elim (var ∘ Sum.inl) fun i => (σ i).subst (Sum.elim (relabel Sum.inl ∘ f) τ)) := by
  rw [subst_subst, subst_subst]
  congr 1
  funext x
  rcases x with a | i
  · simp [relabel_eq_subst, Function.comp_def]
  · simp

/-- Reading bound-variable slots as numbers after `Term.liftAt n' m` raises the numbers `≥ m` by
`n'`. -/
theorem relabel_val_liftAt {k : ℕ} (n' m : ℕ) (t : L.Term (α ⊕ Fin k)) :
    (t.liftAt n' m).relabel (Sum.map id Fin.val) =
      (t.relabel (Sum.map id Fin.val)).relabel
        (Sum.map id fun i => if i < m then i else i + n') := by
  rw [liftAt, relabel_relabel, relabel_relabel]
  congr 1
  funext x
  rcases x with a | i
  · simp
  · simp only [Function.comp_apply, Sum.map_inr]
    split_ifs <;> simp

/-- Reading bound-variable slots as numbers after `BoundedFormula.relabelAux g k` sends a free
variable `a` to `g a` with its slot, if any, read as a number: to the free variable `b` when
`g a = Sum.inl b`, and to the number `i` when `g a = Sum.inr i`. It sends the slot `j` to the
number `n + j`. -/
theorem relabel_val_relabelAux {n k : ℕ} (g : α → β ⊕ Fin n) (t : L.Term (α ⊕ Fin k)) :
    (t.relabel (BoundedFormula.relabelAux g k)).relabel (Sum.map id Fin.val) =
      (t.relabel (Sum.map id Fin.val)).relabel
        (Sum.elim (Sum.map id Fin.val ∘ g) fun j => Sum.inr (n + j)) := by
  rw [relabel_relabel, relabel_relabel]
  congr 1
  funext x
  rcases x with a | i
  · rcases h : g a with b | j <;> simp [BoundedFormula.relabelAux, h]
  · simp [BoundedFormula.relabelAux]

/-- In a term under `k` bound positions, substituting `F` for the free variables and then
relabelling along `BoundedFormula.relabelAux g k` is relabelling along
`BoundedFormula.relabelAux g' k` and then substituting `F'`, provided the two agree on each
variable. This is the term step of `BoundedFormula.relabel_subst_eq_subst_relabel`. -/
theorem relabel_subst_eq_subst_relabel {δ ε γ' : Type*} {m : ℕ} (F : γ → L.Term δ)
    (g : δ → ε ⊕ Fin m) (g' : γ → γ' ⊕ Fin m) (F' : γ' → L.Term ε)
    (h : ∀ c, (F c).relabel g =
      Sum.elim (fun c' => (F' c').relabel Sum.inl) (fun j => var (Sum.inr j)) (g' c))
    {k : ℕ} (t : L.Term (γ ⊕ Fin k)) :
    (t.subst (Sum.elim (relabel Sum.inl ∘ F) (var ∘ Sum.inr))).relabel
        (BoundedFormula.relabelAux g k) =
      (t.relabel (BoundedFormula.relabelAux g' k)).subst
        (Sum.elim (relabel Sum.inl ∘ F') (var ∘ Sum.inr)) := by
  rw [relabel_subst, subst_relabel]
  congr 1
  funext x
  rcases x with c | i
  · have hc := congrArg (relabel (Sum.map id (Fin.castAdd k))) (h c)
    rcases hg : g' c with c' | j <;> simpa [hg, relabel_relabel, Function.comp_def] using hc
  · simp [BoundedFormula.relabelAux]

/-- Restoring constants commutes with substituting terms for the bound positions of a term whose
free variables are kept. -/
theorem constantsVarsEquivLeft_symm_subst {m k : ℕ} (σ : Fin m → L.Term ((γ ⊕ α) ⊕ Fin k))
    (t : L.Term ((γ ⊕ α) ⊕ Fin m)) :
    constantsVarsEquivLeft.symm (t.subst (Sum.elim (var ∘ Sum.inl) σ)) =
      (constantsVarsEquivLeft.symm t).subst
        (Sum.elim (var ∘ Sum.inl) fun i => constantsVarsEquivLeft.symm (σ i)) := by
  induction t with
  | var x =>
    rcases x with (c | a) | i
    · simp only [constantsVarsEquivLeft_symm_apply, subst, Sum.elim_inl, Function.comp_apply,
        relabel, Equiv.sumAssoc_apply_inl_inl, varsToConstants]
      exact subst_constants.symm
    · simp
    · simp
  | func f ts ih =>
    simp only [constantsVarsEquivLeft_symm_apply] at ih ⊢
    simp only [subst, relabel, varsToConstants, ih]

/-- Restoring constants commutes with relabelling the bound positions of a term. -/
theorem constantsVarsEquivLeft_symm_relabel {m k : ℕ} (g : Fin m → Fin k)
    (t : L.Term ((γ ⊕ α) ⊕ Fin m)) :
    constantsVarsEquivLeft.symm (t.relabel (Sum.map id g)) =
      (constantsVarsEquivLeft.symm t).relabel (Sum.map id g) := by
  have h : (var ∘ Sum.map id g : (γ ⊕ α) ⊕ Fin m → L.Term ((γ ⊕ α) ⊕ Fin k)) =
      Sum.elim (var ∘ Sum.inl) fun i => var (Sum.inr (g i)) := by
    funext x
    rcases x with a | i <;> rfl
  rw [relabel_eq_subst, h, constantsVarsEquivLeft_symm_subst, relabel_eq_subst]
  congr 1
  funext x
  rcases x with a | i <;> rfl

/-- Relabelling along an injective map is injective. -/
theorem relabel_injective {g : α → β} (hg : Function.Injective g) :
    Function.Injective (relabel g : L.Term α → L.Term β) := by
  intro s t h
  induction s generalizing t with
  | var a =>
    cases t with
    | var b => exact congrArg var (hg (var.inj h))
    | func => cases h
  | func f ss ih =>
    cases t with
    | var => cases h
    | func f' ts =>
      obtain ⟨rfl, hf, hts⟩ := func.inj h
      cases hf
      exact congrArg (func f) (funext fun i ↦ ih i (congrFun (eq_of_heq hts) i))

/-- Two equations of terms are the same formula exactly when their left sides agree and their right
sides agree. -/
@[simp]
theorem equal_inj {s t s' t' : L.Term α} : s.equal t = s'.equal t' ↔ s = s' ∧ t = t' := by
  simp [Term.equal, Term.bdEqual, (relabel_injective Sum.inl_injective).eq_iff]

/-- A term is a relabelling along `g` exactly when all of its variables lie in the range of
`g`. -/
theorem exists_relabel_eq_iff [DecidableEq β] {g : α → β} {t : L.Term β} :
    (∃ s : L.Term α, s.relabel g = t) ↔ ∀ b ∈ t.varFinset, b ∈ Set.range g := by
  constructor
  · rintro ⟨s, rfl⟩
    induction s with
    | var a => simp
    | func f ss ih =>
      simp only [relabel, varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
        forall_exists_index]
      exact fun b i hb ↦ ih i b hb
  · intro h
    induction t with
    | var b =>
      obtain ⟨a, rfl⟩ := h b (by simp)
      exact ⟨var a, rfl⟩
    | func f ts ih =>
      choose s hs using fun i ↦ ih i fun b hb ↦ h b <| by
        simp only [varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hb⟩
      exact ⟨func f s, by simp [hs]⟩

/-- A variable `var b` is a relabelling along `g` exactly when `b` lies in the range of `g`. -/
theorem exists_relabel_var_iff {g : α → β} {b : β} :
    (∃ s : L.Term α, s.relabel g = var b) ↔ b ∈ Set.range g := by
  constructor
  · rintro ⟨s, hs⟩
    cases s with
    | var a => exact ⟨a, var.inj hs⟩
    | func _ _ => cases hs
  · rintro ⟨a, rfl⟩
    exact ⟨var a, rfl⟩

/-- A function application `func f ts` is a relabelling along `g` exactly when each argument
`ts i` is a relabelling along `g`. -/
theorem exists_relabel_func_iff {g : α → β} {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term β) :
    (∃ s : L.Term α, s.relabel g = func f ts) ↔
      ∀ i : Fin l, ∃ s : L.Term α, s.relabel g = ts i := by
  constructor
  · rintro ⟨s, hs⟩ i
    cases s with
    | var _ => cases hs
    | func f' fs =>
      simp only [relabel] at hs
      cases hs
      exact ⟨fs i, rfl⟩
  · intro h
    choose fs hfs using h
    exact ⟨func f fs, by simp [hfs]⟩

section Presentation

variable {J : Type*} [LinearOrder J] {n : ℕ}

/-- A finite tuple `ts` of terms over a linear order `J` is the relabelling of terms in bound
positions along the increasing enumeration of the variables of `ts`. -/
theorem exists_forall_relabel_eq_orderEmbOfFin (ts : Fin n → L.Term J) :
    ∃ σ : Fin n → L.Term (Empty ⊕ Fin (Finset.univ.biUnion fun i ↦ (ts i).varFinset).card),
      ∀ i, (σ i).relabel
        (Sum.elim Empty.elim ((Finset.univ.biUnion fun i ↦ (ts i).varFinset).orderEmbOfFin rfl)) =
          ts i := by
  set S := Finset.univ.biUnion fun i ↦ (ts i).varFinset
  choose σ hσ using fun i ↦
    (exists_relabel_eq_iff (g := Sum.elim Empty.elim (S.orderEmbOfFin rfl))).2 fun j hj ↦ by
    have : j ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hj⟩
    obtain ⟨l, hl⟩ := this
    exact ⟨Sum.inr l, hl⟩
  exact ⟨σ, hσ⟩

/-- **Presentations.** Every finite tuple of terms over a linear order `J` is the relabelling of a
tuple of terms in `k` bound positions along an increasing `k`-tuple of `J`. -/
theorem exists_forall_relabel_eq (ts : Fin n → L.Term J) :
    ∃ (k : ℕ) (u : Fin k ↪o J) (σ : Fin n → L.Term (Empty ⊕ Fin k)),
      ∀ i, (σ i).relabel (Sum.elim Empty.elim u) = ts i :=
  let ⟨σ, hσ⟩ := exists_forall_relabel_eq_orderEmbOfFin ts
  ⟨_, _, σ, hσ⟩

/-- The increasing enumeration of the variables of `ts` factors through every increasing tuple
along which `ts` is presented. -/
theorem exists_trans_eq_orderEmbOfFin {ts : Fin n → L.Term J} {k : ℕ} {u : Fin k ↪o J}
    {σ : Fin n → L.Term (Empty ⊕ Fin k)}
    (hσ : ∀ i, (σ i).relabel (Sum.elim Empty.elim u) = ts i) :
    ∃ a : Fin (Finset.univ.biUnion fun i ↦ (ts i).varFinset).card ↪o Fin k,
      a.trans u = (Finset.univ.biUnion fun i ↦ (ts i).varFinset).orderEmbOfFin rfl := by
  obtain ⟨a, -, ha⟩ := OrderEmbedding.exists_trans_eq_of_forall_mem_image u (H := Set.univ)
    ((Finset.univ.biUnion fun i ↦ (ts i).varFinset).orderEmbOfFin rfl) fun l ↦ by
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finset.orderEmbOfFin_mem _ rfl l)
      obtain ⟨x, hx⟩ := exists_relabel_eq_iff.1 ⟨σ i, hσ i⟩ _ hi
      rcases x with e | j
      exacts [e.elim, ⟨j, Set.mem_univ _, hx⟩]
  exact ⟨a, ha⟩

end Presentation

/-- Lift a substitution for bound positions past a quantifier: each substituted term has its
bound positions shifted by `Fin.castSucc`, and the newly quantified position goes to the new last
position. -/
def liftSubst {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k)) :
    Fin (m + 1) → L.Term (α ⊕ Fin (k + 1)) :=
  Fin.snoc (fun i => (σ i).relabel (Sum.map id Fin.castSucc)) (var (Sum.inr (Fin.last k)))

/-- A lifted substitution shifts the bound positions of each old substituted term. -/
@[simp]
theorem liftSubst_castSucc {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k)) (i : Fin m) :
    liftSubst σ i.castSucc = (σ i).relabel (Sum.map id Fin.castSucc) := by
  simp [liftSubst]

/-- A lifted substitution sends the newly quantified position to the new last position. -/
@[simp]
theorem liftSubst_last {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k)) :
    liftSubst σ (Fin.last m) = var (Sum.inr (Fin.last k)) := by
  simp [liftSubst]

/-- Lifting the identity bound-variable substitution gives the identity substitution at the next
binder level. -/
@[simp]
theorem liftSubst_var {m : ℕ} :
    liftSubst (fun i : Fin m => (var (Sum.inr i) : L.Term (α ⊕ Fin m))) =
      fun i => var (Sum.inr i) := by
  simpa [liftSubst, Fin.init_def] using
    Fin.snoc_init_self (fun i : Fin (m + 1) => (var (Sum.inr i) : L.Term (α ⊕ Fin (m + 1))))

/-- Lifting the bound-variable insertion `r.succAbove` past a binder inserts at
`r.castSucc`. -/
@[simp]
theorem liftSubst_var_succAbove {m : ℕ} (r : Fin (m + 1)) :
    liftSubst (fun i : Fin m => (var (Sum.inr (r.succAbove i)) : L.Term (α ⊕ Fin (m + 1)))) =
      fun i => var (Sum.inr (r.castSucc.succAbove i)) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [Fin.succAbove_castSucc_of_le r (Fin.last m) (Fin.le_last r)]
  | cast j => simp [Fin.castSucc_succAbove_castSucc]

/-- Lifting a term over `α ⊕ Fin n` by `k` at position `n` is relabelling its bound positions
along `Fin.castAdd k`. -/
theorem liftAt_self {n : ℕ} (k : ℕ) (t : L.Term (α ⊕ Fin n)) :
    t.liftAt k n = t.relabel (Sum.map id (Fin.castAdd k)) := by
  rw [liftAt]
  congr 1
  funext x
  rcases x with a | i <;> simp

/-- Lifting a term over `α ⊕ Fin n` by `1` at position `n` is relabelling its bound positions
along `Fin.castSucc`. -/
theorem liftAt_one_self {n : ℕ} (t : L.Term (α ⊕ Fin n)) :
    t.liftAt 1 n = t.relabel (Sum.map id Fin.castSucc) := by
  have h : (Fin.castAdd 1 : Fin n → Fin (n + 1)) = Fin.castSucc :=
    funext fun i => Fin.ext (by simp)
  rw [liftAt_self, h]

/-- Lifting a term by `d + 1` at `m` is lifting by `d` at `m` and then by `1` at `m + d`. -/
theorem liftAt_add_one {n : ℕ} (d m : ℕ) (t : L.Term (α ⊕ Fin n)) :
    t.liftAt (d + 1) m = (t.liftAt d m).liftAt 1 (m + d) := by
  rw [liftAt, liftAt, liftAt, relabel_relabel, Sum.map_comp_map, Function.comp_id]
  congr 1
  funext x
  rcases x with a | i
  · rfl
  · simp only [Sum.map_inr, Function.comp_apply]
    congr 1
    split_ifs with h₁ h₂ h₂
    · exact Fin.ext rfl
    · exact absurd (Nat.lt_of_lt_of_le h₁ (Nat.le_add_right m d)) h₂
    · exact absurd (by simpa [Nat.add_lt_add_iff_right] using h₂) h₁
    · exact Fin.ext (by simp [Nat.add_assoc])

/-- A bound variable `var (Sum.inr i)` is in the image of `Term.liftAt k n` exactly when
`i.val < n`. -/
theorem exists_liftAt_self_var_inr_iff {n k : ℕ} (i : Fin (n + k)) :
    (∃ t : L.Term (α ⊕ Fin n), t.liftAt k n = var (Sum.inr i)) ↔ i.val < n := by
  simp only [liftAt_self, exists_relabel_var_iff]
  constructor
  · rintro ⟨a | j, h⟩
    · cases h
    · have hji : j.castAdd k = i := by simpa using h
      exact hji ▸ j.isLt
  · intro hlt
    exact ⟨Sum.inr ⟨i.val, hlt⟩, by simp⟩

/-- A function application `func f ts` is in the image of `Term.liftAt n' m` exactly when each
argument `ts i` is. -/
theorem exists_liftAt_func_iff {n n' m l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term (α ⊕ Fin (n + n'))) :
    (∃ t : L.Term (α ⊕ Fin n), t.liftAt n' m = func f ts) ↔
      ∀ i : Fin l, ∃ t : L.Term (α ⊕ Fin n), t.liftAt n' m = ts i := by
  simpa only [liftAt] using exists_relabel_func_iff f ts

/-- Relabelling the free variables of a term commutes with `Term.liftAt`. -/
theorem relabel_liftAt {n : ℕ} (n' m : ℕ) (f : α → β) (t : L.Term (α ⊕ Fin n)) :
    (t.liftAt n' m).relabel (Sum.map f id) = (t.relabel (Sum.map f id)).liftAt n' m := by
  simp [liftAt, relabel_relabel, Sum.map_comp_map]

/-- Lifting a term over `Fin p ⊕ Fin n` by `1` at position `n` commutes with moving all
variables into bound slots via `Sum.inr ∘ finSumFinEquiv`. -/
theorem relabel_sumInr_finSumFinEquiv_liftAt_one {p n : ℕ} (t : L.Term (Fin p ⊕ Fin n)) :
    (t.liftAt 1 n).relabel
        (Sum.inr ∘ finSumFinEquiv : Fin p ⊕ Fin (n + 1) → β ⊕ Fin (p + n + 1)) =
      (t.relabel (Sum.inr ∘ finSumFinEquiv : Fin p ⊕ Fin n → β ⊕ Fin (p + n))).liftAt 1
        (p + n) := by
  rw [liftAt_one_self, liftAt_one_self, relabel_relabel, relabel_relabel]
  congr 1
  funext x
  cases x with
  | inl i => exact congrArg Sum.inr (Fin.ext (by simp [finSumFinEquiv_apply_left]))
  | inr j => exact congrArg Sum.inr (Fin.ext (by simp [finSumFinEquiv_apply_right]))

/-- Inserting a bound-variable slot at `r` via `Fin.succAbove` commutes with moving all
variables into bound slots via `Sum.inr ∘ finSumFinEquiv`. -/
theorem relabel_sumInr_finSumFinEquiv_subst_succAbove {p k : ℕ} (r : Fin (k + 1))
    (t : L.Term (Fin p ⊕ Fin k)) :
    (t.subst (Sum.elim (var ∘ Sum.inl) fun i => var (Sum.inr (r.succAbove i)))).relabel
        (Sum.inr ∘ finSumFinEquiv : Fin p ⊕ Fin (k + 1) → β ⊕ Fin (p + (k + 1))) =
      (t.relabel (Sum.inr ∘ finSumFinEquiv : Fin p ⊕ Fin k → β ⊕ Fin (p + k))).subst
        (Sum.elim (var ∘ Sum.inl) fun i => var (Sum.inr ((Fin.natAdd p r).succAbove i))) := by
  rw [relabel_subst, subst_relabel]
  congr 1
  funext x
  rcases x with j | i <;> simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.natAdd_succAbove_castAdd, Fin.natAdd_succAbove_natAdd]

/-- Substituting terms over `β` for the free variables and keeping the bound positions commutes
with `Term.liftAt`. -/
theorem subst_liftAt {n : ℕ} (n' m : ℕ) (f : α → L.Term β) (t : L.Term (α ⊕ Fin n)) :
    (t.liftAt n' m).subst (Sum.elim (relabel Sum.inl ∘ f) (var ∘ Sum.inr)) =
      (t.subst (Sum.elim (relabel Sum.inl ∘ f) (var ∘ Sum.inr))).liftAt n' m := by
  rw [liftAt, liftAt, relabel_sumMap_subst]

/-- Substituting a lifted bound substitution `liftSubst σ` into `t.liftAt 1 m` is the same as
substituting `σ` into `t` and lifting the result by `1` at position `k`. -/
theorem subst_liftAt_one_self_liftSubst {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k))
    (t : L.Term (α ⊕ Fin m)) :
    (t.liftAt 1 m).subst (Sum.elim (var ∘ Sum.inl) (liftSubst σ)) =
      (t.subst (Sum.elim (var ∘ Sum.inl) σ)).liftAt 1 k := by
  rw [liftAt_one_self, liftAt_one_self, subst_relabel, relabel_subst]
  congr 1
  funext x
  rcases x with a | i <;> simp

/-- Substituting a lifted bound substitution `liftSubst τ` into a lifted bound substitution
`liftSubst σ` is the lift of the composite bound substitution. -/
theorem subst_liftSubst_liftSubst {m k n : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k))
    (τ : Fin k → L.Term (α ⊕ Fin n)) :
    (fun i => (liftSubst σ i).subst (Sum.elim (var ∘ Sum.inl) (liftSubst τ))) =
      liftSubst fun i => (σ i).subst (Sum.elim (var ∘ Sum.inl) τ) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i =>
    simpa only [liftSubst_castSucc, ← liftAt_one_self] using
      subst_liftAt_one_self_liftSubst τ (σ i)

/-- Substituting terms over `β` for the free variables and keeping the bound positions commutes
with `liftSubst`. -/
theorem subst_liftSubst_sumElim_relabel_inl {m k : ℕ} (f : α → L.Term β)
    (σ : Fin m → L.Term (α ⊕ Fin k)) :
    (fun i => (liftSubst σ i).subst (Sum.elim (relabel Sum.inl ∘ f) (var ∘ Sum.inr))) =
      liftSubst fun i =>
        (σ i).subst (Sum.elim (relabel Sum.inl ∘ f) (var ∘ Sum.inr)) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i =>
    simpa only [liftSubst_castSucc] using
      (relabel_sumMap_subst f Fin.castSucc (σ i)).symm

end Term

namespace LHom

variable {L' : Language.{u', v'}}

/-- A language map commutes with substitution, acting on the substituted terms. -/
@[simp]
theorem onTerm_subst (g : L →ᴸ L') (t : L.Term α) (f : α → L.Term β) :
    g.onTerm (t.subst f) = (g.onTerm t).subst fun a => g.onTerm (f a) := by
  induction t with
  | var => rfl
  | func F ts ih => simp [ih]

end LHom

end FirstOrder.Language
