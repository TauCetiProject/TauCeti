/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.FreeVarSupport
public import TauCeti.ModelTheory.Term.Substitution

/-!
# Substitution in first-order formulas

Mathlib's `FirstOrder.Language.BoundedFormula.subst` replaces the free variables of a bounded
formula by terms and leaves its bound variables alone. This file records how it composes with
itself and with `FirstOrder.Language.BoundedFormula.toFormula`, which turns the bound positions in
scope into free variables, and computes the free variables of a substituted, relabelled or opened
formula.

The free-variable computations are transported from the infinitary free-variable support along
the embedding `FirstOrder.Language.BoundedFormula.toInf`, where substitution and relabelling are
already computed. Finally, a language map `g : L →ᴸ L'` commutes with relabelling, opening and
substitution and keeps the free variables of a formula; this is what carries derivations of a proof
system along `g`.

## Main results

* `FirstOrder.Language.BoundedFormula.subst_falsum`, `subst_equal`, `subst_rel`, `subst_imp` and
  `subst_all`: substitution on each constructor.
* `FirstOrder.Language.BoundedFormula.subst_not`, `subst_bot`, `subst_top`, `subst_inf`,
  `subst_sup` and `subst_ex`: substitution on Mathlib's defined connectives.
* `FirstOrder.Language.BoundedFormula.subst_var`: substituting each free variable by itself.
* `FirstOrder.Language.BoundedFormula.subst_congr`: substitutions agreeing on the free variables
  of a formula agree on the formula; `subst_update_of_notMem` is the case of an update at a
  variable that is not free.
* `FirstOrder.Language.Formula.subst_equal`: substitution into an equation of terms.
* `FirstOrder.Language.BoundedFormula.subst_subst`: two substitutions compose to one.
* `FirstOrder.Language.BoundedFormula.relabel_subst_eq_subst_relabel`: substitution commutes with
  relabelling when the two agree on each variable.
* `FirstOrder.Language.BoundedFormula.subst_castLE`,
  `FirstOrder.Language.BoundedFormula.subst_liftAt`: substitution commutes with `castLE` and
  `liftAt`.
* `FirstOrder.Language.BoundedFormula.toFormula_subst`: opening the bound positions of a
  substituted formula is substituting in the opened formula.
* `FirstOrder.Language.BoundedFormula.freeVarFinset_subst`: the free variables after a
  substitution are the variables of the terms substituted for the free variables.
* `FirstOrder.Language.BoundedFormula.mem_freeVarFinset_relabel`: the free variables after a
  relabelling.
* `FirstOrder.Language.BoundedFormula.exists_forall_notMem_freeVarFinset`: a finite set of
  formulas over infinitely many variables leaves a variable free in none of them.
* `FirstOrder.Language.BoundedFormula.inl_mem_freeVarFinset_toFormula`: opening the bound
  positions keeps the free variables, as the left summand.
* `FirstOrder.Language.LHom.onBoundedFormula_relabel`,
  `FirstOrder.Language.LHom.onFormula_relabel`,
  `FirstOrder.Language.LHom.onFormula_toFormula`,
  `FirstOrder.Language.LHom.onBoundedFormula_subst` and
  `FirstOrder.Language.LHom.onFormula_subst`: a language map commutes with relabelling,
  opening the bound positions and substitution.
* `FirstOrder.Language.LHom.freeVarFinset_onBoundedFormula` and
  `FirstOrder.Language.LHom.freeVarFinset_onFormula`: a language map keeps the free variables.
-/

public section

namespace FirstOrder.Language.BoundedFormula

variable {L : Language} {α β γ : Type*} {n : ℕ}

/-! ### Constructor and connective equations -/

@[simp]
theorem subst_falsum (f : α → L.Term β) : (falsum : L.BoundedFormula α n).subst f = falsum :=
  (rfl)

@[simp]
theorem subst_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) (f : α → L.Term β) :
    (equal t₁ t₂).subst f =
      equal (t₁.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr)))
        (t₂.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr))) :=
  (rfl)

@[simp]
theorem subst_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n))
    (f : α → L.Term β) :
    (rel R ts).subst f =
      rel R fun i => (ts i).subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr)) :=
  (rfl)

@[simp]
theorem subst_imp (φ ψ : L.BoundedFormula α n) (f : α → L.Term β) :
    (φ.imp ψ).subst f = (φ.subst f).imp (ψ.subst f) :=
  (rfl)

@[simp]
theorem subst_all (φ : L.BoundedFormula α (n + 1)) (f : α → L.Term β) :
    φ.all.subst f = (φ.subst f).all :=
  (rfl)

@[simp]
theorem subst_not (φ : L.BoundedFormula α n) (f : α → L.Term β) :
    φ.not.subst f = (φ.subst f).not :=
  (rfl)

@[simp]
theorem subst_bot (f : α → L.Term β) : (⊥ : L.BoundedFormula α n).subst f = ⊥ :=
  (rfl)

@[simp]
theorem subst_top (f : α → L.Term β) : (⊤ : L.BoundedFormula α n).subst f = ⊤ :=
  (rfl)

@[simp]
theorem subst_inf (φ ψ : L.BoundedFormula α n) (f : α → L.Term β) :
    (φ ⊓ ψ).subst f = φ.subst f ⊓ ψ.subst f :=
  (rfl)

@[simp]
theorem subst_sup (φ ψ : L.BoundedFormula α n) (f : α → L.Term β) :
    (φ ⊔ ψ).subst f = φ.subst f ⊔ ψ.subst f :=
  (rfl)

@[simp]
theorem subst_ex (φ : L.BoundedFormula α (n + 1)) (f : α → L.Term β) :
    φ.ex.subst f = (φ.subst f).ex :=
  (rfl)

/-! ### Composition laws -/

/-- Substituting each free variable by itself leaves a formula unchanged. -/
@[simp]
theorem subst_var (φ : L.BoundedFormula α n) : φ.subst Term.var = φ := by
  -- Under the bound positions, the term map is the identity, so this is `mapTermRel_id_id_id`.
  have h : (fun k (t : L.Term (α ⊕ Fin k)) =>
      t.subst (Sum.elim (Term.relabel Sum.inl ∘ Term.var) (Term.var ∘ Sum.inr))) =
        fun _ => id := by
    funext k t
    rw [show (Sum.elim (Term.relabel Sum.inl ∘ Term.var) (Term.var ∘ Sum.inr) :
        α ⊕ Fin k → L.Term (α ⊕ Fin k)) = Term.var from
          funext fun x => by rcases x with a | i <;> rfl,
      Term.subst_var]
    rfl
  simp only [subst, h, mapTermRel_id_id_id]

/-- Two substitutions that agree on the free variables of a formula agree on the formula. -/
theorem subst_congr [DecidableEq α] {φ : L.BoundedFormula α n} {f g : α → L.Term β}
    (h : ∀ a ∈ φ.freeVarFinset, f a = g a) : φ.subst f = φ.subst g := by
  -- On a term under the bound positions, the substitutions agree on the left variables.
  have ht {k : ℕ} (t : L.Term (α ⊕ Fin k)) (ht : ∀ a ∈ t.varFinsetLeft, f a = g a) :
      t.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr)) =
        t.subst (Sum.elim (Term.relabel Sum.inl ∘ g) (Term.var ∘ Sum.inr)) := by
    refine Term.subst_congr fun x hx => ?_
    rcases x with a | i
    · simp [ht a (Term.mem_varFinsetLeft_iff.2 hx)]
    · rfl
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [freeVarFinset, Finset.mem_union] at h
    simp only [subst_equal]
    rw [ht t₁ fun a ha => h a (Or.inl ha), ht t₂ fun a ha => h a (Or.inr ha)]
  | rel R ts =>
    simp only [freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
    simp only [subst_rel]
    congr 1
    funext i
    exact ht (ts i) fun a ha => h a ⟨i, ha⟩
  | imp φ ψ ihφ ihψ =>
    simp only [freeVarFinset, Finset.mem_union] at h
    rw [subst_imp, subst_imp, ihφ fun a ha => h a (Or.inl ha), ihψ fun a ha => h a (Or.inr ha)]
  | all φ ih => rw [subst_all, subst_all, ih h]

/-- Two successive substitutions of terms for the free variables are one substitution, by the
substituted terms. -/
@[simp]
theorem subst_subst (φ : L.BoundedFormula α n) (f : α → L.Term β) (g : β → L.Term γ) :
    (φ.subst f).subst g = φ.subst fun a => (f a).subst g := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [subst_equal, Term.subst_subst]
    congr 2 <;> funext x <;> rcases x with a | i <;> simp [Function.comp_def]
  | rel R ts =>
    simp only [subst_rel, Term.subst_subst]
    congr 2
    funext j
    congr 1
    funext x
    rcases x with a | i <;> simp [Function.comp_def]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih => simp [ih]

/-- Substitution commutes with relabelling: substituting `F` and then relabelling along `g` is
relabelling along `g'` and then substituting `F'`, provided the two agree on each variable. A
variable that `g'` sends to a new bound position `j` must be sent by `F` to a term that `g`
relabels to that bound position. -/
theorem relabel_subst_eq_subst_relabel {δ ε γ' : Type*} {m : ℕ} (F : γ → L.Term δ)
    (g : δ → ε ⊕ Fin m) (g' : γ → γ' ⊕ Fin m) (F' : γ' → L.Term ε)
    (h : ∀ c, (F c).relabel g =
      Sum.elim (fun c' => (F' c').relabel Sum.inl) (fun j => Term.var (Sum.inr j)) (g' c)) :
    ∀ {k} (χ : L.BoundedFormula γ k), (χ.subst F).relabel g = (χ.relabel g').subst F' := by
  intro k χ
  induction χ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [subst, relabel, mapTermRel, Term.relabel_subst_eq_subst_relabel F g g' F' h]
  | rel R ts =>
    simp only [subst, relabel, mapTermRel, Term.relabel_subst_eq_subst_relabel F g g' F' h]
  | imp φ ψ ihφ ihψ => rw [subst_imp, relabel_imp, relabel_imp, subst_imp, ihφ, ihψ]
  | all φ ih => rw [subst_all, relabel_all, relabel_all, subst_all, ih]

/-- Substituting terms for the free variables commutes with enlarging the bound-variable count. -/
@[simp]
theorem subst_castLE {m : ℕ} (h : n ≤ m) (φ : L.BoundedFormula α n) (f : α → L.Term β) :
    (φ.castLE h).subst f = (φ.subst f).castLE h := by
  induction φ generalizing m with
  | falsum => rfl
  | equal t₁ t₂ => simp only [castLE, subst_equal, ← Term.relabel_sumMap_subst]
  | rel R ts =>
    simp only [castLE, subst_rel]
    exact congrArg (rel R) (funext fun i ↦ (Term.relabel_sumMap_subst f (Fin.castLE h) (ts i)).symm)
  | imp φ ψ ihφ ihψ => simp only [castLE, subst_imp, ihφ, ihψ]
  | all φ ih => simp only [castLE, subst_all, ih]

/-- Substituting terms for the free variables commutes with shifting bound variables. -/
@[simp]
theorem subst_liftAt (n' m : ℕ) (φ : L.BoundedFormula α n) (f : α → L.Term β) :
    (φ.liftAt n' m).subst f = (φ.subst f).liftAt n' m := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp only [liftAt, mapTermRel, subst_equal, Term.subst_liftAt]
  | rel R ts => simp only [liftAt, mapTermRel, subst_rel, Term.subst_liftAt]
  | imp φ ψ ihφ ihψ =>
    change ((φ.liftAt n' m).imp (ψ.liftAt n' m)).subst f =
      ((φ.subst f).liftAt n' m).imp ((ψ.subst f).liftAt n' m)
    rw [subst_imp, ihφ, ihψ]
  | all φ ih =>
    change ((φ.liftAt n' m).castLE _).all.subst f = (((φ.subst f).liftAt n' m).castLE _).all
    rw [subst_all, subst_castLE, ih]

/-- Opening the bound positions of a substituted formula is substituting in the opened formula,
with the bound positions kept as variables. -/
@[simp]
theorem toFormula_subst (φ : L.BoundedFormula α n) (f : α → L.Term β) :
    (φ.subst f).toFormula =
      φ.toFormula.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr)) := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp [Term.equal, Term.bdEqual, Function.comp_def]
  | rel R ts => simp [Relations.formula, Relations.boundedFormula, Function.comp_def]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    rw [subst_all, toFormula, toFormula, ih, subst_all, relabel_subst_eq_subst_relabel _ _ _
      (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr))]
    rintro (a | i)
    · simp [Function.comp_def, Term.relabel_relabel]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- The free variables of a substituted formula are the variables of the terms substituted for
its free variables. -/
@[simp]
theorem freeVarFinset_subst [DecidableEq α] [DecidableEq β] (φ : L.BoundedFormula α n)
    (f : α → L.Term β) :
    (φ.subst f).freeVarFinset = φ.freeVarFinset.biUnion fun a => (f a).varFinset := by
  apply Finset.coe_injective
  rw [← freeVarSupport_toInf (ι := Empty), ← TauCeti.BoundedFormulaInf.subst_toInf,
    TauCeti.BoundedFormulaInf.freeVarSupport_subst, freeVarSupport_toInf, Finset.coe_biUnion]

/-- A free variable of a relabelled formula is the left value of the relabelling at a free
variable of the formula. -/
@[simp]
theorem mem_freeVarFinset_relabel [DecidableEq α] [DecidableEq β] {m : ℕ} (g : α → β ⊕ Fin m)
    (φ : L.BoundedFormula α n) {b : β} :
    b ∈ (φ.relabel g).freeVarFinset ↔ ∃ a ∈ φ.freeVarFinset, g a = Sum.inl b := by
  rw [← Finset.mem_coe, ← freeVarSupport_toInf (ι := Empty),
    ← TauCeti.BoundedFormulaInf.relabel_toInf, TauCeti.BoundedFormulaInf.freeVarSupport_relabel,
    freeVarSupport_toInf]
  simp

/-- Updating a substitution at a variable that is not free in a formula does not change the result
of substituting in that formula. -/
theorem subst_update_of_notMem [DecidableEq α] {φ : L.BoundedFormula α n} {f : α → L.Term β}
    {a : α} (t : L.Term β) (h : a ∉ φ.freeVarFinset) :
    φ.subst (Function.update f a t) = φ.subst f :=
  subst_congr fun _ hb => Function.update_of_ne (ne_of_mem_of_not_mem hb h) _ _

/-- A finite set of formulas over an infinite type of variables leaves some variable free in none
of them. -/
theorem exists_forall_notMem_freeVarFinset [DecidableEq α] [Infinite α]
    (s : Finset (L.BoundedFormula α n)) : ∃ a, ∀ φ ∈ s, a ∉ φ.freeVarFinset := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (s.biUnion freeVarFinset)
  exact ⟨a, fun φ hφ h => ha (Finset.mem_biUnion.2 ⟨φ, hφ, h⟩)⟩

/-- Opening the bound positions of a formula keeps its free variables, as the left summand. -/
@[simp]
theorem inl_mem_freeVarFinset_toFormula [DecidableEq α] (φ : L.BoundedFormula α n) {a : α} :
    Sum.inl a ∈ φ.toFormula.freeVarFinset ↔ a ∈ φ.freeVarFinset := by
  induction φ with
  | falsum => simp
  | equal t₁ t₂ =>
    simp only [toFormula, Term.equal, Term.bdEqual, freeVarFinset, Finset.mem_union,
      Term.mem_varFinsetLeft_relabel]
    simp [Term.mem_varFinsetLeft_iff]
  | rel R ts =>
    simp only [toFormula, Relations.formula, Relations.boundedFormula, freeVarFinset,
      Finset.mem_biUnion, Term.mem_varFinsetLeft_relabel]
    simp [Term.mem_varFinsetLeft_iff]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    simp only [toFormula, freeVarFinset, mem_freeVarFinset_relabel]
    constructor
    · rintro ⟨x | i, hx, h⟩
      · simp only [Sum.elim_inl, Function.comp_apply, Sum.inl.injEq] at h
        exact (ih.1 (h ▸ hx))
      · revert h
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    · intro ha
      exact ⟨Sum.inl a, ih.2 ha, rfl⟩

end FirstOrder.Language.BoundedFormula

namespace FirstOrder.Language.Formula

variable {L : Language} {α β : Type*}

/-- Substituting terms for the free variables of an equation of terms substitutes in both
sides. -/
@[simp]
theorem subst_equal (t₁ t₂ : L.Term α) (f : α → L.Term β) :
    (t₁.equal t₂).subst f = (t₁.subst f).equal (t₂.subst f) := by
  simp [Term.equal, Term.bdEqual, Function.comp_def]

end FirstOrder.Language.Formula

namespace FirstOrder.Language.LHom

variable {L L' : Language} {α β : Type*} (g : L →ᴸ L')

/-- A language map commutes with relabelling the variables of a formula. -/
@[simp]
theorem onBoundedFormula_relabel {m : ℕ} (f : α → β ⊕ Fin m) {k : ℕ}
    (φ : L.BoundedFormula α k) :
    g.onBoundedFormula (φ.relabel f) = (g.onBoundedFormula φ).relabel f :=
  BoundedFormula.toInf_injective (ι := Empty) (by
    rw [← onBoundedFormulaInf_toInf, ← TauCeti.BoundedFormulaInf.relabel_toInf,
      onBoundedFormulaInf_relabel, onBoundedFormulaInf_toInf,
      TauCeti.BoundedFormulaInf.relabel_toInf])

/-- A language map commutes with relabelling the free variables of a formula. -/
@[simp]
theorem onFormula_relabel (f : α → β) (φ : L.Formula α) :
    g.onFormula (φ.relabel f) = (g.onFormula φ).relabel f :=
  onBoundedFormula_relabel g _ φ

/-- A language map commutes with turning the bound positions of a formula into free variables. -/
@[simp]
theorem onFormula_toFormula {k : ℕ} (φ : L.BoundedFormula α k) :
    g.onFormula φ.toFormula = (g.onBoundedFormula φ).toFormula :=
  BoundedFormula.toInf_injective (ι := Empty) (by
    rw [onFormula, ← onBoundedFormulaInf_toInf, ← BoundedFormulaInf.toFormula_toInf,
      onBoundedFormulaInf_toFormula, onBoundedFormulaInf_toInf,
      BoundedFormulaInf.toFormula_toInf])

/-- A language map commutes with substitution of terms for the free variables of a formula,
acting on the substituted terms. -/
@[simp]
theorem onBoundedFormula_subst {k : ℕ} (φ : L.BoundedFormula α k) (f : α → L.Term β) :
    g.onBoundedFormula (φ.subst f) = (g.onBoundedFormula φ).subst fun a => g.onTerm (f a) :=
  BoundedFormula.toInf_injective (ι := Empty) (by
    rw [← onBoundedFormulaInf_toInf, ← TauCeti.BoundedFormulaInf.subst_toInf,
      onBoundedFormulaInf_subst, onBoundedFormulaInf_toInf,
      TauCeti.BoundedFormulaInf.subst_toInf])

/-- A language map commutes with substitution of terms for the free variables of a formula,
acting on the substituted terms. -/
@[simp]
theorem onFormula_subst (φ : L.Formula α) (f : α → L.Term β) :
    g.onFormula (φ.subst f) = (g.onFormula φ).subst fun a => g.onTerm (f a) :=
  onBoundedFormula_subst g φ f

/-- A language map preserves the free variables of a bounded formula. -/
@[simp]
theorem freeVarFinset_onBoundedFormula [DecidableEq α] {k : ℕ} (φ : L.BoundedFormula α k) :
    (g.onBoundedFormula φ).freeVarFinset = φ.freeVarFinset :=
  Finset.coe_injective (by
    rw [← BoundedFormula.freeVarSupport_toInf (ι := Empty), ← onBoundedFormulaInf_toInf,
      freeVarSupport_onBoundedFormulaInf, BoundedFormula.freeVarSupport_toInf])

/-- A language map preserves the free variables of a formula. -/
@[simp]
theorem freeVarFinset_onFormula [DecidableEq α] (φ : L.Formula α) :
    (g.onFormula φ).freeVarFinset = φ.freeVarFinset :=
  freeVarFinset_onBoundedFormula g φ

end FirstOrder.Language.LHom
