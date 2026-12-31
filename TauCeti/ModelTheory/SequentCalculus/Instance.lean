/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Complexity
public import TauCeti.ModelTheory.Substitution

/-!
# Instances and depth of first-order formulas

In Mathlib's first-order syntax, a formula `φ : L.BoundedFormula α k` has free variables in `α`
and `k` bound positions, the quantifier `∀'` binding the last one. The *instance* `φ.inst ts` of
`φ` at a tuple `ts : Fin k → L.Term α` replaces the bound positions by the terms and keeps the free
variables. Since bound variables are positions rather than names, no variable of the terms can be
captured, and no renaming is needed. Instances are the formulas that the quantifier rules of a
sequent calculus put into their premises: from `∀'φ` the left rule passes to `φ.inst ![t]`.

The *depth* of a formula counts nested implications and universal quantifiers, atomic formulas
and `⊥` having depth `0`. Since Mathlib defines negation, disjunction, conjunction and the
existential quantifier through implication, `⊥` and `∀'`, these connectives cost depth. Depth is
the measure on cut formulas that drives syntactic cut elimination; it is Gallier's degree of a
formula, adapted to these primitives.

This file computes the meaning, the free variables, the depth and the complexity class of an
instance, and shows that instances commute with substitution of terms for free variables. It also
defines the closure of a set of formulas under implication sides and universal instantiation, used
to state the subformula property of cut-free LK derivations.

## Main definitions

* `FirstOrder.Language.BoundedFormula.inst`: the instance of a formula at a tuple of terms.
* `FirstOrder.Language.BoundedFormula.depth`: the depth of a formula.
* `TauCeti.SequentCalculus.IsSubformulaInstance`: closure under implication sides and universal
  instantiation using `FirstOrder.Language.BoundedFormula.inst`.

## Main results

* `FirstOrder.Language.BoundedFormula.realize_inst`: an instance holds under an assignment exactly
  when the formula holds with the values of the terms at the bound positions.
* `FirstOrder.Language.BoundedFormula.realize_inst₁`: the same for an instance at a single term.
* `FirstOrder.Language.BoundedFormula.subst_inst`: substituting terms for the free variables of
  an instance gives the instance of the substituted formula at the substituted terms.
* `FirstOrder.Language.BoundedFormula.subst_inst₁`: the same for an instance at a single term.
* `FirstOrder.Language.BoundedFormula.subst_update_inst_var`: substituting in the instance of a
  formula at a variable that is not free in it, along a substitution updated at that variable.
* `FirstOrder.Language.BoundedFormula.mem_freeVarFinset_inst`: the free variables of an instance
  are those of the formula together with those of the terms at the bound positions that occur in
  the formula.
* `FirstOrder.Language.BoundedFormula.depth_inst`: an instance has the depth of the formula.
* `FirstOrder.Language.BoundedFormula.inst_eq_bot_iff`: an instance is `⊥` exactly when the formula
  is.
* `FirstOrder.Language.BoundedFormula.IsAtomic.inst`,
  `FirstOrder.Language.BoundedFormula.IsQF.inst`,
  `FirstOrder.Language.BoundedFormula.IsEqualityFree.inst`: instances of atomic, quantifier-free
  and equality-free formulas are atomic, quantifier-free and equality-free.
* `FirstOrder.Language.LHom.onFormula_inst`, `FirstOrder.Language.LHom.onFormula_inst_single`,
  `FirstOrder.Language.LHom.depth_onBoundedFormula` and `FirstOrder.Language.LHom.depth_onFormula`:
  a language map commutes with instances and keeps the depth.

* `TauCeti.SequentCalculus.IsSubformulaInstance.least`: the closure is contained in every
  predicate containing the seeds and closed under both operations.
* `TauCeti.SequentCalculus.IsSubformulaInstance.trans` and
  `TauCeti.SequentCalculus.IsSubformulaInstance.mono`: transport between seed sets.
* `IsSubformulaInstance.isSubformulaInstance_setOf_isSubformulaInstance_iff`:
  taking subformula instances of the closure adds no formulas.

## References

* Jean H. Gallier, *Logic for Computer Science: Foundations of Automatic Theorem Proving*, second
  edition, Dover, 2015, Definition 6.4.3 (the degree of a formula).
-/

public section

namespace FirstOrder.Language.BoundedFormula

variable {L : Language} {α β : Type*} {n k : ℕ}

/-! ### Instances -/

/-- The instance of a formula `φ` with `k` bound positions at a tuple `ts` of `k` terms: each bound
position `i` is replaced by the term `ts i`, and the free variables are kept. For one bound
position this is the formula usually written `φ[t]`. -/
def inst (φ : L.BoundedFormula α k) (ts : Fin k → L.Term α) : L.Formula α :=
  φ.toFormula.subst (Sum.elim Term.var ts)

theorem inst_def (φ : L.BoundedFormula α k) (ts : Fin k → L.Term α) :
    φ.inst ts = φ.toFormula.subst (Sum.elim Term.var ts) :=
  (rfl)

/-- An instance holds under an assignment exactly when the formula holds with the values of the
terms at the bound positions. -/
@[simp]
theorem realize_inst {M : Type*} [L.Structure M] (φ : L.BoundedFormula α k)
    (ts : Fin k → L.Term α) (v : α → M) :
    (φ.inst ts).Realize v ↔ φ.Realize v fun i => (ts i).realize v := by
  rw [inst_def, Formula.Realize, realize_subst, ← Formula.Realize, realize_toFormula]
  congr! with x

/-- An instance at a single term holds exactly when the formula holds with the value of the term at
its bound position. -/
theorem realize_inst₁ {M : Type*} [L.Structure M] (φ : L.BoundedFormula α 1) (t : L.Term α)
    (v : α → M) : (φ.inst ![t]).Realize v ↔ φ.Realize v ![t.realize v] := by
  rw [realize_inst]
  congr! with i
  rw [Subsingleton.elim i 0]
  simp

@[simp]
theorem inst_falsum (ts : Fin k → L.Term α) : (falsum : L.BoundedFormula α k).inst ts = falsum :=
  (rfl)

@[simp]
theorem inst_bot (ts : Fin k → L.Term α) : (⊥ : L.BoundedFormula α k).inst ts = ⊥ :=
  (rfl)

/-- The instance of an equation is the equation of the instances of its two terms. -/
@[simp]
theorem inst_bdEqual (t₁ t₂ : L.Term (α ⊕ Fin k)) (ts : Fin k → L.Term α) :
    (t₁.bdEqual t₂).inst ts =
      (t₁.subst (Sum.elim Term.var ts)).equal (t₂.subst (Sum.elim Term.var ts)) := by
  simp [inst_def, Term.bdEqual, Term.equal, Function.comp_def]

/-- The instance of an equation is the equation of the instances of its two terms. -/
@[simp]
theorem inst_equal (t₁ t₂ : L.Term (α ⊕ Fin k)) (ts : Fin k → L.Term α) :
    (equal t₁ t₂).inst ts =
      (t₁.subst (Sum.elim Term.var ts)).equal (t₂.subst (Sum.elim Term.var ts)) :=
  inst_bdEqual t₁ t₂ ts

/-- The instance of a relation atom applies the relation to the instances of its terms. -/
@[simp]
theorem inst_boundedFormula {l : ℕ} (R : L.Relations l) (us : Fin l → L.Term (α ⊕ Fin k))
    (ts : Fin k → L.Term α) :
    (R.boundedFormula us).inst ts = R.formula fun i => (us i).subst (Sum.elim Term.var ts) := by
  simp [inst_def, Relations.boundedFormula, Relations.formula, Function.comp_def]

/-- The instance of a relation atom applies the relation to the instances of its terms. -/
@[simp]
theorem inst_rel {l : ℕ} (R : L.Relations l) (us : Fin l → L.Term (α ⊕ Fin k))
    (ts : Fin k → L.Term α) :
    (rel R us).inst ts = R.formula fun i => (us i).subst (Sum.elim Term.var ts) :=
  inst_boundedFormula R us ts

@[simp]
theorem inst_imp (φ ψ : L.BoundedFormula α k) (ts : Fin k → L.Term α) :
    (φ.imp ψ).inst ts = (φ.inst ts).imp (ψ.inst ts) :=
  (rfl)

@[simp]
theorem inst_not (φ : L.BoundedFormula α k) (ts : Fin k → L.Term α) :
    φ.not.inst ts = (φ.inst ts).not :=
  (rfl)

@[simp]
theorem inst_top (ts : Fin k → L.Term α) : (⊤ : L.BoundedFormula α k).inst ts = ⊤ :=
  (rfl)

@[simp]
theorem inst_inf (φ ψ : L.BoundedFormula α k) (ts : Fin k → L.Term α) :
    (φ ⊓ ψ).inst ts = φ.inst ts ⊓ ψ.inst ts :=
  (rfl)

@[simp]
theorem inst_sup (φ ψ : L.BoundedFormula α k) (ts : Fin k → L.Term α) :
    (φ ⊔ ψ).inst ts = φ.inst ts ⊔ ψ.inst ts :=
  (rfl)

/-- Substituting terms for the free variables of an instance gives the instance of the
substituted formula at the substituted terms. -/
@[simp]
theorem subst_inst (φ : L.BoundedFormula α k) (ts : Fin k → L.Term α) (f : α → L.Term β) :
    (φ.inst ts).subst f = (φ.subst f).inst fun i => (ts i).subst f := by
  simp only [inst_def, toFormula_subst, subst_subst]
  congr 1
  funext x
  rcases x with a | i <;> simp [Function.comp_def]

/-- Substituting terms for the free variables of an instance at a single term gives the instance
of the substituted formula at the substituted term. -/
theorem subst_inst₁ (φ : L.BoundedFormula α 1) (t : L.Term α) (f : α → L.Term β) :
    (φ.inst ![t]).subst f = (φ.subst f).inst ![t.subst f] := by
  rw [subst_inst]
  congr 1
  funext i
  rw [Subsingleton.elim i 0]
  simp

/-- Substituting along a substitution updated at a variable `a` that is not free in `φ` sends the
instance of `φ` at `a` to the instance of the substituted formula at the new value of `a`. -/
theorem subst_update_inst_var [DecidableEq α] {φ : L.BoundedFormula α 1} {f : α → L.Term β}
    {a : α} (t : L.Term β) (h : a ∉ φ.freeVarFinset) :
    (φ.inst ![Term.var a]).subst (Function.update f a t) = (φ.subst f).inst ![t] := by
  rw [subst_inst₁, subst_update_of_notMem _ h]
  simp [Term.subst]

/-- The free variables of an instance are the free variables of the formula together with the
variables of the terms at those bound positions that occur in the formula, that is, become free
variables when the bound positions are opened. -/
theorem mem_freeVarFinset_inst [DecidableEq α] (φ : L.BoundedFormula α k)
    (ts : Fin k → L.Term α) {x : α} :
    x ∈ (φ.inst ts).freeVarFinset ↔
      x ∈ φ.freeVarFinset ∨ ∃ i, Sum.inr i ∈ φ.toFormula.freeVarFinset ∧ x ∈ (ts i).varFinset := by
  simp only [inst_def, freeVarFinset_subst, Finset.mem_biUnion, Sum.exists, Sum.elim_inl,
    Sum.elim_inr, Term.varFinset, Finset.mem_singleton, inl_mem_freeVarFinset_toFormula]
  exact or_congr ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨x, h, rfl⟩⟩ Iff.rfl

/-! ### Depth -/

/-- The depth of a formula: `0` for `⊥` and atomic formulas, one more than the larger depth of the
two sides for an implication, and one more than the depth of the body for a universal
quantifier. -/
def depth : ∀ {n}, L.BoundedFormula α n → ℕ
  | _, falsum => 0
  | _, equal _ _ => 0
  | _, rel _ _ => 0
  | _, imp φ ψ => max φ.depth ψ.depth + 1
  | _, all φ => φ.depth + 1

@[simp]
theorem depth_falsum : (falsum : L.BoundedFormula α n).depth = 0 :=
  (rfl)

@[simp]
theorem depth_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) : (equal t₁ t₂).depth = 0 :=
  (rfl)

@[simp]
theorem depth_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).depth = 0 :=
  (rfl)

@[simp]
theorem depth_bdEqual (t₁ t₂ : L.Term (α ⊕ Fin n)) : (t₁.bdEqual t₂).depth = 0 :=
  (rfl)

@[simp]
theorem depth_boundedFormula {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (R.boundedFormula ts).depth = 0 :=
  (rfl)

@[simp]
theorem depth_imp (φ ψ : L.BoundedFormula α n) : (φ.imp ψ).depth = max φ.depth ψ.depth + 1 :=
  (rfl)

@[simp]
theorem depth_all (φ : L.BoundedFormula α (n + 1)) : φ.all.depth = φ.depth + 1 :=
  (rfl)

@[simp]
theorem depth_bot : (⊥ : L.BoundedFormula α n).depth = 0 :=
  (rfl)

/-- Negation `¬φ`, which is `φ → ⊥`, adds one to the depth. -/
@[simp]
theorem depth_not (φ : L.BoundedFormula α n) : φ.not.depth = φ.depth + 1 := by
  simp [BoundedFormula.not]

@[simp]
theorem depth_top : (⊤ : L.BoundedFormula α n).depth = 1 := by
  simp [top_def]

/-- Disjunction `φ ⊔ ψ`, which is `¬φ → ψ`. -/
@[simp]
theorem depth_sup (φ ψ : L.BoundedFormula α n) :
    (φ ⊔ ψ).depth = max (φ.depth + 1) ψ.depth + 1 := by
  simp [sup_def]

/-- Conjunction `φ ⊓ ψ`, which is `¬(φ → ¬ψ)`. -/
@[simp]
theorem depth_inf (φ ψ : L.BoundedFormula α n) :
    (φ ⊓ ψ).depth = max φ.depth (ψ.depth + 1) + 2 := by
  simp [inf_def]

/-- The existential quantifier `∃'φ`, which is `¬∀'¬φ`, adds three to the depth. -/
@[simp]
theorem depth_ex (φ : L.BoundedFormula α (n + 1)) : φ.ex.depth = φ.depth + 3 := by
  simp [BoundedFormula.ex]

/-- Atomic formulas have depth `0`. -/
theorem IsAtomic.depth_eq_zero {φ : L.BoundedFormula α n} (h : φ.IsAtomic) : φ.depth = 0 := by
  cases h <;> simp

/-- Mapping the terms and relation symbols of a formula keeps its depth, provided the map applied
under each quantifier does. -/
theorem depth_mapTermRel {L' : Language} {g : ℕ → ℕ}
    (ft : ∀ n, L.Term (α ⊕ Fin n) → L'.Term (β ⊕ Fin (g n)))
    (fr : ∀ n, L.Relations n → L'.Relations n)
    (h : ∀ n, L'.BoundedFormula β (g (n + 1)) → L'.BoundedFormula β (g n + 1))
    (hh : ∀ n ψ, (h n ψ).depth = ψ.depth) (φ : L.BoundedFormula α n) :
    (φ.mapTermRel ft fr h).depth = φ.depth := by
  induction φ with
  | falsum => rfl
  | equal => rfl
  | rel => rfl
  | imp φ ψ ihφ ihψ => simp [mapTermRel, ihφ, ihψ]
  | all φ ih => simp [mapTermRel, hh, ih]

@[simp]
theorem depth_castLE {m : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m) :
    (φ.castLE h).depth = φ.depth := by
  induction φ generalizing n with
  | falsum => rfl
  | equal => rfl
  | rel => rfl
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih => simp [ih]

@[simp]
theorem depth_relabel {m : ℕ} (g : α → β ⊕ Fin m) (φ : L.BoundedFormula α n) :
    (φ.relabel g).depth = φ.depth :=
  depth_mapTermRel _ _ _ (fun _ _ => depth_castLE _ _) φ

@[simp]
theorem depth_subst (φ : L.BoundedFormula α n) (f : α → L.Term β) :
    (φ.subst f).depth = φ.depth := by
  rw [subst]
  apply depth_mapTermRel
  exact fun _ _ => rfl

@[simp]
theorem depth_toFormula (φ : L.BoundedFormula α n) : φ.toFormula.depth = φ.depth := by
  induction φ with
  | falsum => rfl
  | equal => rfl
  | rel => rfl
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih => simp [ih]

/-- An instance has the depth of the formula. -/
@[simp]
theorem depth_inst (φ : L.BoundedFormula α k) (ts : Fin k → L.Term α) :
    (φ.inst ts).depth = φ.depth := by
  simp [inst_def]

/-- An instance is `⊥` exactly when the formula is `⊥`. -/
@[simp]
theorem inst_eq_bot_iff {φ : L.BoundedFormula α k} {ts : Fin k → L.Term α} :
    φ.inst ts = ⊥ ↔ φ = ⊥ := by
  refine ⟨fun h => ?_, fun h => h ▸ inst_bot ts⟩
  cases φ with
  | falsum => rfl
  | equal => cases (inst_equal _ _ ts).symm.trans h
  | rel => cases (inst_rel _ _ ts).symm.trans h
  | imp | all => simpa using congrArg depth h

/-! ### Complexity classes of instances -/

/-- An instance of an atomic formula is atomic. -/
theorem IsAtomic.inst {φ : L.BoundedFormula α k} (h : φ.IsAtomic) (ts : Fin k → L.Term α) :
    (φ.inst ts).IsAtomic :=
  h.toFormula.subst _

/-- An instance of a quantifier-free formula is quantifier-free. -/
theorem IsQF.inst {φ : L.BoundedFormula α k} (h : φ.IsQF) (ts : Fin k → L.Term α) :
    (φ.inst ts).IsQF :=
  h.toFormula.subst _

/-- An instance of an equality-free formula is equality-free. -/
theorem IsEqualityFree.inst {φ : L.BoundedFormula α k} (h : φ.IsEqualityFree)
    (ts : Fin k → L.Term α) : (φ.inst ts).IsEqualityFree :=
  h.toFormula.subst _

end FirstOrder.Language.BoundedFormula

namespace FirstOrder.Language.LHom

variable {L L' : Language} {α : Type*} {k : ℕ} (g : L →ᴸ L')

/-- A language map sends an instance to the instance of the mapped formula at the mapped terms. -/
@[simp]
theorem onFormula_inst (φ : L.BoundedFormula α k) (ts : Fin k → L.Term α) :
    g.onFormula (φ.inst ts) = (g.onBoundedFormula φ).inst fun i => g.onTerm (ts i) := by
  rw [BoundedFormula.inst_def, BoundedFormula.inst_def, onFormula_subst, onFormula_toFormula]
  congr 1
  funext x
  cases x <;> rfl

/-- A language map sends the instance of a formula at a single term to the instance of the
mapped formula at the mapped term. Not a simp lemma: `onFormula_inst` already rewrites its
left-hand side. -/
theorem onFormula_inst_single (φ : L.BoundedFormula α 1) (t : L.Term α) :
    g.onFormula (φ.inst ![t]) = (g.onBoundedFormula φ).inst ![g.onTerm t] := by
  rw [onFormula_inst, Matrix.vec_single_eq_const, Matrix.vec_single_eq_const]

/-- A language map keeps the depth of a bounded formula. -/
@[simp]
theorem depth_onBoundedFormula (φ : L.BoundedFormula α k) :
    (g.onBoundedFormula φ).depth = φ.depth := by
  induction φ with
  | falsum => rfl
  | equal => rfl
  | rel => rfl
  | imp φ ψ ihφ ihψ => simp [onBoundedFormula, ihφ, ihψ]
  | all φ ih => simp [onBoundedFormula, ih]

/-- A language map keeps the depth of a formula. -/
@[simp]
theorem depth_onFormula (φ : L.Formula α) : (g.onFormula φ).depth = φ.depth :=
  depth_onBoundedFormula g φ

end FirstOrder.Language.LHom

namespace TauCeti.SequentCalculus

open FirstOrder Language BoundedFormula

variable {L : Language}

/-- `IsSubformulaInstance S` is the least predicate containing `S` closed under taking either
side of an implication and instantiating the body of a universal formula at any term. -/
inductive IsSubformulaInstance {α : Type*} (S : Set (L.Formula α)) : L.Formula α → Prop
  /-- Each formula of `S` is a subformula instance of `S`. -/
  | mem {φ} : φ ∈ S → IsSubformulaInstance S φ
  /-- Take the antecedent of a subformula instance `φ → ψ`. -/
  | imp_left {φ ψ : L.Formula α} : IsSubformulaInstance S (φ.imp ψ) → IsSubformulaInstance S φ
  /-- Take the consequent of a subformula instance `φ → ψ`. -/
  | imp_right {φ ψ : L.Formula α} : IsSubformulaInstance S (φ.imp ψ) → IsSubformulaInstance S ψ
  /-- Instantiate the body of a subformula instance `∀′φ` at a term `t`. -/
  | all_inst {φ : L.BoundedFormula α 1} (t : L.Term α) :
      IsSubformulaInstance S φ.all → IsSubformulaInstance S (φ.inst ![t])

/-- A predicate containing `S` and closed under implication projections and universal
instantiation contains every subformula instance of `S`. -/
theorem IsSubformulaInstance.least {α : Type*} {S : Set (L.Formula α)}
    {P : L.Formula α → Prop} (hS : ∀ ⦃φ⦄, φ ∈ S → P φ)
    (hImpLeft : ∀ ⦃φ ψ : L.Formula α⦄, P (φ.imp ψ) → P φ)
    (hImpRight : ∀ ⦃φ ψ : L.Formula α⦄, P (φ.imp ψ) → P ψ)
    (hAll : ∀ ⦃φ : L.BoundedFormula α 1⦄ (t : L.Term α), P φ.all → P (φ.inst ![t]))
    {φ : L.Formula α} (hφ : IsSubformulaInstance S φ) : P φ := by
  induction hφ with
  | mem h => exact hS h
  | imp_left _ ih => exact hImpLeft ih
  | imp_right _ ih => exact hImpRight ih
  | all_inst t _ ih => exact hAll t ih

namespace IsSubformulaInstance

variable {α : Type*} {S T : Set (L.Formula α)} {φ : L.Formula α}

/-- If each seed in `S` is a subformula instance of `T`, then so is every subformula instance
of `S`. -/
theorem trans (hφ : IsSubformulaInstance S φ) (hST : S ⊆ {ψ | IsSubformulaInstance T ψ}) :
    IsSubformulaInstance T φ :=
  least (P := IsSubformulaInstance T) (fun _ h => hST h)
    (fun _ _ h => h.imp_left) (fun _ _ h => h.imp_right) (fun _ t h => h.all_inst t) hφ

/-- Enlarging the seed set preserves subformula instances. -/
theorem mono (hφ : IsSubformulaInstance S φ) (hST : S ⊆ T) : IsSubformulaInstance T φ :=
  hφ.trans fun _ h => .mem (hST h)

/-- Taking subformula instances of subformula instances adds no formulas. -/
@[simp]
theorem isSubformulaInstance_setOf_isSubformulaInstance_iff :
    IsSubformulaInstance {ψ | IsSubformulaInstance S ψ} φ ↔ IsSubformulaInstance S φ :=
  ⟨fun h => h.trans Set.Subset.rfl, fun h => .mem h⟩

end IsSubformulaInstance

end TauCeti.SequentCalculus
