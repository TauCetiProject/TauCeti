/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Semantics
import Mathlib.Tactic.FinCases
public import TauCeti.ModelTheory.Complexity
public import TauCeti.ModelTheory.SetTheory
public import TauCeti.ModelTheory.Syntax

/-!
# The Δ₀ formulas of set theory

A formula of set theory is `Δ₀` when each of its quantifiers is bounded by membership in a set:
it is built from atomic formulas and `⊥` by implication and by the bounded universal quantifier
`∀ x ∈ t, φ`. The bounded existential quantifier `∃ x ∈ t, φ`, negation, conjunction,
disjunction and the biconditional are then derived. The truth of a `Δ₀` formula only depends on
the transitive closure of its parameters. A `Δ₀` formula has the same truth value in a structure
and in an end extension of it, a larger structure in which the elements of the smaller one have no
new members (`FirstOrder.Language.BoundedFormula.IsDeltaZero.realize_embedding`). So `Δ₀` formulas
are absolute between a transitive set and the universe of sets
(`FirstOrder.Language.BoundedFormula.IsDeltaZero.realize_val_comp`), and between the universe and a
Boolean-valued universe for the canonical names of ground sets
(`TauCeti.Forcing.BName.truth_eq_ite_of_isDeltaZero`).

Mathlib's `FirstOrder.Language.BoundedFormula` records the number of bound variables in its type;
this does not mean that its quantifiers are bounded by membership. The bounded quantifiers are the
formulas `FirstOrder.Language.BoundedFormula.allMem` and `FirstOrder.Language.BoundedFormula.exMem`,
which quantify over the members of the set denoted by a term in which the new variable does not
occur.

## Main declarations

* `FirstOrder.Language.BoundedFormula.allMem`: the bounded universal quantifier `∀ x ∈ t, φ`.
* `FirstOrder.Language.BoundedFormula.exMem`: the bounded existential quantifier `∃ x ∈ t, φ`.
* `FirstOrder.Language.BoundedFormula.IsDeltaZero`: the `Δ₀` formulas of set theory.
* `FirstOrder.Language.BoundedFormula.realize_allMem`,
  `FirstOrder.Language.BoundedFormula.realize_exMem`: the meaning of the bounded quantifiers in a
  structure for the language of set theory.
* Closure rules: quantifier-free formulas are `Δ₀`
  (`FirstOrder.Language.BoundedFormula.IsQF.isDeltaZero`), and the `Δ₀` formulas are closed under
  the propositional connectives, the bounded quantifiers, substitution of terms for free
  variables (`FirstOrder.Language.BoundedFormula.IsDeltaZero.subst`), relabelling of the free
  variables (`FirstOrder.Language.BoundedFormula.IsDeltaZero.relabel`), shifting bound variables
  (`FirstOrder.Language.BoundedFormula.IsDeltaZero.liftAt`), and turning bound
  positions into free variables (`FirstOrder.Language.BoundedFormula.IsDeltaZero.toFormula`), with
  the converse statements
  `FirstOrder.Language.BoundedFormula.isDeltaZero_imp_iff`,
  `FirstOrder.Language.BoundedFormula.isDeltaZero_allMem_iff` and their companions.
* `FirstOrder.Language.BoundedFormula.IsDeltaZero.realize_embedding`: absoluteness of `Δ₀`
  formulas for end extensions.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 12 (`Δ₀` formulas
  and their absoluteness for transitive models).
-/

public section

namespace FirstOrder

namespace Language

namespace BoundedFormula

variable {α : Type*} {n : ℕ}

/-! ### Bounded quantifiers -/

/-- The bounded universal quantifier `∀ x ∈ t, φ`: the new bound variable `x` is the last one
of `φ`, and the bound `t` is a term of the outer context, so `x` does not occur in it. -/
def allMem (φ : Language.set.BoundedFormula α (n + 1)) (t : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  ((mem.boundedFormula₂ (Term.var (Sum.inr (Fin.last n)))
    (t.relabel (Sum.map id Fin.castSucc))).imp φ).all

/-- The bounded existential quantifier `∃ x ∈ t, φ`, written as `¬ ∀ x ∈ t, ¬ φ`. -/
def exMem (φ : Language.set.BoundedFormula α (n + 1)) (t : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  (φ.not.allMem t).not

theorem allMem_def (φ : Language.set.BoundedFormula α (n + 1))
    (t : Language.set.Term (α ⊕ Fin n)) :
    φ.allMem t = ((mem.boundedFormula₂ (Term.var (Sum.inr (Fin.last n)))
      (t.relabel (Sum.map id Fin.castSucc))).imp φ).all :=
  (rfl)

theorem exMem_def (φ : Language.set.BoundedFormula α (n + 1))
    (t : Language.set.Term (α ⊕ Fin n)) :
    φ.exMem t = (φ.not.allMem t).not :=
  (rfl)

/-- Substituting terms for the free variables of `∀ x ∈ t, φ` substitutes them in `φ` and in the
bound `t`. -/
@[simp]
theorem subst_allMem {β : Type*} (φ : Language.set.BoundedFormula α (n + 1))
    (t : Language.set.Term (α ⊕ Fin n)) (f : α → Language.set.Term β) :
    (φ.allMem t).subst f =
      (φ.subst f).allMem (t.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr))) := by
  rw [← Term.var_toVar t]
  simp only [allMem_def, subst, mapTermRel, Relations.boundedFormula₂, Relations.boundedFormula]
  refine congrArg all (congrArg (imp · _) (congrArg (rel mem) (funext fun i ↦ ?_)))
  -- The new bound variable is unchanged, and the bound `t` is a variable of the outer context.
  fin_cases i
  · rfl
  · rcases t.toVar with a | i
    · simp [Term.relabel_relabel, Function.comp_def]
    · rfl

/-- Substituting terms for the free variables of `∃ x ∈ t, φ` substitutes them in `φ` and in the
bound `t`. -/
@[simp]
theorem subst_exMem {β : Type*} (φ : Language.set.BoundedFormula α (n + 1))
    (t : Language.set.Term (α ⊕ Fin n)) (f : α → Language.set.Term β) :
    (φ.exMem t).subst f =
      (φ.subst f).exMem (t.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr))) :=
  congrArg BoundedFormula.not (subst_allMem φ.not t f)

section Realize

variable {M : Type*} [Language.set.Structure M] {φ : Language.set.BoundedFormula α (n + 1)}
  {t : Language.set.Term (α ⊕ Fin n)} {v : α → M} {xs : Fin n → M}

/-- `∀ x ∈ t, φ` holds when `φ` holds of every member of the value of `t`. -/
@[simp]
theorem realize_allMem :
    (φ.allMem t).Realize v xs ↔
      ∀ y, Structure.RelMap mem ![y, t.realize (Sum.elim v xs)] → φ.Realize v (Fin.snoc xs y) := by
  simp only [allMem_def, realize_all, realize_imp, realize_rel₂, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, Term.realize_relabel, Sum.elim_comp_map, Function.comp_id,
    Fin.snoc_comp_castSucc]

/-- `∃ x ∈ t, φ` holds when `φ` holds of some member of the value of `t`. -/
@[simp]
theorem realize_exMem :
    (φ.exMem t).Realize v xs ↔
      ∃ y, Structure.RelMap mem ![y, t.realize (Sum.elim v xs)] ∧ φ.Realize v (Fin.snoc xs y) := by
  simp [exMem_def]

end Realize

/-! ### The `Δ₀` formulas -/

/-- A formula of set theory is `Δ₀` when every quantifier in it is bounded by membership: it is
built from `⊥` and atomic formulas by implication and the bounded universal quantifier
`∀ x ∈ t, φ`. -/
inductive IsDeltaZero : ∀ {n : ℕ}, Language.set.BoundedFormula α n → Prop
  | falsum {n : ℕ} : IsDeltaZero (falsum : Language.set.BoundedFormula α n)
  | of_isAtomic {n : ℕ} {φ : Language.set.BoundedFormula α n} (h : φ.IsAtomic) : IsDeltaZero φ
  | imp {n : ℕ} {φ ψ : Language.set.BoundedFormula α n} (hφ : IsDeltaZero φ)
      (hψ : IsDeltaZero ψ) : IsDeltaZero (φ.imp ψ)
  | allMem {n : ℕ} {φ : Language.set.BoundedFormula α (n + 1)}
      (t : Language.set.Term (α ⊕ Fin n)) (hφ : IsDeltaZero φ) : IsDeltaZero (φ.allMem t)

variable {φ ψ : Language.set.BoundedFormula α n}

/-- Quantifier-free formulas are `Δ₀`. -/
theorem IsQF.isDeltaZero (h : φ.IsQF) : φ.IsDeltaZero := by
  induction h with
  | falsum => exact .falsum
  | of_isAtomic h => exact .of_isAtomic h
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

/-- Atomic formulas are `Δ₀`. -/
theorem IsAtomic.isDeltaZero (h : φ.IsAtomic) : φ.IsDeltaZero :=
  .of_isAtomic h

@[simp]
theorem isDeltaZero_bot : (⊥ : Language.set.BoundedFormula α n).IsDeltaZero :=
  .falsum

@[simp]
theorem isDeltaZero_equal (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    (t₁.bdEqual t₂).IsDeltaZero :=
  .of_isAtomic (.equal t₁ t₂)

@[simp]
theorem isDeltaZero_rel {l : ℕ} (R : Language.set.Relations l)
    (ts : Fin l → Language.set.Term (α ⊕ Fin n)) : (R.boundedFormula ts).IsDeltaZero :=
  .of_isAtomic (.rel R ts)

@[simp]
theorem isDeltaZero_mem_boundedFormula₂ (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    (mem.boundedFormula₂ t₁ t₂).IsDeltaZero :=
  isDeltaZero_rel _ _

/-- An implication is `Δ₀` exactly when its hypothesis and conclusion are. -/
@[simp]
theorem isDeltaZero_imp_iff : (φ.imp ψ).IsDeltaZero ↔ φ.IsDeltaZero ∧ ψ.IsDeltaZero := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.1.imp h.2⟩
  cases h with
  | of_isAtomic h => cases h
  | imp h₁ h₂ => exact ⟨h₁, h₂⟩

/-- `∀ x ∈ t, φ` is `Δ₀` exactly when `φ` is. -/
@[simp]
theorem isDeltaZero_allMem_iff {φ : Language.set.BoundedFormula α (n + 1)}
    {t : Language.set.Term (α ⊕ Fin n)} : (φ.allMem t).IsDeltaZero ↔ φ.IsDeltaZero := by
  refine ⟨fun h ↦ ?_, IsDeltaZero.allMem t⟩
  generalize hψ : φ.allMem t = ψ at h
  cases h with
  | falsum => cases hψ
  | of_isAtomic h => exact (h.ne_all _ hψ.symm).elim
  | imp => cases hψ
  | allMem _ h =>
    simp only [allMem_def, all.injEq, imp.injEq] at hψ
    exact hψ.2 ▸ h

/-- Substituting terms for the free variables of a `Δ₀` formula gives a `Δ₀` formula. -/
theorem IsDeltaZero.subst {β : Type*} (h : φ.IsDeltaZero) (f : α → Language.set.Term β) :
    (φ.subst f).IsDeltaZero := by
  induction h with
  | falsum => exact .falsum
  | of_isAtomic h => exact .of_isAtomic (h.subst f)
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | allMem t _ ih => exact subst_allMem _ t f ▸ ih.allMem _

/-- A universal quantifier is bounded, and so keeps a formula `Δ₀`, when its body is an implication
from membership of the new variable in a term other than that variable. -/
theorem IsDeltaZero.all_mem_imp {φ : Language.set.BoundedFormula α (n + 1)} (h : φ.IsDeltaZero)
    {t : Language.set.Term (α ⊕ Fin (n + 1))} (ht : t ≠ Term.var (Sum.inr (Fin.last n))) :
    ((mem.boundedFormula₂ (Term.var (Sum.inr (Fin.last n))) t).imp φ).all.IsDeltaZero := by
  obtain ⟨s, rfl⟩ : ∃ s : Language.set.Term (α ⊕ Fin n),
      t = s.relabel (Sum.map id Fin.castSucc) := by
    rw [← Term.var_toVar t] at ht ⊢
    rcases ht' : t.toVar with a | i
    · exact ⟨Term.var (Sum.inl a), rfl⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun hi : i = Fin.last n ↦ ht (by rw [ht', hi])
      exact ⟨Term.var (Sum.inr j), rfl⟩
  exact allMem_def φ s ▸ h.allMem s

/-- Relabelling the free variables of a `Δ₀` formula, possibly as bound variables, gives a `Δ₀`
formula. -/
theorem IsDeltaZero.relabel {β : Type*} {m : ℕ} (h : φ.IsDeltaZero) (g : α → β ⊕ Fin m) :
    (φ.relabel g).IsDeltaZero := by
  induction h with
  | falsum => exact .falsum
  | of_isAtomic h => exact .of_isAtomic (h.relabel g)
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | @allMem k φ t _ ih =>
    rw [← Term.var_toVar t, allMem_def, relabel_all, relabel_imp]
    convert ih.all_mem_imp (t := (((Term.var t.toVar).relabel (Sum.map id Fin.castSucc)).relabel
      (relabelAux g (k + 1)))) ?_ using 3
    · refine congrArg (rel mem) (funext (Fin.forall_fin_two.2 ⟨?_, rfl⟩))
      simp [relabelAux]
    · rcases t.toVar with a | i
      · rcases hg : g a with b | j
        · simp [relabelAux, hg]
        · simp [relabelAux, hg, Fin.ext_iff]
          omega
      · simp [relabelAux, Fin.ext_iff]
        omega

/-- Shifting bound variables at or above `m ≤ n` preserves `Δ₀` formulas. -/
theorem IsDeltaZero.liftAt {n' m : ℕ} (h : φ.IsDeltaZero) (hm : m ≤ n) :
    (φ.liftAt n' m).IsDeltaZero := by
  have hcast : ∀ {a b : ℕ} (hab : a = b) {ψ : Language.set.BoundedFormula α a},
      ψ.IsDeltaZero → (ψ.castLE hab.le).IsDeltaZero := by
    rintro a _ rfl ψ hψ
    simpa using hψ
  induction h with
  | falsum =>
    rw [liftAt_falsum]
    exact .falsum
  | of_isAtomic h => exact .of_isAtomic h.liftAt
  | imp _ _ ih₁ ih₂ =>
    rw [liftAt_imp]
    exact (ih₁ hm).imp (ih₂ hm)
  | @allMem k φ t _ ih =>
    let hle : k + 1 + n' ≤ k + n' + 1 := (Nat.add_right_comm k 1 n').le
    let t' : Language.set.Term (α ⊕ Fin (k + n' + 1)) :=
      ((t.relabel (Sum.map id Fin.castSucc)).liftAt n' m).relabel (Sum.map id (Fin.castLE hle))
    have hneq : t' ≠ Term.var (Sum.inr (Fin.last (k + n'))) := by
      dsimp only [t']
      rw [← Term.var_toVar t]
      rcases t.toVar with a | i
      · simp [Term.liftAt]
      · simp only [Term.liftAt, Term.relabel, Sum.map_inr, ne_eq,
          Term.var.injEq, Sum.inr.injEq, Fin.ext_iff]
        split_ifs <;> simp <;> omega
    have hmem :
        ((mem.boundedFormula₂ (Term.var (Sum.inr (Fin.last k)))
          (t.relabel (Sum.map id Fin.castSucc))).liftAt n' m).castLE hle =
        mem.boundedFormula₂ (Term.var (Sum.inr (Fin.last (k + n')))) t' := by
      simp only [Relations.boundedFormula₂, Relations.boundedFormula, liftAt_rel, castLE,
        Function.comp_def]
      refine congrArg (rel mem) (funext (Fin.forall_fin_two.2 ⟨?_, rfl⟩))
      simp [Term.liftAt, Fin.ext_iff, not_lt.2 hm]
    have hbody : ((φ.liftAt n' m).castLE hle).IsDeltaZero :=
      hcast (Nat.add_right_comm k 1 n') (ih (hm.trans (Nat.le_succ k)))
    rw [allMem_def, liftAt_all, liftAt_imp, castLE, hmem]
    exact hbody.all_mem_imp hneq

/-- Turning the bound positions of a `Δ₀` formula into free variables gives a `Δ₀` formula. -/
theorem IsDeltaZero.toFormula (h : φ.IsDeltaZero) : φ.toFormula.IsDeltaZero := by
  induction h with
  | falsum => exact .falsum
  | of_isAtomic h => exact .of_isAtomic h.toFormula
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  | @allMem k φ t _ ih =>
    rw [← Term.var_toVar t, allMem_def, BoundedFormula.toFormula, BoundedFormula.toFormula,
      relabel_imp]
    convert (ih.relabel _).all_mem_imp (n := 0)
      (t := Term.var (Sum.inl (Sum.map id id t.toVar))) (by simp) using 3
    refine congrArg (rel mem) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · simp [relabelAux, Fin.ext_iff]
    · rcases t.toVar with a | i <;> simp [relabelAux]

theorem IsDeltaZero.not (h : φ.IsDeltaZero) : φ.not.IsDeltaZero :=
  h.imp .falsum

@[simp]
theorem isDeltaZero_not_iff : φ.not.IsDeltaZero ↔ φ.IsDeltaZero := by
  simp [BoundedFormula.not]

@[simp]
theorem isDeltaZero_top : (⊤ : Language.set.BoundedFormula α n).IsDeltaZero := by
  simp [top_def]

/-- A conjunction is `Δ₀` exactly when both conjuncts are. -/
@[simp]
theorem isDeltaZero_inf_iff : (φ ⊓ ψ).IsDeltaZero ↔ φ.IsDeltaZero ∧ ψ.IsDeltaZero := by
  simp [inf_def]

/-- A disjunction is `Δ₀` exactly when both disjuncts are. -/
@[simp]
theorem isDeltaZero_sup_iff : (φ ⊔ ψ).IsDeltaZero ↔ φ.IsDeltaZero ∧ ψ.IsDeltaZero := by
  simp [sup_def]

/-- A biconditional is `Δ₀` exactly when both sides are. -/
@[simp]
theorem isDeltaZero_iff_iff : (φ.iff ψ).IsDeltaZero ↔ φ.IsDeltaZero ∧ ψ.IsDeltaZero := by
  simp only [BoundedFormula.iff, isDeltaZero_inf_iff, isDeltaZero_imp_iff]
  tauto

theorem IsDeltaZero.inf (hφ : φ.IsDeltaZero) (hψ : ψ.IsDeltaZero) : (φ ⊓ ψ).IsDeltaZero :=
  isDeltaZero_inf_iff.2 ⟨hφ, hψ⟩

theorem IsDeltaZero.sup (hφ : φ.IsDeltaZero) (hψ : ψ.IsDeltaZero) : (φ ⊔ ψ).IsDeltaZero :=
  isDeltaZero_sup_iff.2 ⟨hφ, hψ⟩

theorem IsDeltaZero.iff (hφ : φ.IsDeltaZero) (hψ : ψ.IsDeltaZero) : (φ.iff ψ).IsDeltaZero :=
  isDeltaZero_iff_iff.2 ⟨hφ, hψ⟩

/-- `∃ x ∈ t, φ` is `Δ₀` exactly when `φ` is. -/
@[simp]
theorem isDeltaZero_exMem_iff {φ : Language.set.BoundedFormula α (n + 1)}
    {t : Language.set.Term (α ⊕ Fin n)} : (φ.exMem t).IsDeltaZero ↔ φ.IsDeltaZero := by
  simp [exMem_def]

theorem IsDeltaZero.exMem {φ : Language.set.BoundedFormula α (n + 1)} (h : φ.IsDeltaZero)
    (t : Language.set.Term (α ⊕ Fin n)) : (φ.exMem t).IsDeltaZero :=
  isDeltaZero_exMem_iff.2 h

/-! ### Absoluteness -/

section Absoluteness

variable {M N F : Type*} [Language.set.Structure M] [Language.set.Structure N] [FunLike F M N]
  [EmbeddingLike F M N] [Language.set.StrongHomClass F M N]

/-- **Absoluteness of `Δ₀` formulas.** A `Δ₀` formula has the same truth value in a structure for
the language of set theory and in an end extension of it: a structure into which it embeds so that
every member, in the larger structure, of an element of the image lies in the image. The
quantifier `∀ x ∈ t` ranges over the members of `t`, which are the same in both structures.

For a transitive set with the inherited membership, embedded into the universe of sets, this is
`FirstOrder.Language.BoundedFormula.IsDeltaZero.realize_val_comp`. -/
theorem IsDeltaZero.realize_embedding (h : φ.IsDeltaZero) (f : F)
    (hf : ∀ (x : M) (y : N), Structure.RelMap mem ![y, f x] → y ∈ Set.range f)
    {v : α → M} {xs : Fin n → M} :
    φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  induction h with
  | falsum => rfl
  | of_isAtomic h => exact h.isQF.realize_embedding f
  | imp _ _ ih₁ ih₂ => simp only [realize_imp, ih₁, ih₂]
  | @allMem n φ t _ ih =>
    have hmem (y x : M) : Structure.RelMap mem ![f y, f x] ↔ Structure.RelMap mem ![y, x] := by
      rw [← StrongHomClass.map_rel f mem (![y, x])]
      exact Iff.of_eq (congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
    simp only [realize_allMem, ← Sum.comp_elim, HomClass.realize_term]
    refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
    · rw [← ih, Fin.comp_snoc]
      exact h (f y) ((hmem _ _).2 hy)
    · obtain ⟨y, rfl⟩ := hf _ y hy
      rw [← Fin.comp_snoc, ih]
      exact h y ((hmem _ _).1 hy)

end Absoluteness

end BoundedFormula

end Language

end FirstOrder
