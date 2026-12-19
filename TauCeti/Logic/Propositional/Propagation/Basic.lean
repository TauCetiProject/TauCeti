/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.Order.Closure
public import Mathlib.Logic.Relation
public import TauCeti.Logic.Propositional.Clause

/-!
# Unit propagation

The literals propagated from a set of assumptions form the least set containing those
assumptions and closed under unit propagation. Every finite sequence of propagation steps
that ends in a closed set computes this same closure. No consistency assumption is needed.
An assignment satisfying the clauses and the initial literals satisfies the whole closure.
-/

public section

open Std.Internal.Sat (Literal)

namespace TauCeti.Propositional

variable {V : Type*}

/-- Literals obtained by unit propagation from a clause set and initial assumptions. -/
inductive Propagated (S : Set (Clause V)) (M : Set (Literal V)) : Literal V → Prop
  /-- An initial assumption is already available. -/
  | of_mem {l} : l ∈ M → Propagated S M l
  /-- If all other literals of a clause are false, propagate the remaining literal. -/
  | unit {C : Clause V} {l} : C ∈ S → l ∈ C →
      (∀ k ∈ C, k ≠ l → Propagated S M k.negate) → Propagated S M l

/-- A set containing every literal that can be propagated from it in one step. -/
def IsPropagationClosed (S : Set (Clause V)) (M : Set (Literal V)) : Prop :=
  ∀ ⦃C⦄, C ∈ S → ∀ ⦃l⦄, l ∈ C → (∀ k ∈ C, k ≠ l → k.negate ∈ M) → l ∈ M

variable {S T : Set (Clause V)} {M N : Set (Literal V)} {l : Literal V}

/-- Closedness is equivalent to closure under the single-clause unit rule. -/
theorem isPropagationClosed_iff :
    IsPropagationClosed S M ↔
      ∀ C ∈ S, ∀ l ∈ C, (∀ k ∈ C, k ≠ l → k.negate ∈ M) → l ∈ M := Iff.rfl

/-- Propagation stays inside any closed superset of the assumptions. -/
theorem Propagated.mem_of_isPropagationClosed (h : Propagated S M l) (hMN : M ⊆ N)
    (hN : IsPropagationClosed S N) : l ∈ N := by
  induction h with
  | of_mem hl => exact hMN hl
  | unit hC hl _ ih => exact hN hC hl ih

/-- Unit propagation as a closure operator on sets of literals. -/
def propagationClosure (S : Set (Clause V)) : ClosureOperator (Set (Literal V)) :=
  ClosureOperator.ofPred (fun M ↦ {l | Propagated S M l}) (IsPropagationClosed S)
    (fun _ _ h ↦ .of_mem h) (fun _ _ hC _ hl h ↦ .unit hC hl h)
    fun _ _ hMN hN _ h ↦ Propagated.mem_of_isPropagationClosed h hMN hN

/-- Membership in the propagation closure is inductive propagation. -/
@[simp]
theorem mem_propagationClosure : l ∈ propagationClosure S M ↔ Propagated S M l := Iff.rfl

/-- Closed sets for the operator are precisely those closed under the unit rule. -/
@[simp]
theorem isClosed_propagationClosure_iff :
    (propagationClosure S).IsClosed M ↔ IsPropagationClosed S M := Iff.rfl

/-- Adding clauses or assumptions preserves every propagation. -/
theorem Propagated.mono (h : Propagated S M l) (hST : S ⊆ T) (hMN : M ⊆ N) :
    Propagated T N l := by
  induction h with
  | of_mem hl => exact .of_mem (hMN hl)
  | unit hC hl _ ih => exact .unit (hST hC) hl ih

/-- A model that satisfies the assumptions satisfies every propagated literal. -/
theorem Propagated.apply_eq {τ : V → Bool} (h : Propagated S M l) (hS : Models τ S)
    (hM : ∀ k ∈ M, τ k.1 = k.2) : τ l.1 = l.2 := by
  induction h with
  | of_mem hl => exact hM _ hl
  | @unit C l hC _ _ ih =>
    obtain ⟨k, hk, he⟩ := satisfies_iff.mp (hS.satisfies hC)
    by_cases hkl : k = l
    · exact hkl ▸ he
    · exact (apply_negate_fst_eq_negate_snd_iff.mp (ih k hk hkl) he).elim

/-- A single unit propagation adds the remaining literal of a clause.
Adding an already present literal is allowed. -/
inductive PropagationStep (S : Set (Clause V)) (M : Set (Literal V)) : Set (Literal V) → Prop
  /-- Add a literal when the negations of all other literals are present. -/
  | unit {C : Clause V} {l} : C ∈ S → l ∈ C →
      (∀ k ∈ C, k ≠ l → k.negate ∈ M) → PropagationStep S M (insert l M)

/-- One step preserves the closure, even when both signs of a variable occur. -/
theorem PropagationStep.propagationClosure_eq (h : PropagationStep S M N) :
    propagationClosure S N = propagationClosure S M := by
  cases h with
  | unit hC hl hk =>
    refine le_antisymm ((propagationClosure S).le_closure_iff.mp ?_)
      ((propagationClosure S).monotone (Set.subset_insert ..))
    exact Set.insert_subset
      (mem_propagationClosure.mpr (.unit hC hl fun k hC' hne ↦ .of_mem (hk k hC' hne)))
      ((propagationClosure S).le_closure M)

/-- Every propagation sequence ending in a closed set reaches the least closed extension,
regardless of the order of the steps. -/
theorem IsPropagationClosed.eq_propagationClosure (hN : IsPropagationClosed S N)
    (h : Relation.ReflTransGen (PropagationStep S) M N) : N = propagationClosure S M := by
  have he : propagationClosure S N = propagationClosure S M := by
    clear hN
    induction h with
    | refl => rfl
    | tail _ step ih => exact step.propagationClosure_eq.trans ih
  exact (isClosed_propagationClosure_iff.mpr hN).closure_eq.symm.trans he

end TauCeti.Propositional
