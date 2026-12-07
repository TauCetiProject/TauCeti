/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TuringMachine.LocalTransition
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite alphabets of reachable stack symbols

Mathlib's bundled stack machines may have infinite alphabets on work stacks. Only finitely
many letters can actually be written by the finitely many statements in finitely many
control states. This gives finite alphabets for bounded computation tableaux.
-/

public section

namespace Turing.TM2

open Function

variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*}

/-- The letters a statement can push onto a specified stack, over all control states
and branches of the statement. -/
def Stmt.writes (k : K) : Stmt Γ Λ σ → Set (Γ k)
  | .push j f q =>
    q.writes k ∪ {a | ∃ h : j = k, ∃ s, h ▸ f s = a}
  | .pop _ _ q | .peek _ _ q | .load _ q => q.writes k
  | .branch _ p q => p.writes k ∪ q.writes k
  | .goto _ | .halt => ∅

/-- A statement over a finite type of control states writes finitely many distinct letters. -/
theorem Stmt.finite_writes [Finite σ] (q : Stmt Γ Λ σ) (k : K) : (q.writes k).Finite := by
  induction q with
  | push j f q ih =>
    have h (e : j = k) : ({a | ∃ s, e ▸ f s = a} : Set (Γ k)).Finite := by
      subst j
      exact Set.finite_range f
    rw [writes]
    refine ih.union ((Set.finite_iUnion h).subset ?_)
    intro a
    rintro ⟨e, s, hs⟩
    exact Set.mem_iUnion.mpr ⟨e, s, hs⟩
  | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ihp ihq => exact ihp.union ihq
  | goto | halt => exact Set.finite_empty

variable [DecidableEq K]

/-- If a stack alphabet contains the initial letters and every letter the statement can push,
executing the statement keeps all stack contents in that alphabet. -/
theorem stepAux_mem_of_writes_subset
    (q : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (A : ∀ k, Set (Γ k))
    (hw : ∀ k, q.writes k ⊆ A k) (hS : ∀ k a, a ∈ S k → a ∈ A k) :
    ∀ k a, a ∈ (stepAux q v S).stk k → a ∈ A k := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [stepAux]
    apply ih _ _ (fun i a ha => hw i (Or.inl ha))
    intro i a ha
    obtain rfl | h := eq_or_ne i k
    · simp only [update_self, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hw _ (Or.inr ⟨rfl, v, rfl⟩)
      · exact hS _ _ ha
    · exact hS i a (by simpa only [update_of_ne h] using ha)
  | pop k f q ih =>
    simp only [stepAux]
    apply ih _ _ hw
    intro i a ha
    obtain rfl | h := eq_or_ne i k
    · exact hS _ _ (List.mem_of_mem_tail (by simpa only [update_self] using ha))
    · exact hS i a (by simpa only [update_of_ne h] using ha)
  | peek k f q ih => exact ih _ _ hw hS
  | load f q ih => exact ih _ _ hw hS
  | branch f p q ihp ihq =>
    cases h : f v
    · simpa only [stepAux, h, Bool.cond_false] using
        ihq v S (fun k a ha => hw k (Or.inr ha)) hS
    · simpa only [stepAux, h, Bool.cond_true] using
        ihp v S (fun k a ha => hw k (Or.inl ha)) hS
  | goto | halt => exact hS

end Turing.TM2

namespace Turing.FinTM2

open Function

attribute [local instance] FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

/-- The full input and output alphabets, together with every letter written by an instruction. -/
@[expose]
def activeLetters (tm : FinTM2) (k : tm.K) : Set (tm.Γ k) :=
  {a | k = tm.k₀ ∨ k = tm.k₁ ∨ ∃ l, a ∈ (tm.m l).writes k}

/-- The active alphabet of a machine with finite output alphabet is finite at every stack. -/
theorem finite_activeLetters (tm : FinTM2) [Finite (tm.Γ tm.k₁)] (k : tm.K) :
    (tm.activeLetters k).Finite := by
  by_cases h₀ : k = tm.k₀
  · subst k
    exact Set.toFinite _
  by_cases h₁ : k = tm.k₁
  · subst k
    exact Set.toFinite _
  have h : tm.activeLetters k = ⋃ l, (tm.m l).writes k := by
    ext a
    simp [activeLetters, h₀, h₁]
  rw [h]
  exact Set.finite_iUnion fun l => (tm.m l).finite_writes k

/-- Every letter of the configuration belongs to the machine's active alphabet. -/
@[expose]
def UsesActiveLetters (tm : FinTM2) (c : tm.Cfg) : Prop :=
  ∀ k a, a ∈ c.stk k → a ∈ tm.activeLetters k

theorem usesActiveLetters_initList (tm : FinTM2) (x : List (tm.Γ tm.k₀)) :
    tm.UsesActiveLetters (initList tm x) := by
  intro k a ha
  obtain rfl | hk := eq_or_ne k tm.k₀
  · exact Or.inl rfl
  · simp [initList, hk] at ha

/-- The prescribed final configuration also uses only active letters. -/
theorem usesActiveLetters_haltList (tm : FinTM2) (y : List (tm.Γ tm.k₁)) :
    tm.UsesActiveLetters (haltList tm y) := by
  intro k a ha
  obtain rfl | hk := eq_or_ne k tm.k₁
  · exact Or.inr (Or.inl rfl)
  · simp [haltList, hk] at ha

theorem usesActiveLetters_stepOrStay (tm : FinTM2) (c : tm.Cfg) (h : tm.UsesActiveLetters c) :
    tm.UsesActiveLetters (tm.stepOrStay c) := by
  rcases c with ⟨_ | label, v, S⟩
  · exact h
  exact TM2.stepAux_mem_of_writes_subset (tm.m label) v S tm.activeLetters
    (fun k a ha => Or.inr (Or.inr ⟨label, ha⟩)) h

/-- Every step of the padded computation uses only letters of the active alphabet. -/
theorem usesActiveLetters_iterate (tm : FinTM2) (x : List (tm.Γ tm.k₀)) (n : ℕ) :
    tm.UsesActiveLetters (tm.stepOrStay^[n] (initList tm x)) := by
  induction n with
  | zero => exact tm.usesActiveLetters_initList x
  | succ n ih => rw [Function.iterate_succ_apply']; exact tm.usesActiveLetters_stepOrStay _ ih

end Turing.FinTM2
