/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.Clause

/-!
# Splitting clauses into clauses of width at most three

A clause of length at most three is simply relabelled. In a longer clause with first literals
`a, b` and remaining suffix `C`, replace the clause by `a ∨ b ∨ y` and `¬y ∨ C`, using a fresh
variable `y`, and continue splitting the latter clause. A model of the original formula extends
by assigning each fresh variable the disjunction of the suffix it represents.

The construction follows Arora and Barak, *Computational Complexity: A Modern Approach*
(2007 web draft), Lemma 2.15.

Consecutive clauses use disjoint intervals of fresh indices. The naming functions are parameters
so that a concrete encoding can choose names that its transducer can print.
-/

public section

namespace TauCeti.Propositional.ThreeCNF

open Std.Internal.Sat (Literal)

variable {V W : Type*} (orig : V → W) (aux : ℕ → W)

/-- Split a clause whose first two literals have already been relabelled. -/
def splitTail : ℕ → Literal W → Literal W → List (Literal V) → List (List (Literal W))
  | _, a, b, [] => [[a, b]]
  | _, a, b, [c] => [[a, b, Prod.map orig id c]]
  | k, a, b, c :: d :: C => [a, b, (aux k, true)] ::
      splitTail (k + 1) (aux k, false) (Prod.map orig id c) (d :: C)

/-- Split one clause, starting at fresh index `k` and retaining short clauses. -/
def splitClause (k : ℕ) : List (Literal V) → List (List (Literal W))
  | [] => [[]]
  | [a] => [[Prod.map orig id a]]
  | a :: b :: C => splitTail orig aux k (Prod.map orig id a) (Prod.map orig id b) C

/-- Split each clause, reserving one fresh index for each literal beyond the third. -/
def splitFormula : ℕ → List (List (Literal V)) → List (List (Literal W))
  | _, [] => []
  | k, C :: F => splitClause orig aux k C ++ splitFormula (k + (C.length - 3)) F

@[simp] theorem splitTail_nil (k : ℕ) (a b : Literal W) :
    splitTail orig aux k a b [] = [[a, b]] := (rfl)

@[simp] theorem splitTail_singleton (k : ℕ) (a b : Literal W) (c : Literal V) :
    splitTail orig aux k a b [c] = [[a, b, Prod.map orig id c]] := (rfl)

@[simp] theorem splitTail_cons_cons (k : ℕ) (a b : Literal W) (c d : Literal V)
    (C : List (Literal V)) : splitTail orig aux k a b (c :: d :: C) =
      [a, b, (aux k, true)] :: splitTail orig aux (k + 1) (aux k, false) (Prod.map orig id c)
        (d :: C) := (rfl)

@[simp] theorem splitClause_nil (k : ℕ) : splitClause orig aux k [] = [[]] := (rfl)

@[simp] theorem splitClause_singleton (k : ℕ) (a : Literal V) :
    splitClause orig aux k [a] = [[Prod.map orig id a]] := (rfl)

@[simp] theorem splitClause_cons_cons (k : ℕ) (a b : Literal V) (C : List (Literal V)) :
    splitClause orig aux k (a :: b :: C) =
      splitTail orig aux k (Prod.map orig id a) (Prod.map orig id b) C := (rfl)

@[simp] theorem splitFormula_nil (k : ℕ) : splitFormula orig aux k [] = [] := (rfl)

@[simp] theorem splitFormula_cons (k : ℕ) (C : List (Literal V)) (F : List (List (Literal V))) :
    splitFormula orig aux k (C :: F) = splitClause orig aux k C ++
      splitFormula orig aux (k + (C.length - 3)) F := (rfl)

private theorem length_splitTail (k : ℕ) (a b : Literal W) (C : List (Literal V)) :
    (splitTail orig aux k a b C).length = max 1 C.length := by
  induction C generalizing k a b with
  | nil => simp
  | cons c C ih =>
    cases C with
    | nil => simp
    | cons d C => simp [ih]

/-- A clause of length at most three yields one clause; a clause of length `n ≥ 4` yields
exactly `n - 2` clauses. -/
theorem length_splitClause (k : ℕ) (C : List (Literal V)) :
    (splitClause orig aux k C).length = max 1 (C.length - 2) := by
  cases C with
  | nil => simp
  | cons a C =>
    cases C with
    | nil => simp
    | cons b C => simp [length_splitTail]

private theorem length_le_three_of_mem_splitTail (k : ℕ) (a b : Literal W)
    (C : List (Literal V)) : ∀ D ∈ splitTail orig aux k a b C, D.length ≤ 3 := by
  induction C generalizing k a b with
  | nil => simp
  | cons c C ih =>
    cases C with
    | nil => simp
    | cons d C => simpa using ih (k + 1) (aux k, false) (Prod.map orig id c)

/-- Every emitted clause has at most three literal occurrences, counting duplicates. -/
theorem length_le_three_of_mem_splitFormula (k : ℕ) (F : List (List (Literal V))) :
    ∀ D ∈ splitFormula orig aux k F, D.length ≤ 3 := by
  induction F generalizing k with
  | nil => simp
  | cons C F ih =>
    rw [splitFormula_cons, List.forall_mem_append]
    refine ⟨?_, ih _⟩
    cases C with
    | nil => simp
    | cons a C =>
      cases C with
      | nil => simp
      | cons b C => exact length_le_three_of_mem_splitTail orig aux k _ _ C

variable [DecidableEq V] [DecidableEq W]

private theorem satisfies_of_splitTail (σ : W → Bool) (k : ℕ) (a b : Literal W)
    (C : List (Literal V))
    (h : Models σ (cnfOfLists (splitTail orig aux k a b C) : Set (Clause W))) :
    σ a.1 = a.2 ∨ σ b.1 = b.2 ∨ Satisfies (σ ∘ orig) C.toFinset := by
  induction C generalizing k a b with
  | nil => simpa using h
  | cons c C ih =>
    cases C with
    | nil => simpa using h
    | cons d C =>
      simp only [splitTail_cons_cons, cnfOfLists_cons, Finset.coe_insert, models_insert] at h
      have rest := ih (k + 1) (aux k, false) (Prod.map orig id c) h.2
      cases haux : σ (aux k) with
      | false =>
        have head : σ a.1 = a.2 ∨ σ b.1 = b.2 := by simpa [haux] using h.1
        exact head.elim Or.inl (fun hb => Or.inr (Or.inl hb))
      | true => exact Or.inr (Or.inr (by simpa [haux] using rest))

/-- Restricting a model of the split clauses to original variables gives a model of the input. -/
theorem models_of_models_splitFormula (σ : W → Bool) (k : ℕ) (F : List (List (Literal V)))
    (h : Models σ (cnfOfLists (splitFormula orig aux k F) : Set (Clause W))) :
    Models (σ ∘ orig) (cnfOfLists F : Set (Clause V)) := by
  induction F generalizing k with
  | nil => simp
  | cons C F ih =>
    rw [splitFormula_cons, cnfOfLists_append, Finset.coe_union, models_union] at h
    simp only [cnfOfLists_cons, Finset.coe_insert, models_insert]
    refine ⟨?_, ih _ h.2⟩
    have head := h.1
    cases C with
    | nil => simp at head
    | cons a C =>
      cases C with
      | nil => simpa using head
      | cons b C =>
        simpa using
          satisfies_of_splitTail orig aux σ k (Prod.map orig id a) (Prod.map orig id b) C head

/-- The auxiliary assignment at offset `i` in a formula beginning at index zero. -/
private def flagValue (τ : V → Bool) : List (List (Literal V)) → ℕ → Bool
  | [], _ => false
  | C :: F, i => if i < C.length - 3 then decide (Satisfies τ (C.drop (i + 2)).toFinset)
      else flagValue τ F (i - (C.length - 3))

private theorem models_splitTail (σ : W → Bool) (k : ℕ) (a b : Literal W) (C : List (Literal V))
    (ha : ∀ i, i + 1 < C.length →
      σ (aux (k + i)) = decide (Satisfies (σ ∘ orig) (C.drop i).toFinset))
    (h : σ a.1 = a.2 ∨ σ b.1 = b.2 ∨ Satisfies (σ ∘ orig) C.toFinset) :
    Models σ (cnfOfLists (splitTail orig aux k a b C) : Set (Clause W)) := by
  induction C generalizing k a b with
  | nil => simpa using h
  | cons c C ih =>
    cases C with
    | nil => simpa using h
    | cons d C =>
      have hk := ha 0 (by simp)
      simp only [Nat.add_zero, List.drop_zero] at hk
      simp only [splitTail_cons_cons, cnfOfLists_cons, Finset.coe_insert, models_insert]
      constructor
      · simpa [hk] using h
      · apply ih (k + 1) (aux k, false) (Prod.map orig id c)
        · intro i hi
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using ha (i + 1) (by simpa using hi)
        · by_cases hs : Satisfies (σ ∘ orig) (c :: d :: C).toFinset
          · exact Or.inr (by simpa using hs)
          · exact Or.inl (hk.trans (decide_eq_false hs))

private theorem models_splitFormula (σ : W → Bool) (k : ℕ) (F : List (List (Literal V)))
    (ha : ∀ i, σ (aux (k + i)) = flagValue (σ ∘ orig) F i)
    (hF : Models (σ ∘ orig) (cnfOfLists F : Set (Clause V))) :
    Models σ (cnfOfLists (splitFormula orig aux k F) : Set (Clause W)) := by
  induction F generalizing k with
  | nil => simp
  | cons C F ih =>
    simp only [cnfOfLists_cons, Finset.coe_insert, models_insert] at hF
    rw [splitFormula_cons, cnfOfLists_append, Finset.coe_union, models_union]
    constructor
    · have hC := hF.1
      cases C with
      | nil => simp at hC
      | cons a C =>
        cases C with
        | nil => simpa using hC
        | cons b C =>
          apply models_splitTail orig aux σ k (Prod.map orig id a) (Prod.map orig id b) C
          · intro i hi
            have hlt : i < (a :: b :: C).length - 3 := by
              simp only [List.length_cons]
              omega
            simpa only [flagValue, ite_eq_left hlt, List.drop_succ_cons] using ha i
          · simpa using hC
    · apply ih _ _ hF.2
      intro i
      have hge : ¬(C.length - 3 + i < C.length - 3) := by omega
      rw [Nat.add_assoc]
      simpa only [flagValue, ite_eq_right hge, Nat.add_sub_cancel_left] using ha (C.length - 3 + i)

/-- A model of the input extends to the split clauses while keeping each original truth value. -/
theorem exists_models_splitFormula_of_models
    (ho : Function.Injective orig) (ha : Function.Injective aux) (hd : ∀ v i, orig v ≠ aux i)
    (k : ℕ) (F : List (List (Literal V))) {τ : V → Bool}
    (hτ : Models τ (cnfOfLists F : Set (Clause V))) :
    ∃ σ : W → Bool, σ ∘ orig = τ ∧
      Models σ (cnfOfLists (splitFormula orig aux k F) : Set (Clause W)) := by
  let flag j := flagValue τ F (j - k)
  let σ := Function.extend (Sum.elim orig aux) (Sum.elim τ flag) (fun _ => false)
  have hσ := Function.extend_comp (ho.sumElim ha hd) (Sum.elim τ flag) (fun _ => false)
  have horig : σ ∘ orig = τ := funext fun v => congrFun hσ (.inl v)
  refine ⟨σ, horig, models_splitFormula orig aux σ k F ?_ (horig ▸ hτ)⟩
  intro i
  rw [horig]
  simpa [flag] using congrFun hσ (.inr (k + i))

/-- Splitting preserves and reflects satisfiability for disjoint injective naming functions.
Simplify before `splitFormula_cons` expands the clauses of a nonempty presentation. -/
@[simp↓]
theorem satisfiable_splitFormula_iff
    (ho : Function.Injective orig) (ha : Function.Injective aux) (hd : ∀ v i, orig v ≠ aux i)
    (k : ℕ) (F : List (List (Literal V))) :
    Satisfiable (cnfOfLists (splitFormula orig aux k F) : Set (Clause W)) ↔
      Satisfiable (cnfOfLists F : Set (Clause V)) := by
  rw [satisfiable_iff, satisfiable_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ ∘ orig, models_of_models_splitFormula orig aux σ k F hσ⟩
  · rintro ⟨τ, hτ⟩
    obtain ⟨σ, _, hσ⟩ := exists_models_splitFormula_of_models orig aux ho ha hd k F hτ
    exact ⟨σ, hσ⟩

end TauCeti.Propositional.ThreeCNF
