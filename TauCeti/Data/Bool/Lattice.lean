/-
Copyright (c) 2026 Jin Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import Mathlib.Data.Fintype.Order

/-!
# Pointwise infima and majority of Boolean-valued functions

For any set `T` of Boolean-valued functions, `Pi.sInf_apply_eq_true_iff` and
`Pi.sInf_apply_eq_false_iff` characterize when `sInf T v` is respectively true or false.

`Function.majority` takes the value shared by at least two of three functions at each argument.
`Function.majority_apply_eq_iff` characterizes this value for both `true` and `false`.
-/

public section

namespace Bool

end Bool

namespace Pi

/-- A pointwise infimum is true exactly when every function in the set is true there. -/
theorem sInf_apply_eq_true_iff {V : Type*} (T : Set (V → Bool)) (v : V) :
    sInf T v = true ↔ ∀ τ ∈ T, τ v = true := by
  rw [sInf_apply]
  simp only [← top_eq_true, iInf_eq_top, SetCoe.forall]

/-- A pointwise infimum is false exactly when some function in the set is false there. -/
theorem sInf_apply_eq_false_iff {V : Type*} (T : Set (V → Bool)) (v : V) :
    sInf T v = false ↔ ∃ τ ∈ T, τ v = false := by
  rw [← Bool.eq_false_eq_not_eq_true, sInf_apply_eq_true_iff]
  push Not
  simp only [Bool.eq_false_eq_not_eq_true]

end Pi

namespace Function

variable {V : Type*}

/-- The pointwise majority of three Boolean-valued functions. The carry bit of the sum of
three bits is true exactly when at least two of them are true. -/
def majority (σ τ ρ : V → Bool) : V → Bool :=
  fun v ↦ Bool.carry (σ v) (τ v) (ρ v)

/-- The majority function as a disjunction of pairwise conjunctions. -/
theorem majority_def (σ τ ρ : V → Bool) :
    majority σ τ ρ = fun v ↦ (σ v && τ v) || (σ v && ρ v) || (τ v && ρ v) := by
  funext v
  rw [majority, Bool.carry.eq_def]

/-- Evaluation of the majority at one argument. -/
@[grind =]
theorem majority_apply (σ τ ρ : V → Bool) (v : V) :
    majority σ τ ρ v = ((σ v && τ v) || (σ v && ρ v) || (τ v && ρ v)) := by
  rw [majority_def]

/-- The majority takes the value `b` at `v` exactly when at least two of the functions
take that value there. -/
@[simp]
theorem majority_apply_eq_iff {σ τ ρ : V → Bool} {v : V} {b : Bool} :
    majority σ τ ρ v = b ↔
      (σ v = b ∧ τ v = b) ∨ (σ v = b ∧ ρ v = b) ∨ (τ v = b ∧ ρ v = b) := by
  rw [majority_apply]
  cases σ v <;> cases τ v <;> cases ρ v <;> cases b <;> decide

end Function
