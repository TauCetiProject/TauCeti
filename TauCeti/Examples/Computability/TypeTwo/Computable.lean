/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TypeTwo.Computable
import Mathlib.Computability.Halting
import TauCeti.Examples.Computability.SingleOracle.FiniteUse
import TauCeti.Examples.Computability.TypeTwo.Basic

/-!
# Regression examples: Type-2 computability relative to an advice stream

One program computes every constant map at a stream `a` relative to the advice `a`: on the input
`n` it reads the join at the even address `2 n`. So the quantifier order of the definition matters:
if the advice could depend on the input, the advice `F x` would make this program compute every
map `F`. With the advice fixed before the input, the zero test is computable relative to no advice.

The constant map at `a` is computable without advice exactly when `a` is a computable stream, so
advice is needed at a noncomputable `a`. The program that queries address `1` and then address
`2 * O 1 + 1` computes `x ↦ (n ↦ x (x 0))` relative to every advice.
-/

public section

open TauCeti.Oracle.Single TauCeti.TypeTwo

namespace TauCeti.Examples.TypeTwo

/-- One program computes every constant map at `a` relative to the advice `a`. -/
theorem exists_forall_computesIn_const : ∃ e : Code, ∀ a : ℕ → ℕ, ComputesIn a e fun _ => a := by
  obtain ⟨c, hc⟩ := Code.exists_code_of_computable (g := fun n => 2 * n)
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp
  exact ⟨Code.comp Code.oracle c, fun a => computesIn_iff.2 fun x n => by
    rw [Code.eval_comp_oracle (hc _ n), PFun.coe_val, join_two_mul]⟩

-- With advice allowed to depend on the input, one program would compute every map.
example : ∃ e : Code, ∀ (F : (ℕ → ℕ) → ℕ → ℕ) (x : ℕ → ℕ), ∃ p : ℕ → ℕ, ∀ n,
    Code.eval (join p x : ℕ →. ℕ) e n = Part.some (F x n) := by
  obtain ⟨e, he⟩ := exists_forall_computesIn_const
  exact ⟨e, fun F x => ⟨F x, computesIn_iff.1 (he (F x)) x⟩⟩

-- With the advice chosen before the input, the zero test is computable relative to no advice.
open Classical in
example : ¬ ∃ p, Type2ComputableIn p
    fun x : ℕ → ℕ => if x = 0 then (fun _ => 0 : ℕ → ℕ) else fun _ => 1 :=
  fun ⟨_, hp⟩ => not_continuous_zeroTest hp.continuous

/-- The constant map at `a` is Type-2 computable, without advice, exactly when `a` is a computable
stream. -/
theorem type2Computable_const_iff {a : ℕ → ℕ} : Type2Computable (fun _ => a) ↔ Computable a := by
  rw [type2Computable_iff]
  refine ⟨fun ⟨e, he⟩ => ?_, fun ha => ?_⟩
  · -- relative to the zero oracle, `e` is an ordinary program for `a`
    refine Partrec.nat_iff.2 (Nat.Partrec.Code.exists_code.2 ⟨e.toPartrecCode, ?_⟩)
    rw [Code.eval_toPartrecCode_zero]
    exact funext fun n => he (fun _ => 0) n
  · obtain ⟨c, hc⟩ := Code.exists_code_of_computable ha
    exact ⟨c, fun x n => hc x n⟩

-- The constant map at some stream `a` is computable relative to `a`, but not without advice.
example : ∃ a : ℕ → ℕ, Type2ComputableIn a (fun _ => a) ∧ ¬ Type2Computable fun _ => a := by
  classical
  obtain ⟨e, he⟩ := exists_forall_computesIn_const
  -- the indicator of the halting problem on input `0`
  let K : Nat.Partrec.Code → Prop := fun c => (c.eval 0).Dom
  refine ⟨fun n => if K (Denumerable.ofNat _ n) then 1 else 0, type2ComputableIn_iff.2 ⟨e, he _⟩,
    fun h => ComputablePred.halting_problem 0 ?_⟩
  have ha := (type2Computable_const_iff.1 h).comp (Computable.encode (α := Nat.Partrec.Code))
  refine ComputablePred.computable_iff.2 ⟨fun c => (if K c then 1 else 0 : ℕ) == 1, ?_, ?_⟩
  · exact (Primrec.beq.to_comp.comp ha (Computable.const 1)).of_eq fun c => by simp
  · funext c
    by_cases hc : K c <;> simp_all [K]

-- Reading `x 0` and then `x (x 0)` through the join computes `x ↦ (n ↦ x (x 0))`, by one program
-- for every advice.
example : ∃ e : Code, ∀ p, ComputesIn p e fun x _ => x (x 0) := by
  obtain ⟨e, he⟩ := FiniteUse.exists_forall_eval_eq_apply_two_mul_add_one
  refine ⟨e, fun p => computesIn_iff.2 fun x n => ?_⟩
  have h1 : join p x 1 = x 0 := join_two_mul_add_one p x 0
  rw [he, h1, join_two_mul_add_one]

end TauCeti.Examples.TypeTwo

