/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Halting
public import TauCeti.Computability.TypeTwo.Computable
import TauCeti.Examples.Computability.SingleOracle.FiniteUse
import TauCeti.Examples.Computability.TypeTwo.Basic

/-!
# Regression examples: Type-2 computability relative to an advice stream

One program computes every constant map at a stream `a` relative to the advice `a`: on the input
`n` it reads the join at the even address `2 n`. So the quantifier order of the definition matters:
if the advice could depend on the input, the advice `F x` would make this program compute every
map `F`. With the advice fixed before the input, the zero test is computable relative to no advice.

The constant map at `a` is computable without advice exactly when `a` is a computable stream, so
advice is needed at a noncomputable `a`. The halting stream, `1` at the codes of the programs that
halt on `0` and `0` elsewhere, is not computable, so the constant map at it is computable relative
to the advice it provides and is not Type-2 computable.

A program returning `O (2 * O 1 + 1)` at every oracle `O` computes `x ↦ (n ↦ x (x 0))` relative to
every advice.
-/

public section

open TauCeti.Oracle.Single TauCeti.TypeTwo

namespace TauCeti.Examples.TypeTwo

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

-- Reading `x 0` and then `x (x 0)` through the join computes `x ↦ (n ↦ x (x 0))`, by one program
-- for every advice.
example : ∃ e : Code, ∀ p, ComputesIn p e fun x _ => x (x 0) := by
  obtain ⟨e, he⟩ := FiniteUse.exists_forall_eval_eq_apply_two_mul_add_one
  refine ⟨e, fun p => computesIn_iff.2 fun x n => ?_⟩
  have h1 : join p x 1 = x 0 := join_two_mul_add_one p x 0
  rw [(he _ _).1, h1, join_two_mul_add_one]

/-- The constant map at the halting stream is computable relative to that stream as advice, but
it is not Type-2 computable. -/
theorem exists_type2ComputableIn_const_not_type2Computable :
    ∃ a : ℕ → ℕ, Type2ComputableIn a (fun _ => a) ∧ ¬ Type2Computable fun _ => a := by
  classical
  let a : ℕ → ℕ := fun k =>
    if (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code k) 0).Dom then 1 else 0
  obtain ⟨e, he⟩ := exists_forall_computesIn_const
  refine ⟨a, type2ComputableIn_iff.2 ⟨e, he a⟩, fun h => ComputablePred.halting_problem 0 ?_⟩
  -- a computable halting stream decides the halting problem on input `0`
  refine ComputablePred.computable_iff.2 ⟨fun c => a (Encodable.encode c) == 1,
    (Primrec.beq.to_comp.comp ((type2Computable_const_iff.1 h).comp Computable.encode)
      (Computable.const 1)), funext fun c => ?_⟩
  by_cases hc : (Nat.Partrec.Code.eval c 0).Dom <;> simp [a, hc]

end TauCeti.Examples.TypeTwo

