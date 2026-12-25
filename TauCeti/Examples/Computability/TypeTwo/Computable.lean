/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Halting
public import TauCeti.Computability.TypeTwo.Computable

/-!
# Regression examples: Type-2 computability relative to an advice stream

One program computes every constant map at a stream `a` relative to the advice `a`: on the input
`n` it reads the join at the even address `2 n`. So the quantifier order of the definition matters:
if the advice could depend on the input, the advice `F x` would make this program compute every
map `F`.

The advice is needed: the halting stream, `1` at the codes of the programs that halt on `0` and
`0` elsewhere, is not computable, so the constant map at it is computable relative to the
advice it provides and is not Type-2 computable.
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

