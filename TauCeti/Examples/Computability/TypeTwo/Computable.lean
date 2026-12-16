/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TypeTwo.Computable

/-!
# Regression examples: Type-2 computability relative to an advice stream

One program computes every constant map at a stream `a` relative to the advice `a`: on the input
`n` it reads the join at the even address `2 n`. So the quantifier order of the definition matters:
if the advice could depend on the input, the advice `F x` would make this program compute every
map `F`.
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

end TauCeti.Examples.TypeTwo

