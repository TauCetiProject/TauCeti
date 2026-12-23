/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Computability.TypeTwo.Interpreter

/-!
# Regression examples: the fixed interpreter

The program of the interpreter is chosen before the map: one program computes both the identity
and the shift, each from its own advice table. By the characterization, the map
`x ↦ (n ↦ x (x 0))`, which needs prefixes of unbounded length, is computable relative to some
advice stream.
-/

open TauCeti.Oracle.Single TauCeti.TypeTwo

-- One program computes the identity and the shift, each from its own advice table.
example : ∃ e : Code,
    ComputesIn (adviceTable fun x => x) e (fun x => x) ∧
      ComputesIn (adviceTable fun x n => x (n + 1)) e (fun x n => x (n + 1)) := by
  obtain ⟨e, he⟩ := exists_interpreter
  refine ⟨e, he _ continuous_id, he _ ?_⟩
  exact continuous_iff_forall_exists_cylinder.2 fun _ n =>
    ⟨n + 2, fun _ hy => PiNat.mem_cylinder_iff.1 hy (n + 1) (by omega)⟩

-- The map `x ↦ (n ↦ x (x 0))` is computable relative to some advice stream.
example : ∃ p, Type2ComputableIn p fun (x : ℕ → ℕ) (_ : ℕ) => x (x 0) := by
  refine continuous_iff_exists_type2ComputableIn.1 <|
    continuous_iff_forall_exists_cylinder.2 fun x _ => ⟨max 1 (x 0 + 1), fun y hy => ?_⟩
  have h := PiNat.mem_cylinder_iff.1 hy
  rw [h 0 (by omega), h (x 0) (by omega)]
