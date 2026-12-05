/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ArthurParameter.DeterminantSignKernel
import Mathlib.Data.Fin.VecNotation

/-!
# Checks for the determinant constraint on sign vectors

* A single summand of dimension three (the parameter of dual `SO₃`) leaves only the zero sign
  vector, although the unrestricted sign group is `ZMod 2`.
* With no summands the kernel is the whole (trivial) sign group.
* For two odd-dimensional summands, membership is `s 0 = s 1`, and two of the four sign vectors
  are admissible.
* For dimensions `(1, 2)`, membership is `s 0 = 0`: the sign of the even block stays free.
-/

public section

open TauCeti

namespace TauCeti.Examples.RepresentationTheory.ArthurParameter

/-- One summand of dimension three: only the zero sign vector is admissible. -/
example : determinantSignKernel (fun _ : Unit ↦ 3) = ⊥ :=
  determinantSignKernel_eq_bot_iff.2 ⟨inferInstance, fun _ ↦ by decide⟩

/-- One summand of dimension three: the central sign vector is not admissible. -/
example : (1 : Unit → ZMod 2) ∉ determinantSignKernel (fun _ : Unit ↦ 3) := by
  rw [one_mem_determinantSignKernel_iff]
  decide

/-- No summands: every sign vector is admissible. -/
example (d : Empty → ℕ) : determinantSignKernel d = ⊤ :=
  determinantSignKernel_eq_top_iff.2 isEmptyElim

/-- Two odd-dimensional summands: membership is `s 0 = s 1`. -/
example (s : Fin 2 → ZMod 2) : s ∈ determinantSignKernel ![1, 3] ↔ s 0 = s 1 := by
  rw [mem_determinantSignKernel_iff]
  revert s
  decide

/-- Two odd-dimensional summands: exactly two sign vectors are admissible. -/
example : Nat.card (determinantSignKernel ![1, 3]) = 2 :=
  card_determinantSignKernel (i := 0) (by decide)

/-- Dimensions `(1, 2)`: membership is `s 0 = 0`. -/
example (s : Fin 2 → ZMod 2) : s ∈ determinantSignKernel ![1, 2] ↔ s 0 = 0 := by
  rw [mem_determinantSignKernel_iff]
  revert s
  decide

end TauCeti.Examples.RepresentationTheory.ArthurParameter
