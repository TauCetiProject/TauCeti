/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Walsh
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic

/-!
# Spin products as Walsh characters

`TauCeti.prod_spin_eq_walsh` identifies products of the real spin encodings of a Boolean
configuration with Walsh characters after sending each bit to its value in `ZMod 2`.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*}

/-- Spin products are the Walsh characters on the corresponding `ZMod 2` configuration. -/
theorem prod_spin_eq_walsh (S : Finset ι) (x : ι → Bool) :
    ∏ i ∈ S, spin x i = walsh S (fun i ↦ (x i).toNat) := by
  rw [walsh_def]
  apply prod_congr rfl
  intro i _
  cases h : x i <;> simp [h, Bool.toNat, ZMod.val_one]

end TauCeti
