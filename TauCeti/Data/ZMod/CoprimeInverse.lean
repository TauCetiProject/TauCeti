/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq
import TauCeti.Data.ZMod.Units

/-!
# Coprime representatives of modular inverses

A natural number coprime to a modulus has a natural inverse representative that is also coprime
to the modulus. These representatives let coprime power maps be inverted by another coprime power.
-/

public section

/-- A number prime to `n` has an inverse modulo `n` that is also prime to `n`. -/
theorem Nat.Coprime.exists_coprime_mul_modEq_one {m n : ℕ} (h : m.Coprime n) :
    ∃ m' : ℕ, m'.Coprime n ∧ m * m' ≡ 1 [MOD n] := by
  have hm := ZMod.mul_val_inv_modEq_one h
  exact ⟨((m : ZMod n)⁻¹).val, Nat.coprime_of_mul_modEq_one m (by rwa [Nat.mul_comm]), hm⟩
