/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finitely many strict inequalities in a small parameter

Over a linearly ordered field, finitely many strict inequalities `ε * c i < d i` with `0 < d i`
hold for every small enough positive `ε` (`TauCeti.exists_pos_forall_mul_lt`). This is the
perturbation step of genericity arguments: a strict inequality that holds at `ε = 0` survives a
small perturbation. It follows from Mathlib's `Pi.exists_forall_pos_add_lt`.
-/

public section

namespace TauCeti

variable {𝕜 ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Finite ι]

/-- Finitely many strict inequalities `ε * c i < d i` with `0 < d i` hold for all small positive
`ε`. -/
theorem exists_pos_forall_mul_lt (c : ι → 𝕜) {d : ι → 𝕜} (hd : ∀ i, 0 < d i) :
    ∃ δ : 𝕜, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → ∀ i, ε * c i < d i := by
  have hc (i : ι) : 0 < |c i| + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => 0)
    (y := fun i => d i / (|c i| + 1)) fun i => div_pos (hd i) (hc i)
  refine ⟨δ, hδ, fun ε hε hεδ i => ?_⟩
  have h1 : ε * (|c i| + 1) < d i := (lt_div_iff₀ (hc i)).1 (hεδ.trans (by simpa using h i))
  nlinarith [le_abs_self (c i)]

end TauCeti
