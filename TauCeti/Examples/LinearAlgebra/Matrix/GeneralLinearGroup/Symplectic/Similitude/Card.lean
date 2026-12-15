/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Card
import TauCeti.LinearAlgebra.SymplecticGroup.Card
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# The orders of `Sp₄(𝔽_ℓ)` and `GSp₄(𝔽_ℓ)` at small primes

These examples evaluate the order formulas at `ℓ = 2` and `ℓ = 3`:

* `|GSp₄(𝔽₂)| = 1 · 16 · 3 · 15 = 720`: over `𝔽₂` the multiplier is trivial, so
  `GSp₄(𝔽₂) = Sp₄(𝔽₂)`;
* `|Sp₄(𝔽₃)| = 81 · 8 · 80 = 51840` and `|GSp₄(𝔽₃)| = 2 · 51840 = 103680`, the multiplier having
  the two values `±1`.
-/

open TauCeti

example : Nat.card (GSp (Fin 2) (ZMod 2)) = 720 := by
  rw [GSp.card_fin_two_zmod]
  norm_num

example : Nat.card (Matrix.symplecticGroup (Fin 2) (ZMod 3)) = 51840 := by
  rw [Matrix.card_symplecticGroup_field, Nat.card_zmod]
  simp [Finset.prod_range_succ]

example : Nat.card (GSp (Fin 2) (ZMod 3)) = 103680 := by
  rw [GSp.card_fin_two_zmod]
  norm_num
