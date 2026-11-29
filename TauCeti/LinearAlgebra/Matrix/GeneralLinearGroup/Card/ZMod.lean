/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card

/-!
# The order of `GL₂(ℤ/Nℤ)`

This file derives the factored formula for `Nat.card (GL (Fin 2) (ZMod N))` directly from the
`SL₂(ℤ/Nℤ)` formula `TauCeti.natCard_SL_fin_two_zmod_eq_mul_div` via
`Matrix.card_SL_mul_card_units`.

For `N ≥ 1`, `Nat.card (GL (Fin 2) (ZMod N))` equals
`φ(N) · N · (N / ∏_{p ∈ N.primeFactors} p)² · ∏_{p ∈ N.primeFactors} (p² − 1)` (LMFDB's
`full_torsion_field_degree` when the mod-`N` Galois image is all of `GL₂(ℤ/Nℤ)`). At `N = 0`,
`GL₂(ℤ)` is infinite, so `Nat.card` returns `0` by Mathlib's convention while `0.primeFactors = ∅`.

## Main results

* `TauCeti.natCard_GL_fin_two_zmod_eq_mul_div`:
  `Nat.card (GL (Fin 2) (ZMod N)) =`
  `φ(N) · N · (N / ∏_{p ∈ N.primeFactors} p)² · ∏_{p ∈ N.primeFactors} (p² - 1)`.

## References

* LMFDB, `full_torsion_field_degree` (factored degree formula for `GL₂(ℤ/Nℤ)` at positive levels
  `N ≥ 1`, i.e., `[ℚ(E[N]) : ℚ]` when the mod-`N` image is surjective).
-/

public section

namespace TauCeti

/-- **`Nat.card` of `GL₂(ℤ/N)`** in the factored form
`φ(N) · N · (N / ∏_{p ∈ N.primeFactors} p)² · ∏_{p ∈ N.primeFactors} (p² − 1)` (for `N ≥ 1`,
see the LMFDB `full_torsion_field_degree` citation in the module overview). Holds for all `N : ℕ`:
at `N = 0`, `GL₂(ℤ)` is infinite, so `Nat.card` returns `0` by convention and `0.primeFactors = ∅`.
-/
theorem natCard_GL_fin_two_zmod_eq_mul_div (N : ℕ) :
    Nat.card (GL (Fin 2) (ZMod N)) =
      Nat.totient N * N * (N / ∏ p ∈ N.primeFactors, p) ^ 2 *
        ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by
  rcases eq_or_ne N 0 with rfl | hN
  · have : Infinite (GL (Fin 2) (ZMod 0)) :=
      Infinite.of_injective Matrix.GeneralLinearGroup.upperRightHom
        Matrix.GeneralLinearGroup.injective_upperRightHom
    simp
  have : NeZero N := ⟨hN⟩
  rw [← Matrix.card_SL_mul_card_units, natCard_SL_fin_two_zmod_eq_mul_div,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  ring

end TauCeti
