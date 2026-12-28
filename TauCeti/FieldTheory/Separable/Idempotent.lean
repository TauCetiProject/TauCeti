/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.LinearCombination

/-!
# Proper idempotents modulo a separable reducible polynomial

Let `P` be a polynomial over a commutative ring. If `P` is separable, neither a unit nor
irreducible, it factors as `P = A * B` into coprime non-units, and with `u * A + v * B = 1` the
polynomial `p = u * A` is an idempotent modulo `P` such that neither `p` nor `1 - p` is coprime to
`P` (`Polynomial.exists_idempotent_mod`). Evaluated at a matrix with characteristic polynomial
`P`, such a `p` gives an idempotent matrix different from `0` and `1`.

## Main results

* `Polynomial.exists_idempotent_mod`: every polynomial `P` over a commutative ring has an
  idempotent `p` modulo `P` such that, if `P` is separable, not irreducible and not a unit,
  neither `p` nor `1 - p` is coprime to `P`.

## Provenance

`New.Variety.exists_idempotent_mod` in `Lib/Shimura/TraceFormula/MarkedDefiniteSums.lean` of
lsernau/grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright
2026 Anthropic, PBC), where it is stated over a field.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Every polynomial `P` over a commutative ring has an idempotent `p` modulo `P` such that, if `P`
is separable, not irreducible and not a unit, neither `p` nor `1 - p` is coprime to `P`. -/
theorem exists_idempotent_mod (P : R[X]) :
    ∃ p : R[X], P ∣ p * p - p ∧
      (P.Separable → ¬Irreducible P → ¬IsUnit P → ¬IsCoprime P (1 - p) ∧ ¬IsCoprime P p) := by
  by_cases hP : P.Separable ∧ ¬Irreducible P ∧ ¬IsUnit P
  · -- Factor `P = A * B` into coprime non-units, `u * A + v * B = 1`, and take `p = u * A`.
    obtain ⟨h_sep, h_red, h_unit⟩ := hP
    obtain ⟨A, B, hA, hB, rfl⟩ : ∃ A B : R[X], ¬IsUnit A ∧ ¬IsUnit B ∧ P = A * B :=
      (irreducible_or_factor h_unit).resolve_left h_red
    obtain ⟨u, v, huv⟩ : IsCoprime A B := h_sep.isCoprime
    have h_dvd : A * B ∣ u * A * (u * A) - u * A := ⟨-u * v, by linear_combination u * A * huv⟩
    have h_one_sub : ¬IsCoprime (A * B) (1 - u * A) := fun h ↦ by
      rw [← huv, add_sub_cancel_left] at h
      exact hB (isCoprime_self.1 h.of_mul_left_right.of_mul_right_right)
    have h_self : ¬IsCoprime (A * B) (u * A) := fun h ↦
      hA (isCoprime_self.1 h.of_mul_left_left.of_mul_right_right)
    exact ⟨u * A, h_dvd, fun _ _ _ ↦ ⟨h_one_sub, h_self⟩⟩
  · exact ⟨0, by simp, fun h_sep h_red h_unit ↦ absurd ⟨h_sep, h_red, h_unit⟩ hP⟩

end Polynomial
