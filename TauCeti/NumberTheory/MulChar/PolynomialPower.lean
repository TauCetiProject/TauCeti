/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.RingTheory.Polynomial.PowerReduction

/-!
# Reducing a polynomial inside a multiplicative character

Extracting a maximal scalar power from a polynomial lowers the character order and preserves
the radical. Over a perfect field, `TauCeti.Polynomial.exists_map_eq_C_mul_pow_iff` also carries
the resulting power exclusions to the algebraic closure.
-/

public section

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

namespace MulChar

variable {F : Type*} [Field F] [DecidableEq F]

/-- At each input, `χ (f.eval x) = χ a * (χ ^ r) (g.eval x)`. The order of `χ ^ r` is
`orderOf χ / r > 1`, the radicals of `f` and `g` agree, and `g` is not a scalar times an
`e`th power for any nontrivial divisor `e` of the reduced order. -/
theorem exists_apply_eval_eq_mul_pow_apply_eval {T : Type*} [CommMonoidWithZero T]
    (χ : MulChar F T) (hχ : 0 < orderOf χ) {f : F[X]}
    (hf : ¬ ∃ a : F, ∃ g : F[X], f = C a * g ^ orderOf χ) :
    ∃ (r : ℕ) (a : F) (g : F[X]), 0 < r ∧ r ∣ orderOf χ ∧ 1 < orderOf (χ ^ r) ∧
      orderOf (χ ^ r) = orderOf χ / r ∧ a ≠ 0 ∧ f = C a * g ^ r ∧ radical f = radical g ∧
      (∀ e : ℕ, e ∣ orderOf (χ ^ r) → 1 < e → ¬ ∃ b : F, ∃ h : F[X], g = C b * h ^ e) ∧
      ∀ x : F, χ (f.eval x) = χ a * (χ ^ r) (g.eval x) := by
  obtain ⟨r, a, g, hr, hd, hq, ha, hfg, hrad, hprim⟩ :=
    TauCeti.Polynomial.exists_maximal_eq_C_mul_pow hχ hf
  have ho := orderOf_pow_of_dvd hr.ne' hd
  refine ⟨r, a, g, hr, hd, ho ▸ hq, ho, ha, hfg, hrad, ho ▸ hprim, fun x ↦ ?_⟩
  simp [hfg, MulChar.pow_apply' _ hr.ne']

end MulChar
