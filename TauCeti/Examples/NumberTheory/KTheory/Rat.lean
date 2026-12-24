/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KTheory.Rat.AlgebraicK2

import TauCeti.NumberTheory.Padics.PadicVal.Rat

/-!
# Checks for the computation of `K₂(ℚ)`

Values of the tame symbols of `ℚ`, which fix the sign and the order of the arguments:

* at `5`, the tame symbol of `{2, 5}` is `2` and that of `{5, 2}` is `2⁻¹ = 3`;
* at an odd prime `p`, the tame symbols of `{-1, p}` and `{p, p}` are `-1`, and not `1`; that of
  `{-1, p}` is trivial at the other primes, and that of `{p, p}` depends on the sign
  `(-1) ^ (v(f) v(g))` in the definition;
* `{2, -1} = 0`, as `2 + (-1) = 1`;
* `{2, 3}` does not come from `K₂(ℤ)`, since its tame symbol at `3` is `2 = -1`.
-/

public section

namespace TauCeti.Examples.RatK2

open SymbolGroup

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

/-- The rational number `n ≠ 0` as a unit. -/
private abbrev u (n : ℕ) [NeZero n] : ℚˣ := Units.mk0 n (Nat.cast_ne_zero.2 (NeZero.ne n))

private theorem coe_ratTameHom_two_five :
    ((ratTameHom 5 (symbol (u 2) (u 5))).toMul : ZMod 5) = 2 := by
  rw [coe_ratTameHom_symbol_of_padicValRat_eq_one
    (padicValRat.natCast_eq_zero_of_lt (by norm_num)) (padicValRat.self (by norm_num))]
  simp

example : ((ratTameHom 5 (symbol (u 5) (u 2))).toMul : ZMod 5) = 3 := by
  rw [symbol_swap, map_neg, toMul_neg, Units.val_inv_eq_inv_val, coe_ratTameHom_two_five]
  exact inv_eq_of_mul_eq_one_right (by decide)

/-- The tame symbol of `{-1, p}` at `p` is `-1`. -/
private theorem ratTameHom_neg_one_self (p : ℕ) [Fact p.Prime] [NeZero p] :
    ratTameHom p (symbol (-1) (u p)) = .ofMul (-1) := by
  apply Additive.toMul.injective
  ext
  rw [coe_ratTameHom_symbol_of_padicValRat_eq_one (by simp)
    (padicValRat.self (Fact.out : p.Prime).one_lt)]
  simp

/-- The tame symbol of `{-1, p}` at every prime `q ≠ p` is trivial. -/
example (p q : ℕ) [Fact p.Prime] [Fact q.Prime] [NeZero p] (h : q ≠ p) :
    ratTameHom q (symbol (-1) (u p)) = 0 :=
  ratTameHom_symbol_of_padicValRat_eq_zero (by simp)
    (by simpa using padicValRat.prime_pow_eq_zero (Fact.out : p.Prime) h 1)

example (p : ℕ) [Fact p.Prime] [NeZero p] : ratTameHom p (symbol (u p) (u p)) = .ofMul (-1) := by
  rw [symbol_self, symbol_swap, map_neg, ratTameHom_neg_one_self, ← ofMul_inv, inv_neg_one]

example : symbol (u 2) (-1) = 0 :=
  symbol_eq_zero_of_add_eq_one (by norm_num)

example : steinbergSymbol (u 2) (u 3) (.all _ _) ∉
    (AlgebraicK2.map (Int.castRingHom ℚ)).range := by
  rintro ⟨x, hx⟩
  have h : AlgebraicK2.ratTotalTameHom (.ofMul (steinbergSymbol (u 2) (u 3) (.all _ _))) = 0 :=
    (AlgebraicK2.exact_map_intCast_ratTotalTameHom _).2 ⟨.ofMul x, congrArg Additive.ofMul hx⟩
  have h' (p : Nat.Primes) : ratTameHom p (symbol (u 2) (u 3)) = 0 := by
    rw [← AlgebraicK2.ratTotalTameHom_steinbergSymbol _ _ (.all _ _), h, DirectSum.zero_apply]
  have h3 := h' ⟨3, Nat.prime_three⟩
  have h2 := coe_ratTameHom_symbol_of_padicValRat_eq_one (p := 3) (f := u 2) (g := u 3)
    (padicValRat.natCast_eq_zero_of_lt (by norm_num)) (padicValRat.self (by norm_num))
  rw [h3] at h2
  exact absurd (a := (1 : ZMod 3) = 2) (by simpa using h2) (by decide)

end TauCeti.Examples.RatK2
