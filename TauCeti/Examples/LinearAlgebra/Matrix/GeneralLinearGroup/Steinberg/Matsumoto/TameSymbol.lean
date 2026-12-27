/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Matsumoto.TameSymbol
public import TauCeti.NumberTheory.KTheory.Rat.SymbolGroup

import TauCeti.NumberTheory.Padics.PadicVal.Rat

/-!
# Checks for the tame symbol on `K₂`

Values of the tame symbol `K₂(ℚ) → 𝔽₅ˣ` of the `5`-adic valuation, with its residue field
identified with `ZMod 5`, which fix the sign and the order of the arguments:

* the Steinberg symbol `{2, 5}` goes to `2` and `{5, 2}` to `2⁻¹ = 3`;
* `{2, 3}` goes to `1`, as `2` and `3` are units at `5`;
* `{5, 5}` goes to `-1 = 4`, which the sign `(-1) ^ (v(f) v(g))` in the definition accounts for;
* as `2` generates `𝔽₅ˣ`, the tame symbol is onto.
-/

public section

namespace TauCeti.Examples.AlgebraicK2TameSymbol

open AlgebraicK2 SymbolGroup

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The rational number `n ≠ 0` as a unit. -/
private abbrev u (n : ℕ) [NeZero n] : ℚˣ := Units.mk0 n (Nat.cast_ne_zero.2 (NeZero.ne n))

/-- The tame symbol `K₂(ℚ) → 𝔽₅ˣ` at `5`, read in `ZMod 5`. -/
private noncomputable abbrev tame5 : AlgebraicK2 ℚ →* (ZMod 5)ˣ :=
  (Units.map (Rat.residueFieldPadicValuationEquiv 5 : _ →* ZMod 5)).comp
    (Rat.padicValuation 5).algebraicK2TameSymbolHom

private theorem tame5_steinbergSymbol (a b : ℚˣ) :
    tame5 (steinbergSymbol a b (.all _ _)) = (ratTameHom 5 (symbol a b)).toMul := by
  rw [ratTameHom_apply, toMul_ofMul, Valuation.tameSymbolHom_symbol, toMul_ofMul,
    MonoidHom.comp_apply, Valuation.algebraicK2TameSymbolHom_steinbergSymbol]

private theorem tame5_two_five :
    (tame5 (steinbergSymbol (u 2) (u 5) (.all _ _)) : ZMod 5) = 2 := by
  rw [tame5_steinbergSymbol, coe_ratTameHom_symbol_of_padicValRat_eq_one
    (padicValRat.natCast_eq_zero_of_lt (by norm_num)) (padicValRat.self (by norm_num))]
  simp

example : (tame5 (steinbergSymbol (u 2) (u 5) (.all _ _)) : ZMod 5) = 2 := tame5_two_five

example : (tame5 (steinbergSymbol (u 5) (u 2) (.all _ _)) : ZMod 5) = 3 := by
  have h : tame5 (steinbergSymbol (u 5) (u 2) (.all _ _)) =
      (tame5 (steinbergSymbol (u 2) (u 5) (.all _ _)))⁻¹ := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
      Valuation.algebraicK2TameSymbolHom_steinbergSymbol,
      Valuation.algebraicK2TameSymbolHom_steinbergSymbol, Valuation.tameSymbol_swap, map_inv]
  rw [h, Units.val_inv_eq_inv_val, tame5_two_five]
  exact inv_eq_of_mul_eq_one_right (by decide)

example : tame5 (steinbergSymbol (u 2) (u 3) (.all _ _)) = 1 := by
  rw [tame5_steinbergSymbol, ratTameHom_symbol_of_padicValRat_eq_zero
    (padicValRat.natCast_eq_zero_of_lt (by norm_num))
    (padicValRat.natCast_eq_zero_of_lt (by norm_num)), toMul_zero]

example : (tame5 (steinbergSymbol (u 5) (u 5) (.all _ _)) : ZMod 5) = 4 := by
  rw [tame5_steinbergSymbol, coe_ratTameHom_symbol, Units.val_mk0, padicValRat.self (by norm_num)]
  have h : ((-1) ^ ((1 : ℤ) * 1) * ((5 : ℕ) : ℚ) ^ (1 : ℤ) * ((5 : ℕ) : ℚ) ^ (-1 : ℤ) : ℚ) =
      -1 := by
    norm_num
  rw [h, Rat.cast_neg, Rat.cast_one]
  decide

example : Function.Surjective tame5 := by
  intro a
  obtain ⟨n, hn⟩ : ∃ n : Fin 4, (2 : ZMod 5) ^ (n : ℕ) = a := by revert a; decide
  exact ⟨steinbergSymbol (u 2) (u 5) (.all _ _) ^ (n : ℕ), Units.ext (by
    rw [map_pow, Units.val_pow_eq_pow_val, tame5_two_five, hn])⟩

end TauCeti.Examples.AlgebraicK2TameSymbol
