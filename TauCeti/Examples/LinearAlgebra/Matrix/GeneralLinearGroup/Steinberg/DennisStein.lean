/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.DennisStein.GeneratorMap

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.DennisStein.Relations
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.DennisStein.SymbolGroup
import TauCeti.RingTheory.MilnorK.Grading
import TauCeti.RingTheory.MilnorK.Sign

/-!
# Checks for the Dennis–Stein relations

The Dennis–Stein symbols `⟨2, s⟩` in `K₂(ℤ/4)`, where every pair `(2, s)` is admissible:

* `⟨2, 1⟩ = 1`;
* `⟨2, 1⟩ ⟨2, 2⟩ = ⟨2, -1⟩`, an instance of D2 since `1 + 2 - 2 * 1 * 2 = -1`;
* `⟨2, -1⟩² = 1`, by D2 since `(-1) + (-1) - 2 * (-1) * (-1) = 0`;
* `⟨2, 2⟩ = {-1, -1}`, although neither entry is a unit.

The convention matters: with the symbol of the older literature, defined when `1 + r s` is a unit,
the third entry of D2 would be `s + t + r s t`.

Over an ordered field, such as `ℚ` or `ℝ`, the symbol `⟨-1, -2⟩` is the class `{-1, -1}`, which is
not zero. In the older convention `(-1, -2)` would give `⟨1, -2⟩ = 0`.
-/

public section

namespace TauCeti.Examples.DennisSteinRelations

/-- Every pair `(2, s)` over `ℤ/4` is admissible. -/
theorem isUnit_one_sub_two_mul (s : ZMod 4) : IsUnit (1 - 2 * s) :=
  IsUnit.of_mul_eq_one (1 - 2 * s) (by revert s; decide)

/-- The symbol `⟨2, s⟩` in `K₂(ℤ/4)`. -/
noncomputable abbrev twoSymbol (s : ZMod 4) : AlgebraicK2 (ZMod 4) :=
  dennisSteinSymbol 2 s (.all _ _) (isUnit_one_sub_two_mul s)

/-- D2 for the symbols `⟨2, s⟩`. -/
theorem twoSymbol_mul (s t : ZMod 4) :
    twoSymbol s * twoSymbol t = twoSymbol (s + t - 2 * s * t) :=
  dennisSteinSymbol_mul_dennisSteinSymbol _ _ _ _

/-- `⟨2, 1⟩ = 1`. -/
example : twoSymbol 1 = 1 := dennisSteinSymbol_one_right _ _ _

/-- `⟨2, 1⟩ ⟨2, 2⟩ = ⟨2, -1⟩`. -/
theorem twoSymbol_one_mul_two : twoSymbol 1 * twoSymbol 2 = twoSymbol (-1) := by
  rw [twoSymbol_mul, show (1 + 2 - 2 * 1 * 2 : ZMod 4) = -1 by decide]

/-- `⟨2, -1⟩² = 1`. -/
example : twoSymbol (-1) ^ 2 = 1 := by
  rw [sq, twoSymbol_mul, show (-1 + -1 - 2 * -1 * -1 : ZMod 4) = 0 by decide]
  exact dennisSteinSymbol_zero_right _ _ _

/-- The symbol `⟨2, 2⟩` of two nonunits of `ℤ/4` is the Steinberg symbol `{-1, -1}`. -/
theorem twoSymbol_two : twoSymbol 2 =
    steinbergSymbol (-1) (-1) (.all _ _) := by
  have h := twoSymbol_one_mul_two
  rw [twoSymbol, dennisSteinSymbol_one_right, one_mul] at h
  have hu : (isUnit_one_sub_two_mul (-1)).unit = -1 := Units.ext (by
    rw [IsUnit.unit_spec]; decide)
  have key := dennisSteinSymbol_eq_steinbergSymbol_right (-1 : (ZMod 4)ˣ) (.all (2 : ZMod 4) _)
    (isUnit_one_sub_two_mul (-1))
  rw [h]
  simpa only [hu, Units.val_neg, Units.val_one] using key

/-- The generator map `D(ℤ/4) →+ K₂(ℤ/4)` sends `⟨2, 2⟩` to `{-1, -1}`. -/
example : DennisSteinGroup.toAlgebraicK2 (ZMod 4) (.symbol 2 2) =
    .ofMul (steinbergSymbol (-1) (-1) (.all _ _)) := by
  rw [DennisSteinGroup.toAlgebraicK2_symbol (isUnit_one_sub_two_mul 2), ← twoSymbol_two]

section OrderedField

variable (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- `⟨-1, -2⟩ = {-1, -1}` is nonzero in `D(F)` for an ordered field `F`. -/
theorem symbol_neg_one_neg_two_ne_zero : DennisSteinGroup.symbol (-1 : F) (-2) ≠ 0 := by
  have hu : IsUnit (1 - ((-1 : Fˣ) : F) * -2) := ⟨-1, by push_cast; ring⟩
  have h : DennisSteinGroup.equivSymbolGroup F (.symbol (-1) (-2)) = .symbol (-1) (-1) := by
    have hval : hu.unit = -1 := Units.ext (by rw [IsUnit.unit_spec]; push_cast; ring)
    have := DennisSteinGroup.equivSymbolGroup_symbol_unit (-1 : Fˣ) hu
    rw [hval] at this
    simpa only [Units.val_neg, Units.val_one] using this
  intro h₀
  rw [h₀, map_zero] at h
  refine MilnorK.ofUnit_neg_one_pow_ne_zero (R := F) 2 ?_
  rw [sq, ← MilnorK.coe_degreeTwoEquiv_symm_symbol, ← h, map_zero, ZeroMemClass.coe_zero]

/-- The Dennis–Stein symbol `⟨-1, -2⟩` is nontrivial in `K₂(F)` for an ordered field `F`. -/
example : DennisSteinGroup.toAlgebraicK2 F (.symbol (-1) (-2)) ≠ 0 := fun h ↦
  symbol_neg_one_neg_two_ne_zero F <|
    (DennisSteinGroup.toAlgebraicK2_bijective F).injective (h.trans (map_zero _).symm)

end OrderedField

end TauCeti.Examples.DennisSteinRelations
