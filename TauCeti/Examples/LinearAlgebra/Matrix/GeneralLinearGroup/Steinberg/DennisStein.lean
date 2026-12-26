/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Semireal.Defs
public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.DennisStein.GeneratorMap

import TauCeti.Algebra.Order.Ring.Ordering.PrimeCone
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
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
not zero. Hence `⟨-1, -2⟩` is nonzero in `K₂(R)`, and so in `D(R)`, for every commutative ring `R`
in which `-1` is not a sum of squares. In the older convention `(-1, -2)` would give `⟨1, -2⟩ = 0`.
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

section Semireal

/-- The Dennis–Stein symbol `⟨-1, -2⟩` is nontrivial in `K₂(R)` for a semireal commutative ring `R`,
such as an ordered field. Such a ring has a homomorphism to an ordered field, where
`⟨-1, -2⟩ = {-1, -1}`. -/
theorem toAlgebraicK2_symbol_neg_one_neg_two_ne_zero (R : Type*) [CommRing R] [IsSemireal R] :
    DennisSteinGroup.toAlgebraicK2 R (.symbol (-1) (-2)) ≠ 0 := by
  intro h₀
  obtain ⟨P, hP⟩ := isSemireal_iff_exists_isOrdering.1 ‹IsSemireal R›
  obtain ⟨F, _, _, _, _, φ, -⟩ := (Subsemiring.isOrdering_iff_exists_ringHom P).1 hP
  have hR : IsUnit (1 - (-1 : R) * -2) := ⟨-1, by push_cast; ring⟩
  have h : DennisSteinGroup.symbol (-1 : F) (-2) = 0 := by
    refine (DennisSteinGroup.toAlgebraicK2_bijective F).injective ?_
    have := DennisSteinGroup.map_toAlgebraicK2 φ (.symbol (-1) (-2))
    rw [h₀, DennisSteinGroup.map_symbol φ hR, map_neg, map_neg, map_one, map_ofNat] at this
    rw [← this, toMul_zero, map_one, ofMul_one, map_zero]
  have h' : SymbolGroup.symbol (-1 : Fˣ) (-1) = 0 := by
    simpa [h, one_add_one_eq_two] using
      (DennisSteinGroup.equivSymbolGroup_toDennisSteinGroup (.symbol (-1 : Fˣ) (-1))).symm
  refine MilnorK.ofUnit_neg_one_pow_ne_zero (R := F) 2 ?_
  rw [sq, ← MilnorK.coe_degreeTwoEquiv_symm_symbol, h', map_zero, ZeroMemClass.coe_zero]

/-- `⟨-1, -2⟩` is nonzero in `D(R)` for a semireal commutative ring `R`, such as an ordered
field. -/
theorem symbol_neg_one_neg_two_ne_zero (R : Type*) [CommRing R] [IsSemireal R] :
    DennisSteinGroup.symbol (-1 : R) (-2) ≠ 0 := fun h ↦
  toAlgebraicK2_symbol_neg_one_neg_two_ne_zero R (by rw [h, map_zero])

end Semireal

end TauCeti.Examples.DennisSteinRelations
