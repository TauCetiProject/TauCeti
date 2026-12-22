/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Nahm.GaussFactor
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Values of the Gauss factor of `Q(n) = n² / 2`

For `Q(n) = n² / 2`, the number `2` is a denominator and a strong period. At the fraction
`a / 3` the Gauss factor is the average of `1` and `(-1) ^ a`. So it is `0` for `a = 1` and `1`
for `a = 2` and `a = 4`. In particular `a = 1` and `a = 4` give the same root of unity but different
Gauss factors: the factor depends on the fraction `a / m`, not only on `e(a / m)`.

## Main results

* `TauCeti.Examples.isQuadraticDenominator_one_two`,
  `TauCeti.Examples.isQuadraticStrongPeriod_one_two`: the modulus `2` is admissible.
* `TauCeti.Examples.nahmGaussFactor_one_two`: the Gauss factor at `a / 3` as an average of two
  phases.
-/

public section

namespace TauCeti.Examples

open ZMod

/-- The modulus `2` is a denominator of `Q(n) = n² / 2`. -/
theorem isQuadraticDenominator_one_two :
    IsQuadraticDenominator (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 2 :=
  ⟨two_pos, fun n ↦ ⟨n 0 ^ 2, by simp [quadraticExponent_def, dotProduct]; ring⟩⟩

/-- The modulus `2` is a strong period of `Q(n) = n² / 2`. -/
theorem isQuadraticStrongPeriod_one_two :
    IsQuadraticStrongPeriod (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 2 :=
  ⟨two_pos, fun n u ↦ ⟨2 * n 0 * u 0 + 2 * u 0 ^ 2, by
    simp [quadraticExponent_def, dotProduct]; ring⟩⟩

/-- At `a / 3` the Gauss factor of `Q(n) = n² / 2` is the average of the two phases. -/
theorem nahmGaussFactor_one_two (a : ℤ) :
    nahmGaussFactor (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 2 a 3 =
      2⁻¹ * (1 + stdAddChar (a : ZMod 2)) := by
  have h3 : ((3 : ℕ) : ZMod 2)⁻¹ = 1 := by
    have h : ((3 : ℕ) : ZMod 2) = 1 := by decide
    rw [h, inv_one]
  have h01 : ∀ x : ZMod 2, ¬(x ≠ 0 ∧ x ≠ 1) := by decide
  have hsum (f : ZMod 2 → ℂ) : ∑ x, f x = f 0 + f 1 :=
    Fintype.sum_eq_add 0 1 (by decide) fun x hx ↦ absurd hx (h01 x)
  rw [nahmGaussFactor_def, h3, ← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp, hsum]
  simp [quadraticExponent_def, dotProduct, ZMod.val_one]

/-- The Gauss factor of `Q(n) = n² / 2` vanishes at `1 / 3`. -/
example : nahmGaussFactor (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 2 1 3 = 0 := by
  -- The lemma is stated for `ZMod (2 * 1)`, which reduces to `ZMod 2`.
  have h : stdAddChar (1 : ZMod 2) = -1 := by simpa using stdAddChar_natCast_self 1
  rw [nahmGaussFactor_one_two, Int.cast_one, h]
  norm_num

/-- The modulus `4` gives the same value. -/
example : nahmGaussFactor (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 4 1 3 =
    nahmGaussFactor (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 2 1 3 :=
  nahmGaussFactor_eq_of_dvd isQuadraticDenominator_one_two isQuadraticStrongPeriod_one_two
    (by decide) 1 (by decide)

/-- The Gauss factor of `Q(n) = n² / 2` is `1` at `2 / 3`. -/
example : nahmGaussFactor (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 2 2 3 = 1 := by
  have h : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [nahmGaussFactor_one_two, h, AddChar.map_zero_eq_one]
  norm_num

/-- The Gauss factor of `Q(n) = n² / 2` is `1` at `4 / 3`, although `e(4 / 3) = e(1 / 3)`. -/
example : nahmGaussFactor (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 2 4 3 = 1 := by
  have h : ((4 : ℤ) : ZMod 2) = 0 := by decide
  rw [nahmGaussFactor_one_two, h, AddChar.map_zero_eq_one]
  norm_num

end TauCeti.Examples
