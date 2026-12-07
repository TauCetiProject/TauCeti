/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Basic
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Coefficients

/-!
# Checks for the coefficient modules `V_k`

The right action `P ↦ P ∣ γ` of `TauCeti.ModularSymbol.vkSlashRep`, `(P ∣ γ)(X, Y) =
P(dX - cY, -bX + aY)`, is tested against the translation `T = !![1, 1; 0, 1]` on the linear forms
`V_1`:

* `X ∣ T = X` and `Y ∣ T = Y - X`. The substitution `P(aX + bY, cX + dY)` of
  `TauCeti.binaryFormRep` instead sends `X` to `X + Y`, so the two actions differ.

The constants `V_0` carry the trivial representation, so there are no nonzero `V_0`-valued modular
symbols for the full modular group.
-/

public section

open Matrix MulOpposite MvPolynomial
open scoped MatrixGroups

namespace TauCeti.Examples.VkCoefficients

open TauCeti.ModularSymbol

variable {R : Type*} [CommRing R]

/-- The variable `X` as an element of `V_1`. -/
noncomputable abbrev linX : homogeneousSubmodule (Fin 2) R 1 := ⟨X 0, isHomogeneous_X R 0⟩

/-- The variable `Y` as an element of `V_1`. -/
noncomputable abbrev linY : homogeneousSubmodule (Fin 2) R 1 := ⟨X 1, isHomogeneous_X R 1⟩

/-- `X ∣ T = X`. -/
theorem vkSlashRep_T_linX : vkSlashRep R 1 (op !![1, 1; 0, 1]) linX = linX := by
  ext1
  simp

/-- `Y ∣ T = Y - X`. -/
theorem vkSlashRep_T_linY : vkSlashRep R 1 (op !![1, 1; 0, 1]) linY = linY - linX := by
  ext1
  simp [neg_add_eq_sub]

/-- The binary-form action `P(aX + bY, cX + dY)` sends `X` to `X + Y` under `T`. -/
theorem binaryFormRep_T_linX : binaryFormRep R 1 (op !![1, 1; 0, 1]) linX = linX + linY := by
  ext1
  simp [linearSubst_X, Fin.sum_univ_two]

/-- There are no nonzero `V_0(R)`-valued modular symbols for `SL(2, ℤ)`. -/
theorem symb_vkRep_zero_eq_bot : symb (vkRep R (⊤ : Subgroup SL(2, ℤ)) 0) = ⊥ :=
  symb_trivial_eq_bot _

end TauCeti.Examples.VkCoefficients
