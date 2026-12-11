/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.NumberTheory.ModularForms.WeakForm
import Mathlib.NumberTheory.ModularForms.NormTrace
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# The lattice invariants `g₂` and `g₃` are weak forms

For `z ∈ ℍ`, the invariants of the lattice `ℤ z + ℤ` are `g₂ = (4 π⁴ / 3) E₄(z)` and
`g₃ = (8 π⁶ / 27) E₆(z)` (`UpperHalfPlane.g₂_periodPair`, `UpperHalfPlane.g₃_periodPair`). As
multiples of modular forms of level one, they are weak forms of weight `4` and `6` for
`SL(2, ℤ)`.

## Main results

* `UpperHalfPlane.isWeakForm_g₂_periodPair`: `z ↦ g₂(ℤ z + ℤ)` is a weak form of weight `4`.
* `UpperHalfPlane.isWeakForm_g₃_periodPair`: `z ↦ g₃(ℤ z + ℤ)` is a weak form of weight `6`.
-/

public section

open ModularForm TauCeti
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups

namespace UpperHalfPlane

/-- The invariant `g₂` of `ℤ z + ℤ` is a weak form of weight `4` for `SL(2, ℤ)`: it is
`(4 π⁴ / 3) E₄`. -/
theorem isWeakForm_g₂_periodPair : IsWeakForm ⊤ 4 fun z : ℍ ↦ z.periodPair.g₂ := by
  convert (ModularFormClass.isWeakForm (Γ := ⊤) (E₄.restrict
    (𝒢 := (⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (Subgroup.map_le_range _ _))).smul
    (4 * (Real.pi : ℂ) ^ 4 / 3) using 1
  ext z
  simp [g₂_periodPair]

/-- The invariant `g₃` of `ℤ z + ℤ` is a weak form of weight `6` for `SL(2, ℤ)`: it is
`(8 π⁶ / 27) E₆`. -/
theorem isWeakForm_g₃_periodPair : IsWeakForm ⊤ 6 fun z : ℍ ↦ z.periodPair.g₃ := by
  convert (ModularFormClass.isWeakForm (Γ := ⊤) (E₆.restrict
    (𝒢 := (⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (Subgroup.map_le_range _ _))).smul
    (8 * (Real.pi : ℂ) ^ 6 / 27) using 1
  ext z
  simp [g₃_periodPair]

end UpperHalfPlane
