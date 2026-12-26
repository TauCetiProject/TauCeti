/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar.Torsion

/-!
# The self-dual character and the semicharacter take roots of unity as values

Let `E` be a CM field with Weil data `W`. The self-dual character `ψ₀` of the finite adeles
(`TauCeti.WeilData.selfDualAddChar`) is a shift of the standard finite adelic character, so its
values are roots of unity. The semicharacter `semi(x) = ψ₀(½ c₀ x* x)`
(`TauCeti.WeilData.semichar`) is a value of `ψ₀`, so it is a root of unity too.

## Main results

* `TauCeti.WeilData.isOfFinOrder_selfDualAddChar`,
  `TauCeti.WeilData.isOfFinOrder_coe_selfDualAddChar`: `ψ₀(z)` is a root of unity.
* `TauCeti.WeilData.isOfFinOrder_semichar`: `semi(x)` is a root of unity.

## Provenance

Adapted from the root-of-unity step of `New.Seesaw.isAdmissibleCombination_weil_vacElem`, which uses
`isOfFinOrder_ψf`, in `src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-- The values of the self-dual character `ψ₀` of the finite adeles are roots of unity. -/
theorem isOfFinOrder_selfDualAddChar (z : 𝔸ᶠ[E]) : IsOfFinOrder (W.selfDualAddChar z) := by
  rw [selfDualAddChar_apply]
  exact GlobalNumberFields.isOfFinOrder_finiteAdeleAddChar _

/-- The values of the self-dual character `ψ₀`, as complex numbers, are roots of unity. -/
theorem isOfFinOrder_coe_selfDualAddChar (z : 𝔸ᶠ[E]) :
    IsOfFinOrder (W.selfDualAddChar z : ℂ) :=
  Circle.coeHom.isOfFinOrder (W.isOfFinOrder_selfDualAddChar z)

/-- The values of the semicharacter `semi(x) = ψ₀(½ c₀ x* x)` are roots of unity. -/
theorem isOfFinOrder_semichar {n : Type*} [Fintype n] (x : n → 𝔸ᶠ[E]) :
    IsOfFinOrder (W.semichar x) := by
  rw [semichar_apply]
  exact W.isOfFinOrder_selfDualAddChar _

end TauCeti.WeilData
