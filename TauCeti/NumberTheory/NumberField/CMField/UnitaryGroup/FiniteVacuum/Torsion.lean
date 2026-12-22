/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum
import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar.Torsion

/-!
# The phases of the finite Heisenberg operators are roots of unity

Let `E` be a CM field with Weil data `W`. The self-dual character `ψ₀` of the finite adeles
(`TauCeti.WeilData.selfDualAddChar`) is a shift of the standard finite adelic character, so its
values are roots of unity. The semicharacter `semi(x) = ψ₀(½ c₀ x* x)` and the finite Heisenberg
datum `β_f(x, y) = ψ₀(½ y* x)` are values of `ψ₀`, so they are roots of unity too. Hence every
scalar in the composition law `TauCeti.WeilData.finHeisenbergOp_finHeisenbergOp` is integral at
every prime, and all its conjugates have absolute value `1`.

## Main results

* `TauCeti.WeilData.isOfFinOrder_selfDualAddChar`: `ψ₀(z)` is a root of unity.
* `TauCeti.WeilData.isOfFinOrder_semichar`: `semi(x)` is a root of unity.
* `TauCeti.WeilData.isOfFinOrder_finiteDatum`: `β_f(x, y)` is a root of unity.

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

variable {n : Type*} [Fintype n]

/-- The values of the semicharacter `semi(x) = ψ₀(½ c₀ x* x)` are roots of unity. -/
theorem isOfFinOrder_semichar (x : n → 𝔸ᶠ[E]) : IsOfFinOrder (W.semichar x) := by
  rw [semichar_apply]
  exact W.isOfFinOrder_selfDualAddChar _

/-- The values of the finite Heisenberg datum `β_f(x, y) = ψ₀(½ y* x)` are roots of unity. -/
theorem isOfFinOrder_finiteDatum [DecidableEq n] (x y : n → 𝔸ᶠ[E]) :
    IsOfFinOrder (W.finiteDatum n x y) := by
  rw [finiteDatum_apply]
  exact W.isOfFinOrder_coe_selfDualAddChar _

end TauCeti.WeilData
