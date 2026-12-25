/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data.Torsion

/-!
# The finite Heisenberg datum takes roots of unity as values

Let `E` be a CM field with Weil data `W`. The finite Heisenberg datum `β_f(x, y) = ψ₀(½ y* x)`
(`TauCeti.WeilData.finiteDatum`) is a value of the self-dual character `ψ₀`, so it is a root of
unity (`TauCeti.WeilData.isOfFinOrder_finiteDatum`). With the semicharacter
(`TauCeti.WeilData.isOfFinOrder_semichar`), every scalar in the composition law
`TauCeti.WeilData.finHeisenbergOp_finHeisenbergOp` is a root of unity
(`TauCeti.WeilData.isOfFinOrder_finHeisenbergOp_scalar`): it is integral at every prime, and all
its conjugates have absolute value `1`.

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

/-- The values of the finite Heisenberg datum `β_f(x, y) = ψ₀(½ y* x)` are roots of unity. -/
theorem isOfFinOrder_finiteDatum {n : Type*} [Fintype n] [DecidableEq n] (x y : n → 𝔸ᶠ[E]) :
    IsOfFinOrder (W.finiteDatum n x y) := by
  rw [finiteDatum_apply]
  exact W.isOfFinOrder_coe_selfDualAddChar _

/-- The scalar `(σ(x) σ(y) / σ(x + y)) β_f(x, y)` of the composition law
`TauCeti.WeilData.finHeisenbergOp_finHeisenbergOp`, with `σ` the semicharacter, is a root of
unity. -/
theorem isOfFinOrder_finHeisenbergOp_scalar {n : Type*} [Fintype n] [DecidableEq n]
    (x y : n → 𝔸ᶠ[E]) :
    IsOfFinOrder (((W.semichar x * W.semichar y / W.semichar (x + y) : Circle) : ℂ) *
      W.finiteDatum n x y) := by
  have h : IsOfFinOrder (W.semichar x * W.semichar y / W.semichar (x + y)) := by
    rw [div_eq_mul_inv]
    exact ((W.isOfFinOrder_semichar _).mul (W.isOfFinOrder_semichar _)).mul
      (W.isOfFinOrder_semichar _).inv
  exact (Circle.coeHom.isOfFinOrder h).mul (W.isOfFinOrder_finiteDatum _ _)

end TauCeti.WeilData
