/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import TauCeti.NumberTheory.ModularForms.Order.OfVanishing
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

/-!
# The orders of vanishing of `E₄` at `ρ` and of `E₆` at `i`

`E₄` has a simple zero at the elliptic point `ρ = e^{2πi/3}` and `E₆` a simple zero at `i`, as
analytic orders in the coordinate of `ℂ` (`TauCeti.ModularForm.analyticOrderAt_E₄_comp_ofComplex_ρ`,
`TauCeti.ModularForm.analyticOrderAt_E₆_comp_ofComplex_I`). This file reads them as the orders of
vanishing `TauCeti.orderOfVanishingAt` that enter the valence formulas.

## Main results

* `TauCeti.ModularForm.orderOfVanishingAt_E₄_ρ`: `E₄` vanishes to order `1` at `ρ`.
* `TauCeti.ModularForm.orderOfVanishingAt_E₆_I`: `E₆` vanishes to order `1` at `i`.
-/

public section

open UpperHalfPlane ModularForm
open _root_.UpperHalfPlane (I)

namespace TauCeti.ModularForm

/-- `E₄` has a simple zero at `ρ`. -/
theorem orderOfVanishingAt_E₄_ρ : orderOfVanishingAt E₄ ρ = 1 := by
  rw [orderOfVanishingAt_def,
    (UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo E₄)
      ρ.im_pos).meromorphicOrderAt_eq,
    analyticOrderAt_E₄_comp_ofComplex_ρ, ENat.map_one, WithTop.untop₀_coe, Nat.cast_one]

/-- `E₆` has a simple zero at `i`. -/
theorem orderOfVanishingAt_E₆_I : orderOfVanishingAt E₆ I = 1 := by
  rw [orderOfVanishingAt_def,
    (UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo E₆)
      I.im_pos).meromorphicOrderAt_eq, coe_I,
    analyticOrderAt_E₆_comp_ofComplex_I, ENat.map_one, WithTop.untop₀_coe, Nat.cast_one]

end TauCeti.ModularForm
