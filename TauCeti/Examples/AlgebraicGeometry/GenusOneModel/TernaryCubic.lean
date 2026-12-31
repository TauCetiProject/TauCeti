/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GenusOneModel.TernaryCubic.Hessian

/-!
# Examples of invariants of ternary cubics

The Fermat cubic `x³ + y³ + z³` has `(c₄, c₆, Δ) = (0, 5832, -19683)`. The triangle `xyz` has
`(c₄, c₆, Δ) = (1, -1, 0)`: its discriminant vanishes, but `c₄` and `c₆` do not, and their values
are units, so `c₄` and `c₆` are primitive integral polynomials. The Weierstrass cubic
`y²z - x³ + xz²` has `c₄ = 48`, which fixes the sign of `c₄`. The Hessian of the Fermat cubic is
`-108xyz`, so over a ring in which `108` is a unit, such as `ℚ`, its Hesse pencil is spanned by the
Fermat cubic and `xyz`.
-/

public section

open TauCeti.GenusOneModel TauCeti.GenusOneModel.TernaryCubic

namespace TauCeti.Examples.AlgebraicGeometry.GenusOneModel.TernaryCubic

/-- The invariants of the Fermat cubic `x³ + y³ + z³`. -/
example : let U := (coeffEquiv ℤ).symm ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0]
    c₄ U = 0 ∧ c₆ U = 5832 ∧ Δ U = -19683 := by
  simp [c₄_def, c₆_def, Δ_def, aCurve_def, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

/-- The invariants of the triangle `xyz`. -/
example : let U := (coeffEquiv ℤ).symm ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    c₄ U = 1 ∧ c₆ U = -1 ∧ Δ U = 0 := by
  simp [c₄_def, c₆_def, Δ_def, aCurve_def, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

/-- The Weierstrass cubic `y²z - x³ + xz²` of `y² = x³ - x` has `c₄ = 48`. -/
example : c₄ (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℤ).toTernaryCubic = 48 := by
  simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

/-- The Hessian of the Fermat cubic is `-108xyz`. -/
example : TauCeti.GenusOneModel.TernaryCubic.hessian
    ((coeffEquiv ℤ).symm ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0]) =
    (coeffEquiv ℤ).symm ![0, 0, 0, 0, 0, 0, 0, 0, 0, -108] := by
  rw [LinearEquiv.eq_symm_apply, coeffEquiv_hessian]
  simp

end TauCeti.Examples.AlgebraicGeometry.GenusOneModel.TernaryCubic
