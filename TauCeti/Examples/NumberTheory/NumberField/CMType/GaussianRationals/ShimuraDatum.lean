/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.NumberField.CMType.GaussianRationals.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.ReflexField.CMType

/-!
# The Shimura datum of the Gaussian torus

For the CM type `Φ = {i ↦ I}` of `ℚ(i)` of `TauCeti.GaussianRationalsCMType`, the CM torus datum is
`Res_{ℚ(i)/ℚ} 𝔾ₘ` with the homomorphism `h_Φ`. Its reflex field is `ℚ(I)`
(`reflexField_shimuraDatum_Φ`), unlike that of a split torus, which is `ℚ`
(`TauCeti.Shimura.PureDatum.reflexField_ofTorus_eq_bot`). The complementary type
`ιΦ = {i ↦ -I}` gives a different homomorphism with the same reflex field
(`reflexField_shimuraDatum_star_Φ`).
-/

public section

open IntermediateField

namespace TauCeti.GaussianRationalsCMType

/-- **The Gaussian torus with `h_Φ` for `Φ = {i ↦ I}` has reflex field `ℚ(I)`.** -/
theorem reflexField_shimuraDatum_Φ : Φ.shimuraDatum.reflexField = ℚ⟮Complex.I⟯ := by
  rw [CMType.reflexField_shimuraDatum, reflexField_Φ]

/-- The Gaussian torus with `h_{ιΦ}` for `ιΦ = {i ↦ -I}` also has reflex field `ℚ(I)`. -/
theorem reflexField_shimuraDatum_star_Φ :
    (star Φ).shimuraDatum.reflexField = ℚ⟮Complex.I⟯ := by
  rw [CMType.reflexField_shimuraDatum, CMType.reflexField_star, reflexField_Φ]

end TauCeti.GaussianRationalsCMType
