/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits

/-!
# Properties of morphisms to the terminal scheme

The terminal scheme is the spectrum of `ℤ`, or of `ULift ℤ` in a higher universe. So a property of
morphisms of schemes that respects isomorphisms holds for the morphism from `Spec R` to the
terminal scheme exactly when it holds for `Spec R ⟶ Spec (ULift ℤ)`
(`CategoryTheory.MorphismProperty.terminal_from_Spec_iff`). This turns statements about schemes
over the terminal scheme into statements about homomorphisms of rings.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace CategoryTheory.MorphismProperty

/-- A property of morphisms of schemes that respects isomorphisms holds for the morphism from
`Spec R` to the terminal scheme if and only if it holds for `Spec.map g`, where `g` is the
homomorphism `ULift ℤ ⟶ R`. -/
theorem terminal_from_Spec_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {R : CommRingCat.{u}} (g : CommRingCat.of (ULift.{u} ℤ) ⟶ R) :
    P (terminal.from (Spec R)) ↔ P (Spec.map g) := by
  have := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal (terminal.from _)
  rw [← terminal.comp_from (Spec.map g), P.cancel_right_of_respectsIso]

end CategoryTheory.MorphismProperty
