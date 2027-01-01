/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.UniversalEnveloping

/-!
# Naturality of the lift to a universal enveloping algebra

A homomorphism `φ` from a Lie algebra `L` to an associative algebra `A` extends to an algebra
homomorphism `UniversalEnvelopingAlgebra.lift R φ` on the enveloping algebra. This file shows that
the extension is natural in the target `A`. Naturality in `L` is
`TauCeti.UniversalEnvelopingAlgebra.lift_comp_map`.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.comp_lift`: an algebra homomorphism after the extension of `φ`
  is the extension of the composite.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R] {L A B : Type*} [LieRing L] [LieAlgebra R L] [Ring A]
  [Algebra R A] [Ring B] [Algebra R B]

/-- An algebra homomorphism `g` after the lift of `φ` is the lift of `g ∘ φ`. -/
theorem comp_lift (g : A →ₐ[R] B) (φ : L →ₗ⁅R⁆ A) :
    g.comp (_root_.UniversalEnvelopingAlgebra.lift R φ) =
      _root_.UniversalEnvelopingAlgebra.lift R ((g : A →ₗ⁅R⁆ B).comp φ) := by
  refine _root_.UniversalEnvelopingAlgebra.hom_ext R (LieHom.ext fun x ↦ ?_)
  simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
    _root_.UniversalEnvelopingAlgebra.lift_ι_apply]

end TauCeti.UniversalEnvelopingAlgebra
