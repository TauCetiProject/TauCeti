/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.ModularForms.Newforms.Twist

/-!
# Checks for the primitive twists of newforms

* The primitive twist of `Δ` by a trivial character, of any modulus, is `Δ` at level one
  (`HeckeRing.GL2.Newform.primitiveTwistLevel_one`, `HeckeRing.GL2.Newform.coe_primitiveTwist_one`),
  with `(a₁, a₂) = (1, -24)`.
-/

public section

open UpperHalfPlane HeckeRing.GL2 TauCeti

namespace TauCeti.Examples.PrimitiveTwist

/-- The primitive twist of `Δ` by the trivial character modulo `M` is `Δ`, of level one, with
`(a₁, a₂) = (1, -24)`. -/
example (M : ℕ) [NeZero M] :
    discriminantNewform.primitiveTwistLevel (1 : DirichletCharacter ℂ M) = 1 ∧
    ⇑(discriminantNewform.primitiveTwist (1 : DirichletCharacter ℂ M)).toCuspForm =
      ModularForm.discriminant ∧
    (qExpansion 1 (discriminantNewform.primitiveTwist
      (1 : DirichletCharacter ℂ M)).toCuspForm).coeff 1 = 1 ∧
    (qExpansion 1 (discriminantNewform.primitiveTwist
      (1 : DirichletCharacter ℂ M)).toCuspForm).coeff 2 = -24 := by
  have h : ⇑(discriminantNewform.primitiveTwist (1 : DirichletCharacter ℂ M)).toCuspForm =
      ModularForm.discriminant := by
    rw [Newform.coe_primitiveTwist_one, coe_discriminantNewform]
  refine ⟨Newform.primitiveTwistLevel_one _, h, Newform.qExpansion_coeff_one _, ?_⟩
  rw [h, ModularForm.discriminant_qExpansion_coeff_two]

end TauCeti.Examples.PrimitiveTwist
