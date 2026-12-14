/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Consequences.RiemannInequality

/-!
# Uniqueness of a degree-three rational subfield

Two distinct trigonal pencils generate the function field since three is prime.
Riemann's inequality then bounds the genus by four.
-/

public section

open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- In genus at least five, any two rational subfields of index three coincide. -/
theorem adjoin_eq_adjoin_of_finrank_adjoin_eq_three
    (hg : 5 ≤ genus k F) {x z : F}
    (hx : Module.finrank k⟮x⟯ F = 3) (hz : Module.finrank k⟮z⟯ F = 3) :
    k⟮z⟯ = k⟮x⟯ :=
  adjoin_eq_adjoin_of_finrank_adjoin_eq_prime Nat.prime_three hg hx hz

end TauCeti
