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
    k⟮z⟯ = k⟮x⟯ := by
  have : FiniteDimensional k⟮z⟯ F := Module.finite_of_finrank_pos (by norm_num [hz])
  by_contra hne
  have hp : (Module.finrank k⟮x⟯ F).Prime := hx ▸ Nat.prime_three
  have h := genus_le_of_finrank_prime_of_not_le hp
    (fun hle ↦ hne (IntermediateField.eq_of_le_of_finrank_eq' hle (hz.trans hx.symm)))
  rw [hx, hz] at h
  omega

end TauCeti
