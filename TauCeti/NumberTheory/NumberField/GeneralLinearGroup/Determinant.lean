/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# The norm of the determinant as a character of `GL_a`

For a number field `E`, the norm of the determinant, written as the product of the values of the
determinant at the complex embeddings `σ : E → ℂ`, is a character of `GL_a(E)`. This file defines
its `-m`-th power `z ↦ (∏_σ σ(det z))⁻¹ ^ m`, the scalar twist of the twisted Weyl representations
(`TauCeti.CMType.twistedWeylHom`).

## Main definitions

* `TauCeti.normDetInvPow E a m`: the character `z ↦ (∏_σ σ(det z))⁻¹ ^ m` of `GL_a(E)`.

## Main results

* `TauCeti.coe_normDetInvPow_apply`: its value at `z` is `(∏_σ σ(det z⁻¹)) ^ m`.

## Provenance

`normDetInvPow` is adapted from the determinant factor of `New.Variety.twistedWeylMatrix` in
`src/Lib/Shimura/Transfer/WeightOccurs.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC.
-/

public section

open Matrix

namespace TauCeti

/-- The character `z ↦ (∏_σ σ(det z))⁻¹ ^ m` of `GL_a(E)`: the `-m`-th power of the norm of the
determinant, with the product over the complex embeddings `σ` of `E`. -/
noncomputable def normDetInvPow (E : Type*) [Field E] [NumberField E] (a m : ℕ) :
    GL (Fin a) E →* ℂˣ :=
  (∏ σ : E →+* ℂ, (Units.map σ.toMonoidHom).comp GeneralLinearGroup.det)⁻¹ ^ m

/-- The value of `normDetInvPow E a m` at `z` is the `m`-th power of `∏_σ σ(det z⁻¹)`. -/
@[simp]
theorem coe_normDetInvPow_apply {E : Type*} [Field E] [NumberField E] {a : ℕ} (m : ℕ)
    (z : GL (Fin a) E) :
    (normDetInvPow E a m z : ℂ) =
      (∏ σ : E →+* ℂ, σ ((z⁻¹ : GL (Fin a) E) : Matrix (Fin a) (Fin a) E).det) ^ m := by
  simp [normDetInvPow]

end TauCeti
