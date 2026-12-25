/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Basic

/-!
# The norm of the determinant as a character of `GL_n`

For a number field `E`, the norm of the determinant, written as the product of the values of the
determinant at the complex embeddings `σ : E → ℂ`, is a character of `GL_n(E)`. This file defines
its `-m`-th power `z ↦ (∏_σ σ(det z))⁻¹ ^ m`, the scalar twist of the twisted Weyl representations
(`TauCeti.CMType.twistedWeylHom`).

## Main definitions

* `TauCeti.normDetInvPow E n m`: the character `z ↦ (∏_σ σ(det z))⁻¹ ^ m` of `GL_n(E)`.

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

/-- The character `z ↦ (∏_σ σ(det z))⁻¹ ^ m` of `GL_n(E)`: the `-m`-th power of the norm of the
determinant, with the product over the complex embeddings `σ` of `E`. It is the embedding character
of the constant algebraic infinity type `-m` (`AlgebraicInfinityType.embeddingCharacter`) composed
with the determinant. -/
noncomputable def normDetInvPow (E : Type*) [Field E] [NumberField E] (n : Type*) [Fintype n]
    [DecidableEq n] (m : ℕ) : GL n E →* ℂˣ :=
  (GlobalNumberFields.AlgebraicInfinityType.embeddingCharacter (K := E) fun _ ↦ -(m : ℤ)).comp
    GeneralLinearGroup.det

/-- The value of `normDetInvPow E n m` at `z` is the `m`-th power of `∏_σ σ(det z⁻¹)`. -/
@[simp]
theorem coe_normDetInvPow_apply {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n]
    [DecidableEq n] (m : ℕ) (z : GL n E) :
    (normDetInvPow E n m z : ℂ) = (∏ σ : E →+* ℂ, σ ((z⁻¹ : GL n E) : Matrix n n E).det) ^ m := by
  rw [normDetInvPow, MonoidHom.comp_apply,
    GlobalNumberFields.AlgebraicInfinityType.coe_embeddingCharacter_apply, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, ← map_inv₀]
  congr 2
  simp

end TauCeti
