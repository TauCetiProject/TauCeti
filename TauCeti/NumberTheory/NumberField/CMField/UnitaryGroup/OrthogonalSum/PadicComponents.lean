/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.BlockSucc
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PadicComponents

/-!
# The `p`-adic components of the finite adelic block inclusion

This file relates the `p`-adic components (`TauCeti.finiteAdelicUnitaryGroup.padicComponents`) of a
finite adelic unitary point to the corank-one block inclusion
(`TauCeti.finiteAdelicUnitaryGroup.blockSuccHom`): reading `blockSuccHom E n g` at an embedding
`σ τ : E →+* F` applies `TauCeti.glBlockSucc` to the component of `g` at `σ τ`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.padicComponents_blockSuccHom`: `p`-adic components of the
  finite block inclusion.
-/

public section

open NumberField

namespace TauCeti.finiteAdelicUnitaryGroup

/-- The `p`-adic components of the finite block inclusion are `glBlockSucc` of the components. -/
@[simp]
theorem padicComponents_blockSuccHom {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    {T : Type*} (σ : T → E →+* F) {n : ℕ} (g : finiteAdelicUnitaryGroup E (Fin n)) (τ : T) :
    padicComponents p σ (blockSuccHom E n g) τ = glBlockSucc F n (padicComponents p σ g τ) := by
  rw [padicComponents_apply, coe_blockSuccHom, RingHom.map_glBlockSucc, padicComponents_apply]

end TauCeti.finiteAdelicUnitaryGroup
