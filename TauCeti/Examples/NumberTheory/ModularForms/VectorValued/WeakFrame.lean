/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

import TauCeti.NumberTheory.ModularForms.VectorValued.WeakFrame

/-!
# A rank-one scalar adjustment

Scaling the weight-four Eisenstein series by `E₄² / Δ` gives `E₄³ / Δ`.
-/

open ModularForm TauCeti

example (τ : UpperHalfPlane) :
    weakFrameScalar 2 0 1 τ * E₄ τ = E₄ τ ^ 3 / discriminant τ := by
  simp only [weakFrameScalar_apply, pow_zero, mul_one, pow_one, div_eq_mul_inv]
  ring
