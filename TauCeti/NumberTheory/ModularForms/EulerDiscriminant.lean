/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.Complex.EulerProduct
public import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic

/-!
# The reciprocal discriminant as the same analytic Euler product

The constant24 Euler reciprocal is the literal inverse of the public modular discriminant.
Its established weak-modular properties remain supplied by the existing discriminant API.
The identity permits reuse of those properties for this independently convergent Euler product.
-/

public noncomputable section
open Function UpperHalfPlane SlashInvariantForm
open scoped ModularForm

namespace ModularForm

/-- The constant24 Euler reciprocal is the same public inverse discriminant function. -/
theorem eulerReciprocal_eq_discriminant_inv :
    TauCeti.eulerReciprocal 1 (fun _ ↦ 24) 1 = fun τ ↦ (discriminant τ)⁻¹ := by
  funext τ
  rw [discriminant_eq_q_prod]
  simp [TauCeti.eulerReciprocal, TauCeti.eulerProduct, eta_q, mul_inv_rev, div_eq_mul_inv]

end ModularForm
