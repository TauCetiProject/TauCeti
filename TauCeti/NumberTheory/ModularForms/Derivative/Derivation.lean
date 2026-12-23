/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# The normalized derivative as a derivation

The holomorphic (`MDiff`) functions on the upper half-plane form a complex subalgebra.
The normalized derivative preserves this subalgebra and defines a complex-linear derivation,
so the generic derivation and Wronskian APIs apply to these functions.
-/

public noncomputable section

open UpperHalfPlane
open scoped Manifold

namespace Derivative

/-- The complex subalgebra of holomorphic (`MDiff`) functions on the upper half-plane. -/
public def mdiffFunctions : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | MDiff f}
  zero_mem' := mdifferentiable_const
  one_mem' := mdifferentiable_const
  add_mem' := fun hf hg => hf.add hg
  mul_mem' := fun hf hg => hf.mul hg
  algebraMap_mem' c := by
    -- The Pi algebra map coerces to the constant function; this also unfolds set membership.
    change MDiff (fun _ : ℍ => c)
    exact mdifferentiable_const
/-- The normalized complex derivative on holomorphic (`MDiff`) functions. -/
public def normalizedDerivation : Derivation ℂ mdiffFunctions mdiffFunctions where
  toLinearMap :=
    { toFun := fun f => ⟨D (f : ℍ → ℂ),
        normalizedDerivOfComplex_mdifferentiable f.property⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        -- Subtype.ext exposes the underlying Pi addition definitionally.
        exact normalizedDerivOfComplex_add f g f.property g.property
      map_smul' := by
        intro c f
        apply Subtype.ext
        -- Subtype.ext exposes the underlying Pi scalar action definitionally.
        exact normalizedDerivOfComplex_smul c f f.property }
  map_one_eq_zero' := by
    apply Subtype.ext
    -- The bundled subalgebra unit coerces definitionally to the constant function one.
    exact normalizedDerivOfComplex_const 1
  leibniz' := by
    intro f g
    apply Subtype.ext
    -- Subtype.ext leaves bundled multiplication and scalar action; expose their Pi operations.
    change D ((f : ℍ → ℂ) * (g : ℍ → ℂ)) =
      (f : ℍ → ℂ) * D (g : ℍ → ℂ) + (g : ℍ → ℂ) * D (f : ℍ → ℂ)
    rw [normalizedDerivOfComplex_mul f g f.property g.property]
    ring

/-- Membership in `mdiffFunctions` is holomorphy (`MDiff`). -/
@[simp] theorem mem_mdiffFunctions {f : ℍ → ℂ} : f ∈ mdiffFunctions ↔ MDiff f := Iff.rfl

/-- The underlying function of the bundled normalized derivative is the ordinary operation. -/
@[simp] theorem normalizedDerivation_apply_val (f : mdiffFunctions) :
    (normalizedDerivation f).val = D f.val := (rfl)

/-- Iterating the bundled derivation agrees with iterating the normalized derivative. -/
theorem normalizedDerivation_iterate_val (f : mdiffFunctions) (n : ℕ) :
    ((normalizedDerivation^[n]) f).val = (D^[n]) f.val :=
  Function.Semiconj.iterate_right normalizedDerivation_apply_val n f

end Derivative
