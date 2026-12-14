/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Updating a family of functions at a random point

Let `X : ι → α → β` be a family of functions and let `U : α → ι` and `V : α → β`. Changing, for
each `x`, the function `(X · x)` at the point `U x` to the value `V x` changes the value at a
fixed `t` only on the set `{U = t}`. So the new value at `t` agrees almost everywhere with `X t`
whenever that set is null (`TauCeti.update_ae_eq_of_measure_zero`). This is Mathlib's
`MeasureTheory.ite_ae_eq_of_measure_zero` for `Function.update`.

For a stochastic process `X` and a random time `U` whose law has no atoms, every coordinate of
the updated process is thus a modification of the corresponding coordinate of `X`.
-/

public section

open MeasureTheory

namespace TauCeti

variable {α ι β : Type*} {_ : MeasurableSpace α} {μ : Measure α}

/-- Changing each function `(X · x)` at the point `U x` to the value `V x` leaves its value at
`t` unchanged almost everywhere when the set `{U = t}` is null. -/
theorem update_ae_eq_of_measure_zero [DecidableEq ι] (X : ι → α → β) (U : α → ι) (V : α → β)
    {t : ι} (ht : μ (U ⁻¹' {t}) = 0) :
    (fun x ↦ Function.update (X · x) (U x) (V x) t) =ᵐ[μ] X t := by
  simp_rw [Function.update_apply, eq_comm (a := t)]
  -- Membership in `U ⁻¹' {t}` is decided by the equality `U x = t` of the `if` above.
  let : DecidablePred (· ∈ U ⁻¹' {t}) := fun x ↦ inferInstanceAs (Decidable (U x = t))
  exact ite_ae_eq_of_measure_zero V (X t) (U ⁻¹' {t}) ht

end TauCeti
