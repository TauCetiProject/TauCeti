/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic

/-!
# Birkhoff sums and skew products by translations

The iterates of the skew product `(x, z) ↦ (T x, f x + z)`, which acts on the fibres by
translations, translate the fibres by the Birkhoff sums of `f`.

## Main results

* `TauCeti.iterate_skew_add_left`: the formula for the iterates.
-/

public section

open Function

namespace TauCeti

variable {X M : Type*} [AddCommMonoid M]

/-- The iterates of the skew product `(x, z) ↦ (T x, f x + z)` translate the fibres by the Birkhoff
sums of `f`. -/
theorem iterate_skew_add_left (T : X → X) (f : X → M) (n : ℕ) (q : X × M) :
    (fun q : X × M ↦ (T q.1, f q.1 + q.2))^[n] q = (T^[n] q.1, birkhoffSum T f n q.1 + q.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply', birkhoffSum_succ_apply]
    exact Prod.ext rfl (by simp only [add_assoc, add_left_comm])

end TauCeti
