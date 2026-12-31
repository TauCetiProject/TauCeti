/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval

/-!
# Half-open integer boxes in `ℤ^D`

This module defines the finite half-open integer box `TauCeti.intBox D a b = [a, b)^D` in
`Fin D → ℤ` as a product of `Finset.Ico a b`, together with its defining equality
`TauCeti.intBox_def` and membership characterization `TauCeti.mem_intBox`.
-/

public section

namespace TauCeti

/-- The integer box `[a, b)^D` in `ℤ^D`. -/
def intBox (D : ℕ) (a b : ℤ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico a b

theorem intBox_def (D : ℕ) (a b : ℤ) :
    intBox D a b = Fintype.piFinset fun _ => Finset.Ico a b :=
  (rfl)

@[simp]
theorem mem_intBox {D : ℕ} {a b : ℤ} {v : Fin D → ℤ} :
    v ∈ intBox D a b ↔ ∀ i, a ≤ v i ∧ v i < b := by
  simp [intBox]

end TauCeti
