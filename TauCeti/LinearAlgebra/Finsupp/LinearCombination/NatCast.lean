/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Integer linear combinations with natural-number coefficients

The integer linear combination of a family whose coefficients are the casts of natural numbers is
the linear combination with these natural numbers as coefficients. This is
`Finsupp.linearCombination_mapRange_algebraMap` for `ℕ` and `ℤ`, with the cast written as an
additive map of the coefficient functions.

## Main results

* `Finsupp.linearCombination_mapRange_natCast`: `∑ᵢ (νᵢ : ℤ) • vᵢ = ∑ᵢ νᵢ • vᵢ`.
-/

public section

/-- Casting the coefficients of a linear combination from `ℕ` to `ℤ` does not change it. -/
theorem Finsupp.linearCombination_mapRange_natCast {ι M : Type*} [AddCommGroup M] (v : ι → M)
    (ν : ι →₀ ℕ) :
    linearCombination ℤ v (mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν) =
      linearCombination ℕ v ν := by
  have h : mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν =
      ν.mapRange (algebraMap ℕ ℤ) (map_zero _) := by
    ext
    simp
  rw [h, linearCombination_mapRange_algebraMap]
