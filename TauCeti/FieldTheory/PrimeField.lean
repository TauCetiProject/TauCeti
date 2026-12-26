/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PrimeField

/-!
# The prime subfield of a field of characteristic zero

In characteristic zero the prime subfield `⊥` is the image of `ℚ`: every element of `⊥` is the
image of a rational number under the algebra map `ℚ → ⊥`. This lets statements about subalgebras
or intermediate fields generated over `⊥` be compared with the same statements over `ℚ`.

## Main results

* `TauCeti.algebraMap_rat_bot_surjective`: the algebra map from `ℚ` to the prime subfield of a field
  of characteristic zero is surjective.
-/

public section

namespace TauCeti

/-- In characteristic zero, every element of the prime subfield is the image of a rational number.
-/
theorem algebraMap_rat_bot_surjective (K : Type*) [Field K] [CharZero K] :
    Function.Surjective (algebraMap ℚ (⊥ : Subfield K)) := by
  rw [Subsingleton.elim (algebraMap ℚ (⊥ : Subfield K)) (Subfield.botEquivRat K).symm.toRingHom]
  exact (Subfield.botEquivRat K).symm.surjective

end TauCeti
