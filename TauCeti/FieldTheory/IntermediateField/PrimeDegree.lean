/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Relrank

/-!
# Intermediate fields of a prime-degree step

If `K ≤ L` are intermediate fields of `E / F` and `[L : K]` is prime, then every intermediate
field between `K` and `L` is one of the two ends. No finiteness over `F` is required.
This is a relative form of Mathlib's `IntermediateField.isSimpleOrder_of_finrank_prime`,
which treats the step from `⊥` to `⊤`.

## Main results

* `TauCeti.IntermediateField.eq_or_eq_of_le_of_le_of_relfinrank_prime`: if `K ≤ M ≤ L` and
  `[L : K]` is prime, then `M = K` or `M = L`.
-/

public section

open IntermediateField

namespace TauCeti.IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- **Intermediate fields of a prime-degree step.** If `K ≤ M ≤ L` and `[L : K]` is prime,
then `M` is `K` or `L`. -/
theorem eq_or_eq_of_le_of_le_of_relfinrank_prime {K M L : IntermediateField F E}
    (hKM : K ≤ M) (hML : M ≤ L) (hp : (relfinrank K L).Prime) : M = K ∨ M = L := by
  have hmul := relfinrank_mul_relfinrank hKM hML
  rcases hp.eq_one_or_self_of_dvd _ ⟨_, hmul.symm⟩ with h | h
  · exact .inl (le_antisymm (relfinrank_eq_one_iff.mp h) hKM)
  · refine .inr (le_antisymm hML (relfinrank_eq_one_iff.mp ?_))
    rw [h] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos (hmul.trans (mul_one _).symm)

end TauCeti.IntermediateField
