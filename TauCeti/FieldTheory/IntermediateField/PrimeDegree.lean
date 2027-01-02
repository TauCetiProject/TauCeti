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
* `IntermediateField.sup_eq_top_of_finrank_eq_four`: two distinct quadratic intermediate
  fields of a quartic extension generate it.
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

namespace IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Two distinct quadratic intermediate fields of a quartic extension generate it. -/
theorem sup_eq_top_of_finrank_eq_four (A B : IntermediateField F E)
    (hE : Module.finrank F E = 4) (hA : Module.finrank F A = 2)
    (hB : Module.finrank F B = 2) (hne : A ≠ B) : A ⊔ B = ⊤ := by
  let : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hrel : Module.finrank A E = 2 := by
    have := Module.finrank_mul_finrank F A E
    rw [hA, hE] at this
    omega
  have hp : (_root_.IntermediateField.relfinrank A ⊤).Prime := by
    rw [_root_.IntermediateField.relfinrank_top_right, hrel]
    exact Nat.prime_two
  rcases TauCeti.IntermediateField.eq_or_eq_of_le_of_le_of_relfinrank_prime
      (le_sup_left : A ≤ A ⊔ B) le_top hp with h | h
  · have hBA : B ≤ A := h ▸ le_sup_right
    exact (hne (eq_of_le_of_finrank_eq hBA (hB.trans hA.symm)).symm).elim
  · exact h

end IntermediateField
