/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Algebraic

/-!
# Intermediate fields of a prime-degree step

If `K ≤ L` are intermediate fields of `E / F`, with `L` finite over `F` and
`[L : F] = p [K : F]` for a prime `p`, then every intermediate field between `K` and `L` is one of
the two ends. The degree of such a field `M` lies in the chain of divisibilities
`[K : F] ∣ [M : F] ∣ [L : F]`, and a field squeezed between two others is determined by its
degree. This is a relative form of Mathlib's `IntermediateField.isSimpleOrder_of_finrank_prime`,
which treats the step from `⊥` to `⊤`.

## Main results

* `IntermediateField.eq_or_eq_of_le_of_le_of_finrank_eq_prime_mul`: if `K ≤ M ≤ L` and
  `[L : F] = p [K : F]` with `p` prime, then `M = K` or `M = L`.
-/

public section

open Module

namespace IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- **Intermediate fields of a prime-degree step.** If `K ≤ M ≤ L` with `L` finite over `F` and
`[L : F] = p [K : F]` for a prime `p`, then `M` is `K` or `L`. -/
theorem eq_or_eq_of_le_of_le_of_finrank_eq_prime_mul {K M L : IntermediateField F E}
    [FiniteDimensional F L] {p : ℕ} (hp : p.Prime) (hKM : K ≤ M) (hML : M ≤ L)
    (hL : finrank F L = p * finrank F K) : M = K ∨ M = L := by
  have : FiniteDimensional F M :=
    .of_injective (inclusion hML).toLinearMap (inclusion hML).injective
  have : FiniteDimensional F K :=
    .of_injective (inclusion hKM).toLinearMap (inclusion hKM).injective
  obtain ⟨k, hk⟩ := finrank_dvd_of_le_right hKM
  obtain ⟨l, hl⟩ := finrank_dvd_of_le_right hML
  have hkl : k * l = p := Nat.eq_of_mul_eq_mul_left (finrank_pos (R := F) (M := K)) <| by
    rw [← mul_assoc, ← hk, ← hl, hL, mul_comm]
  rcases hp.eq_one_or_self_of_dvd k ⟨l, hkl.symm⟩ with rfl | rfl
  · exact .inl (eq_of_le_of_finrank_eq hKM (by rw [hk, mul_one])).symm
  · have hl1 : l = 1 := by
      have := hp.pos
      nlinarith
    exact .inr (eq_of_le_of_finrank_eq hML (by rw [hl, hl1, mul_one]))

end IntermediateField
