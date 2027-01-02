/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.Frobenius.ModifiedDatum
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization.ShortStrings
import TauCeti.QuantumGroups.Frobenius.SerreRelation

/-!
# The string bounds at a root of unity

Let `k` be a field over `ℤ[v, v⁻¹]` in which the image `ζ` of `v` has `ζ²` of order `L`. This file
compares two numbers attached to a simple root of a Cartan datum: the order `ℓᵢ` of `ζ^(2 dᵢ)`
(`CartanDatum.frobeniusOrder`), where `dᵢ` is the symmetrizer, and the least `r ≥ 1` with
`[r]ᵢ = 0` in `k` (`stringBound`).

## Main results

In the namespace `TauCeti.QuantizedEnvelopingAlgebra`:

* `stringBound_eq_frobeniusOrder`: they are equal if `ℓᵢ ≥ 2`.
* `frobeniusOrder_le_stringBound`: `ℓᵢ` is at most the string bound in all cases.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y} {k : Type*}
  [Field k] [Algebra ℤ[T;T⁻¹] k] {L : ℕ}

/-- If `ζ²` has order `L` and `ℓᵢ ≥ 2`, then `ℓᵢ` is the least `r ≥ 1` with `[r]ᵢ = 0` in `k`. For
`ℓᵢ = 1` that number is the characteristic of `k`, or `∞` in characteristic zero. -/
theorem stringBound_eq_frobeniusOrder (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) {i : ι}
    (hi : 2 ≤ D.frobeniusOrder L i) : stringBound D k i = D.frobeniusOrder L i := by
  have h1 : orderOf ((laurentParameterUnit k ^ D.symmetrizer i) ^ 2) = D.frobeniusOrder L i := by
    rw [← orderOf_units]
    simpa using
      (isPrimitiveRoot_laurentParameter_pow_symmetrizer_sq (D := D) hζ i).eq_orderOf.symm
  have h2 : IsOfFinOrder ((laurentParameterUnit k ^ D.symmetrizer i) ^ 2) :=
    orderOf_pos_iff.1 (by omega)
  rw [stringBound_eq_orderOf (fun h0 => ?_) (h2.of_pow two_ne_zero), h1]
  rw [h0, orderOf_one] at h1
  omega

/-- If `ζ²` has order `L`, then `[r]ᵢ ≠ 0` in `k` for `0 < r < ℓᵢ`. -/
theorem frobeniusOrder_le_stringBound (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (i : ι) :
    (D.frobeniusOrder L i : ℕ∞) ≤ stringBound D k i := by
  obtain hi | hi := le_or_gt 2 (D.frobeniusOrder L i)
  · exact (stringBound_eq_frobeniusOrder hζ hi).ge
  · exact (Nat.cast_le.2 (Nat.le_of_lt_succ hi)).trans
      (by simpa using (one_lt_stringBound D k i).le)

end TauCeti.QuantizedEnvelopingAlgebra
