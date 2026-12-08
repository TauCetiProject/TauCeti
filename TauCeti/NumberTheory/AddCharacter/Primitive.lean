/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.CharP.Reduced
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The cardinality of a ring with a primitive additive character

Let `R` be a finite commutative ring and `ψ` a primitive additive character of `R` with values in
a domain `R'`. Then the cardinality of `R` is nonzero in `R'`. If a prime `q` is the
characteristic of `R'` and divides `#R`, then Cauchy's theorem gives `r ∈ R` of additive order
`q`. For every `y`, `ψ(r y) ^ q = ψ(q r y) = 1`, so `ψ(r y) = 1` because the Frobenius map of `R'`
is injective. Then `ψ.mulShift r = 1` with `r ≠ 0`, and `ψ` is not primitive.

So an average over `R` of the values of a primitive character can be divided by `#R` in any
domain, not only in a domain of characteristic zero.

## Main results

* `AddChar.IsPrimitive.natCast_card_ne_zero`: `(Nat.card R : R') ≠ 0`.
-/

public section

namespace AddChar

variable {R : Type*} [CommRing R] [Finite R] {R' : Type*} [CommRing R'] [IsDomain R']

/-- If a finite commutative ring `R` has a primitive additive character with values in a domain
`R'`, then the cardinality of `R` is nonzero in `R'`. -/
theorem IsPrimitive.natCast_card_ne_zero {ψ : AddChar R R'} (hψ : ψ.IsPrimitive) :
    (Nat.card R : R') ≠ 0 := by
  intro h0
  have hq : ringChar R' ∣ Nat.card R := (ringChar.spec R' _).1 h0
  have hq0 : ringChar R' ≠ 0 := by
    intro hq0
    rw [hq0, zero_dvd_iff] at hq
    exact Nat.card_pos.ne' hq
  have : Fact (ringChar R').Prime :=
    ⟨(CharP.char_is_prime_or_zero R' (ringChar R')).resolve_right hq0⟩
  obtain ⟨r, hr⟩ := exists_prime_addOrderOf_dvd_card' (G := R) (ringChar R') hq
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact (Fact.out : (ringChar R').Prime).one_lt.ne (by rw [← hr, addOrderOf_zero])
  refine hψ hr0 (DFunLike.ext _ _ fun y ↦ ?_)
  -- `ψ(r y)` is a root of `X ^ q - 1`, where `q = ringChar R'` is the additive order of `r`.
  have hpow : ψ (r * y) ^ ringChar R' = 1 := by
    rw [← map_nsmul_eq_pow, ← smul_mul_assoc, ← hr, addOrderOf_nsmul_eq_zero, zero_mul,
      map_zero_eq_one]
  rw [mulShift_apply, one_apply]
  exact frobenius_inj R' (ringChar R') (by rw [frobenius_def, frobenius_def, hpow, one_pow])

end AddChar
