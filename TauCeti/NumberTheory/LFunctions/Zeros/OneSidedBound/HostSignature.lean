/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Cyclotomic

/-!
# Roots of unity and the signature of the theta-lift host

The cyclotomic order of the host is a multiple of `5040`, as needed for the Weil data.
The primitive eighth root already forces the number of infinite places to be even, as
needed for trace comparison across signatures.

The parity assertion is `New.Data.f_even` in `New/Reduction/Data/Sizes.lean` of
<https://github.com/lsernau/grh-lean> at `72fead1`.
-/

public section

namespace TauCeti.OneSidedBound.Parameters

/-- Every number field containing a primitive root of the host order has an even number
of infinite places, independently of the choice of the base quadratic field. -/
theorem even_card_infinitePlace (P : Parameters) {s : ℕ} {E : Type*} [Field E] [NumberField E]
    {ζ : E} (hζ : IsPrimitiveRoot ζ (P.q₁ s)) :
    Even (Fintype.card (NumberField.InfinitePlace E)) := by
  have hdvd : 8 ∣ P.q₁ s := (by decide : 8 ∣ 5040).trans (P.five_thousand_forty_dvd_q₁ s)
  have h₈ := hζ.pow (P.q₁_pos s) (Nat.div_mul_cancel hdvd).symm
  rw [h₈.card_infinitePlace_eq_totient_div_two_mul_finrank (by decide)]
  have hφ : Nat.totient 8 = 4 := by
    simpa using Nat.totient_prime_pow_succ Nat.prime_two 2
  rw [hφ]
  exact even_two_mul _

end TauCeti.OneSidedBound.Parameters
