/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Map

/-!
# Cyclotomic action through the absolute Galois group map

The image of an absolute Galois element acts on prime-power roots of unity by the
corresponding residue of its cyclotomic character.

## Main results

* `TauCeti.absoluteGaloisGroupMap_apply_of_pow_eq_one`: the action on a prime-power root of unity.
-/

public section

namespace TauCeti

/-- For an embedding of separable closures over a field extension of characteristic zero,
the induced image of an absolute Galois element acts on a `p ^ n`-th root of unity by the
residue of its cyclotomic character modulo `p ^ n`, for prime `p`. -/
theorem absoluteGaloisGroupMap_apply_of_pow_eq_one {K L : Type*} [Field K] [Field L]
    [Algebra K L] [CharZero L] (p : ℕ) [Fact p.Prime] (n : ℕ)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (σ : Field.absoluteGaloisGroup L)
    (z : SeparableClosure K) (hz : z ^ p ^ n = 1) :
    absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv L σ) z =
      z ^ (PadicInt.toZModPow n (localCyclotomicCharacter p L σ : ℤ_[p])).val := by
  apply τ.injective
  change τ _ = τ _
  rw [absoluteGaloisGroupMap_commutes, map_pow]
  apply Subtype.val_injective
  -- The restricted automorphism acts on the underlying algebraic closure element.
  erw [coe_absoluteGaloisGroupRestrictEquiv_apply]
  have ht : ((τ z : SeparableClosure L) : AlgebraicClosure L) ^ p ^ n = 1 := by
    rw [← IntermediateField.coe_pow, ← map_pow, hz, map_one]
    rfl
  have h := cyclotomicCharacter.spec p σ.toRingEquiv _ ht
  rw [localCyclotomicCharacter_apply, IntermediateField.coe_pow]
  exact h

end TauCeti
