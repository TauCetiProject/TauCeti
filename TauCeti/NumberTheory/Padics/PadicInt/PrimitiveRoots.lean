/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Domains over `ℤ_p` with roots of unity of order divisible by `p`

A domain of characteristic `p` has no primitive `n`-th root of unity for `n ≠ 0` divisible by `p`.
So a domain `O` that is a `ℤ_p`-algebra and contains such a root of unity contains `ℤ_p`: the map
`ℤ_p → O` does not kill the uniformizer `p`, hence it is injective.

## Main results

* `IsPrimitiveRoot.faithfulSMul_padicInt`: a domain over `ℤ_p` with a primitive `n`-th root of
  unity, for some `n ≠ 0` divisible by `p`, is a faithful `ℤ_p`-algebra.
-/

public section

/-- A domain that is a `ℤ_[p]`-algebra and has a primitive `n`-th root of unity, for some `n ≠ 0`
divisible by `p`, is a faithful `ℤ_[p]`-algebra: its characteristic is not `p`. -/
theorem IsPrimitiveRoot.faithfulSMul_padicInt {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    [IsDomain O] [Algebra ℤ_[p] O] {ζ : O} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0)
    (hpn : p ∣ n) : FaithfulSMul ℤ_[p] O := by
  have : NeZero n := ⟨hn⟩
  refine (faithfulSMul_iff_algebraMap_injective ℤ_[p] O).2 <|
    TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero _ PadicInt.irreducible_p ?_
  rw [map_natCast]
  exact ne_zero_of_dvd_ne_zero hζ.neZero'.ne (Nat.cast_dvd_cast hpn)
