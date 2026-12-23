/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace

/-!
# Taylor–Wiles places

Let `E` be a CM field. *Taylor–Wiles places* of modulus `m`, indexed by `J`
(`TauCeti.GaloisRep.TaylorWilesPlaces E J m`), are Frobenius data at places `w j` with
`m ∣ q_{w j} - 1` such that each `w j` is split (distinct from its conjugate `conj (w j)`) and no
`w i` equals or is conjugate to a different `w j`. In use `m` is a power of a prime `ℓ`.

## Main definitions

* `TauCeti.GaloisRep.TaylorWilesPlaces E J m`: Taylor–Wiles places indexed by `J`.
* `TauCeti.GaloisRep.TaylorWilesPlaces.place`: the place `w j`.

## Main results

* `TauCeti.GaloisRep.TaylorWilesPlaces.conjPlace_place_ne`: each `w j` is split.

## References

* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math.
  141 (1995), 553–572.

## Attribution

Adapted from `New.Patching.TaylorWilesPlaces` in `src/Lib/GaloisRep/Main/Defs.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC; descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean)).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace TauCeti.GaloisRep

/-- **Taylor–Wiles places** of modulus `m`, indexed by `J`: Frobenius data at places `w j` with
`m` dividing `q_{w j} - 1`, such that each `w j` is split (distinct from its conjugate) and no
`w i` equals or is conjugate to a different `w j`. -/
structure TaylorWilesPlaces (E J : Type*) [Field E] [NumberField E] [IsCMField E] (m : ℕ) where
  /-- The Frobenius datum at the place `w j`. -/
  frobeniusDatum : J → FrobeniusDatum E
  /-- The places `w j` are pairwise distinct. -/
  place_injective : Function.Injective fun j ↦ (frobeniusDatum j).place
  /-- No place `w i` is conjugate to any `w j`, including `w i` itself, so each `w j` is split. -/
  conjPlace_ne (i j : J) : (frobeniusDatum i).place.conjPlace ≠ (frobeniusDatum j).place
  /-- `m` divides `q_{w j} - 1`. -/
  dvd_natCard_sub_one (j : J) : m ∣ Nat.card (𝓞 E ⧸ (frobeniusDatum j).place.asIdeal) - 1

namespace TaylorWilesPlaces

variable {E J : Type*} [Field E] [NumberField E] [IsCMField E] {m : ℕ}
  (Q : TaylorWilesPlaces E J m)

/-- The place `w j` of Taylor–Wiles places. -/
abbrev place (j : J) : HeightOneSpectrum (𝓞 E) :=
  (Q.frobeniusDatum j).place

/-- Each Taylor–Wiles place is split: it differs from its conjugate. -/
theorem conjPlace_place_ne (j : J) : (Q.place j).conjPlace ≠ Q.place j :=
  Q.conjPlace_ne j j

end TaylorWilesPlaces

end TauCeti.GaloisRep
