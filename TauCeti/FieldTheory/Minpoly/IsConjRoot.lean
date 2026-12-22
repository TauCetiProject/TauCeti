/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.Perfect

/-!
# Conjugate roots over the fraction field of an integrally closed domain

Over an integrally closed domain `R` with fraction field `K`, the minimal polynomial over `K` of
an element integral over `R` has coefficients in `R`. Hence a conjugate over `K` of an element
integral over `R` is again integral over `R`. Mathlib's `IsConjRoot.isIntegral` only transfers
integrality over the base ring of the conjugacy relation itself. Since `minpoly K x` is the image of
`minpoly R x`, the conjugates over `K` of such an element `x` are also the roots of
`minpoly R x`, which has no root in `K` other than `x` and no repeated roots when `K` is perfect.
As `minpoly R x` divides every monic polynomial over `R` vanishing at `x`, these roots are among
the roots of any such polynomial.

## Main results

* `IsConjRoot.isIntegral_of_isIntegrallyClosed`: a conjugate over `K` of an element integral over
  `R` is integral over `R`.
* `TauCeti.isConjRoot_iff_mem_minpoly_aroots_of_isIntegrallyClosed`,
  `TauCeti.isConjRoot_algebraMap_iff_mem_minpoly_aroots_of_isIntegrallyClosed`: the conjugates over
  `K` of an element integral over `R` are the roots of its minimal polynomial over `R`, also after
  mapping the element into a larger ring.
* `TauCeti.eq_algebraMap_of_aeval_minpoly_eq_zero`,
  `TauCeti.eq_algebraMap_of_algebraMap_mem_minpoly_aroots`: an element integral over `R` is the
  only element of `K` that is a root of its minimal polynomial over `R`.
* `TauCeti.nodup_aroots_minpoly_of_isIntegrallyClosed`: over a perfect fraction field, the
  minimal polynomial over `R` of an integral element has no repeated roots.
* `TauCeti.aroots_minpoly_le_of_aeval_eq_zero`: the roots of the minimal polynomial over `R` are
  among the roots of any monic polynomial over `R` vanishing at the element.
-/

public section

open Polynomial

namespace IsConjRoot

variable {R K S : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing S] [IsDomain S] [Algebra R S] [Algebra K S] [IsScalarTower R K S]

/-- Over an integrally closed domain `R` with fraction field `K`, a conjugate over `K` of an
element integral over `R` is again integral over `R`. -/
theorem isIntegral_of_isIntegrallyClosed {x y : S} (h : IsConjRoot K x y) (hx : IsIntegral R x) :
    IsIntegral R y := by
  refine ⟨minpoly R x, minpoly.monic hx, ?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap K, ← minpoly.isIntegrallyClosed_eq_field_fractions' K hx]
  exact h.aeval_eq_zero

end IsConjRoot

namespace TauCeti

variable {R K S : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing S] [IsDomain S] [Algebra R S] [Algebra K S] [IsScalarTower R K S]

/-- Over an integrally closed domain `R` with fraction field `K`, the conjugates over `K` of an
element `x` integral over `R` are the roots of the minimal polynomial of `x` over `R`. -/
theorem isConjRoot_iff_mem_minpoly_aroots_of_isIntegrallyClosed {x y : S} (hx : IsIntegral R x) :
    IsConjRoot K x y ↔ y ∈ (minpoly R x).aroots S := by
  rw [isConjRoot_iff_mem_minpoly_aroots (hx.tower_top (A := K)),
    minpoly.isIntegrallyClosed_eq_field_fractions' K hx, aroots_map]

/-- Over an integrally closed domain `R` with fraction field `K`, the conjugates over `K` of the
image in `S` of an element `x` of a field `L` integral over `R` are the roots in `S` of the minimal
polynomial of `x` over `R`. -/
theorem isConjRoot_algebraMap_iff_mem_minpoly_aroots_of_isIntegrallyClosed {L : Type*} [Field L]
    [Algebra R L] [Algebra L S] [IsScalarTower R L S] {x : L} (hx : IsIntegral R x) {y : S} :
    IsConjRoot K (algebraMap L S x) y ↔ y ∈ (minpoly R x).aroots S := by
  rw [isConjRoot_iff_mem_minpoly_aroots_of_isIntegrallyClosed hx.algebraMap,
    minpoly.algebraMap_eq (algebraMap L S).injective]

/-- Over an integrally closed domain `R` with fraction field `K`, an element `x` integral over `R`
is the only element of `K` at which its minimal polynomial over `R` vanishes. -/
theorem eq_algebraMap_of_aeval_minpoly_eq_zero {x : S} (hx : IsIntegral R x) {r : K}
    (hr : aeval r (minpoly R x) = 0) : x = algebraMap K S r := by
  refine IsConjRoot.eq_algebraMap
    ((isConjRoot_iff_mem_minpoly_aroots_of_isIntegrallyClosed hx).mpr ?_).symm
  rw [mem_aroots', aeval_algebraMap_apply, hr, map_zero]
  exact ⟨((minpoly.monic hx).map _).ne_zero, rfl⟩

/-- Over an integrally closed domain `R` with fraction field `K`, if the image of `r : K` in a
domain `T` is a root of the minimal polynomial over `R` of an integral element `x`, then `x` is the
image of `r`. -/
theorem eq_algebraMap_of_algebraMap_mem_minpoly_aroots {T : Type*} [CommRing T] [IsDomain T]
    [Algebra R T] [Algebra K T] [IsScalarTower R K T] {x : S} (hx : IsIntegral R x) {r : K}
    (hr : algebraMap K T r ∈ (minpoly R x).aroots T) : x = algebraMap K S r := by
  refine eq_algebraMap_of_aeval_minpoly_eq_zero hx ((algebraMap K T).injective ?_)
  rw [map_zero, ← aeval_algebraMap_apply]
  exact (mem_aroots'.mp hr).2

/-- Over an integrally closed domain `R` with perfect fraction field `K`, the minimal polynomial
over `R` of an integral element has no repeated roots in any domain `T` that is a `K`-algebra. -/
theorem nodup_aroots_minpoly_of_isIntegrallyClosed [PerfectField K] {T : Type*} [CommRing T]
    [IsDomain T] [Algebra R T] [Algebra K T] [IsScalarTower R K T] {x : S}
    (hx : IsIntegral R x) : ((minpoly R x).aroots T).Nodup := by
  rw [← aroots_map T K, ← minpoly.isIntegrallyClosed_eq_field_fractions' K hx]
  exact nodup_roots
    (PerfectField.separable_of_irreducible (minpoly.irreducible hx.tower_top)).map

section Monic

variable {R S : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [IsDomain S]
  [Algebra R S] [Module.IsTorsionFree R S]

/-- Over an integrally closed domain `R`, the roots in any domain `T` of the minimal polynomial of
`x` are among the roots of any monic polynomial over `R` vanishing at `x`. -/
theorem aroots_minpoly_le_of_aeval_eq_zero (T : Type*) [CommRing T] [IsDomain T] [Algebra R T]
    {x : S} {P : R[X]} (hP : P.Monic) (hx : aeval x P = 0) :
    (minpoly R x).aroots T ≤ P.aroots T :=
  roots.le_of_dvd (hP.map _).ne_zero <|
    map_dvd _ (minpoly.isIntegrallyClosed_dvd ⟨P, hP, by rwa [← aeval_def]⟩ hx)

end Monic

end TauCeti
