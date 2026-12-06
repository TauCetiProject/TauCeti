/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.RingTheory.Jacobson.Semilocal

/-!
# Punctured spectrum of a semilocal ring

The open complement of the Jacobson zero locus consists of the nonmaximal primes when the ring
is semilocal. It is the open $U_R$ used in semilocal purity and cohomology with supports.
For a local ring the Jacobson radical is the maximal ideal, whose zero locus is the singleton
closed point. Thus this open has the same underlying set as `TauCeti.IsLocalRing.puncturedSpectrum`.

## Main definitions

* `TauCeti.jacobsonOpen`: the complement of the Jacobson zero locus in the affine spectrum.

## Main results

* `PrimeSpectrum.mem_jacobsonOpen_iff`: the primes in the open do not contain the Jacobson radical.
* `PrimeSpectrum.mem_jacobsonOpen_iff_not_isMaximal`: over a semilocal ring these are exactly
  the nonmaximal primes, by `TauCeti.jacobson_le_iff_isMaximal_of_isPrime`.

## References

* K. Česnavičius, *Purity for the Brauer group*, Duke Math. J. 168 (2019), §1.5.
-/

public section

namespace TauCeti

universe u

/-- The open complement of the vanishing locus of `Ring.jacobson R` in `Spec R`. -/
def jacobsonOpen (R : Type u) [CommRing R] : TopologicalSpace.Opens (PrimeSpectrum R) where
  carrier := (PrimeSpectrum.zeroLocus (Ring.jacobson R : Set R))ᶜ
  is_open' := (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

/-- The underlying set of `jacobsonOpen R` is the complement of the Jacobson zero locus. -/
@[simp]
theorem coe_jacobsonOpen (R : Type u) [CommRing R] :
    (SetLike.coe (jacobsonOpen R) : Set (PrimeSpectrum R)) =
      (PrimeSpectrum.zeroLocus (Ring.jacobson R : Set R))ᶜ := by
  rfl

/-- A point belongs to `jacobsonOpen R` exactly when its prime does not contain
`Ring.jacobson R`. -/
@[simp]
theorem _root_.PrimeSpectrum.mem_jacobsonOpen_iff {R : Type u} [CommRing R] (x : PrimeSpectrum R) :
    x ∈ jacobsonOpen R ↔ ¬ Ring.jacobson R ≤ x.asIdeal := by
  rw [← SetLike.mem_coe (p := jacobsonOpen R) (x := x)]
  simp only [coe_jacobsonOpen, Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus,
    SetLike.coe_subset_coe]

/-- For a semilocal ring, a point belongs to `jacobsonOpen R` exactly when its prime ideal
is not maximal. -/
@[simp high]
theorem _root_.PrimeSpectrum.mem_jacobsonOpen_iff_not_isMaximal {R : Type u} [CommRing R]
    [IsSemilocalRing R] (x : PrimeSpectrum R) :
    x ∈ jacobsonOpen R ↔ ¬ x.asIdeal.IsMaximal :=
  x.mem_jacobsonOpen_iff.trans (not_congr (jacobson_le_iff_isMaximal_of_isPrime R x.asIdeal))

end TauCeti
