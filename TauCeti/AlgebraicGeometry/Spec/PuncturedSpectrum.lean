/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.RingTheory.Jacobson.Semilocal

/-!
# Punctured spectrum of a semilocal ring

`AlgebraicGeometry.Spec.puncturedSpectrum` is the open complement of the zero locus of
`Ring.jacobson`. For a semilocal ring it consists of precisely the nonmaximal primes, as shown by
`AlgebraicGeometry.Spec.mem_puncturedSpectrum_iff_not_isMaximal`.
-/

public section

namespace AlgebraicGeometry.Spec

open TauCeti

universe u

/-- The open complement of the vanishing locus of `Ring.jacobson R` in `Spec R`. -/
def puncturedSpectrum (R : Type u) [CommRing R] : (Spec (.of R)).Opens where
  carrier := (PrimeSpectrum.zeroLocus (Ring.jacobson R : Set R))ᶜ
  is_open' := (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

/-- The underlying set of `puncturedSpectrum R` is the complement of the Jacobson zero locus. -/
@[simp]
theorem puncturedSpectrum_coe (R : Type u) [CommRing R] :
    (SetLike.coe (puncturedSpectrum R) : Set (PrimeSpectrum R)) =
      (PrimeSpectrum.zeroLocus (Ring.jacobson R : Set R))ᶜ := by
  rfl

/-- For a semilocal ring, a point belongs to `puncturedSpectrum` exactly when its prime ideal
is not maximal. See Česnavičius, *Purity for the Brauer group*, §1.5. -/
@[simp]
theorem mem_puncturedSpectrum_iff_not_isMaximal (R : Type u) [CommRing R]
    [IsSemilocalRing R] (x : PrimeSpectrum R) :
    x ∈ puncturedSpectrum R ↔ ¬x.asIdeal.IsMaximal := by
  have hmem : x ∈ (SetLike.coe (puncturedSpectrum R) : Set (PrimeSpectrum R)) ↔
      ¬Ring.jacobson R ≤ x.asIdeal := by
    rw [puncturedSpectrum_coe, Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus,
      SetLike.coe_subset_coe]
  have hmax := TauCeti.jacobson_le_iff_isMaximal_of_isPrime R x.asIdeal
  exact hmem.trans (not_congr hmax)

end AlgebraicGeometry.Spec
