/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.NormedField
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Specialization

import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.VerticalGeneralization

/-!
# Shilov points of an adic spectrum

Let `A` be a nonarchimedean topological ring, `A° / A°°` its canonical reduction and
`sp : Spa(A, A°) → Spec(A° / A°°)` the specialization map
(`TauCeti.ValuationSpectrum.canonicalSpecialization`). A point `x` of `Spa(A, A°)` is a
*Shilov point* if it has rank at most one and `sp(x)` is the generic point of an irreducible
component of `Spec(A° / A°°)`, that is, `sp(x)` is a minimal prime of the canonical reduction.

For a `K`-affinoid algebra `A` this is the definition of Bhatt and Hansen. There `A` is a Tate
ring, so every point of `Spa(A, A°)` takes a value strictly between `0` and `1` at a
topologically nilpotent unit, and rank at most one means rank one. Bhatt and Hansen show that the
Shilov points are the points of the Shilov boundary of the Banach algebra `A`, one over each
generic point of the canonical reduction; they are the points at which supremum norms are attained.

This file defines the predicate, rephrases it through irreducible components and, when the
canonical reduction is a domain, through the zero ideal. The unique point of `Spa(K, K°)` for an
ultrametric normed field `K` is a Shilov point. For the closed unit polydisc, the Shilov points
are characterized in
`TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.ShilovPoint`.

## Main definitions

* `TauCeti.ValuationSpectrum.IsShilovPoint`: the points of `Spa(A, A°)` of rank at most one
  specializing to a minimal prime of the canonical reduction.

## Main results

* `TauCeti.ValuationSpectrum.isShilovPoint_iff_closure_mem_irreducibleComponents`: a point of rank
  at most one is a Shilov point exactly when its specialization is the generic point of an
  irreducible component of `Spec(A° / A°°)`.
* `TauCeti.ValuationSpectrum.isShilovPoint_iff_of_isDomain`: if the canonical reduction is a
  domain, the Shilov points are the points of rank at most one specializing to `(0)`.
* `TauCeti.ValuationSpectrum.isShilovPoint_normSpaPoint`: the point of `Spa(K, K°)` is a Shilov
  point.

## References

* B. Bhatt and D. Hansen, *The six functors for Zariski-constructible sheaves in rigid geometry*,
  arXiv:2101.09759v2, Proposition 2.2 and Definition 2.4.
-/

public section

namespace TauCeti.ValuationSpectrum

open Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanAddGroup A]
  [ContinuousMul A]

/-- A point `x` of `Spa(A, A°)` is a **Shilov point** if it has rank at most one and its
specialization `sp(x)` is a minimal prime of the canonical reduction `A° / A°°`, that is, the
generic point of an irreducible component of `Spec(A° / A°°)` (Bhatt–Hansen, Definition 2.4). -/
def IsShilovPoint (x : spa (powerBoundedSubring A)) : Prop :=
  @ValuativeRel.IsRankLeOne A _ (x : Spv A).toValuativeRel ∧
    (canonicalSpecialization x).asIdeal ∈ minimalPrimes (CanonicalReduction A)

/-- Unfolding rule for `IsShilovPoint`. -/
theorem isShilovPoint_iff {x : spa (powerBoundedSubring A)} :
    IsShilovPoint x ↔ @ValuativeRel.IsRankLeOne A _ (x : Spv A).toValuativeRel ∧
      (canonicalSpecialization x).asIdeal ∈ minimalPrimes (CanonicalReduction A) :=
  Iff.rfl

/-- A point is a Shilov point exactly when it has rank at most one and the closure of its
specialization is an irreducible component of the spectrum of the canonical reduction. -/
theorem isShilovPoint_iff_closure_mem_irreducibleComponents {x : spa (powerBoundedSubring A)} :
    IsShilovPoint x ↔ @ValuativeRel.IsRankLeOne A _ (x : Spv A).toValuativeRel ∧
      closure {canonicalSpecialization x} ∈
        irreducibleComponents (PrimeSpectrum (CanonicalReduction A)) := by
  rw [isShilovPoint_iff, ← PrimeSpectrum.vanishingIdeal_mem_minimalPrimes,
    PrimeSpectrum.vanishingIdeal_singleton]

/-- **Shilov points when the canonical reduction is a domain.** If `A° / A°°` is a domain, a
point is a Shilov point exactly when it has rank at most one and specializes to the zero ideal,
the generic point of `Spec(A° / A°°)`. -/
theorem isShilovPoint_iff_of_isDomain [IsDomain (CanonicalReduction A)]
    {x : spa (powerBoundedSubring A)} :
    IsShilovPoint x ↔ @ValuativeRel.IsRankLeOne A _ (x : Spv A).toValuativeRel ∧
      (canonicalSpecialization x).asIdeal = ⊥ := by
  rw [isShilovPoint_iff, IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff]

section NormedField

open scoped NormedField Valued

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **The point of `Spa(K, K°)` is a Shilov point** for an ultrametric normed field `K`: it is
given by the norm, which has rank at most one, and the canonical reduction of `K` is its residue
field, whose only prime is the zero ideal. By `TauCeti.ValuationSpectrum.eq_normSpaPoint` this is
the only point of `Spa(K, K°)`. -/
theorem isShilovPoint_normSpaPoint : IsShilovPoint (normSpaPoint K) := by
  let := (canonicalReductionRingEquivResidueField (K := K)).toMulEquiv.isField
    (Field.toIsField 𝓀[K]) |>.toField
  rw [isShilovPoint_iff_of_isDomain, coe_normSpaPoint]
  exact ⟨isRankLeOne_ofValuation _, Ideal.eq_bot_of_prime _⟩

end NormedField

end TauCeti.ValuationSpectrum
