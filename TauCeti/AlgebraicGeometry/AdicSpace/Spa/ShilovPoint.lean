/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.NormedField
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Specialization

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Analytic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Emptiness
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

For a Tate ring `A` there is a Shilov point over every generic point of `Spec(A° / A°°)`: the
specializations of the Shilov points are exactly the minimal primes of the canonical reduction.
The specialization map is surjective
(`TauCeti.ValuationSpectrum.canonicalSpecialization_surjective`), so some point `y` specializes to
a given minimal prime `𝔭`; a generization `x` of `y` of rank at most one
(`TauCeti.ValuationSpectrum.exists_specializes_isRankLeOne`) specializes to a generization of `𝔭`,
since `sp` is continuous, and that generization is `𝔭` by minimality. In particular a nonzero
Hausdorff Tate ring has a Shilov point. Since the canonical reduction is reduced, the class of an
element of `A°` that is not topologically nilpotent avoids some minimal prime, so the element has
absolute value `1` at the Shilov point over it. For affinoid algebras this shows that supremum
seminorms are attained at Shilov points
(`TauCeti.AlgebraicGeometry.AdicSpace.Spa.ShilovPoint.SupSeminorm`). For an affinoid algebra
there is moreover only one Shilov point over each minimal prime (Bhatt and Hansen,
Proposition 2.2); the argument above gives existence only.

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
* `TauCeti.ValuationSpectrum.exists_isShilovPoint_canonicalSpecialization_eq`: over a Tate ring,
  every minimal prime of the canonical reduction is the specialization of a Shilov point.
* `TauCeti.ValuationSpectrum.image_canonicalSpecialization_setOf_isShilovPoint`: over a Tate ring,
  the specializations of the Shilov points are exactly the generic points of the irreducible
  components of `Spec(A° / A°°)`.
* `TauCeti.ValuationSpectrum.exists_isShilovPoint`: a nonzero Hausdorff Tate ring has a Shilov
  point.
* `TauCeti.ValuationSpectrum.exists_isShilovPoint_valuation_eq_one_iff`: over a Tate ring, an
  element of `A°` has absolute value `1` at some Shilov point exactly when it is not topologically
  nilpotent.

## References

* B. Bhatt and D. Hansen, *The six functors for Zariski-constructible sheaves in rigid geometry*,
  arXiv:2101.09759v2, Proposition 2.2 and Definition 2.4.
-/

public section

namespace TauCeti.ValuationSpectrum

open Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A]

section Basic

variable [NonarchimedeanAddGroup A] [ContinuousMul A]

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

end Basic

section TateRing

variable [IsTopologicalRing A] [IsTateRing A]

/-- **Shilov points over the generic points of the canonical reduction.** For a Tate ring `A`,
every point `y` of `Spa(A, A°)` has a Shilov point `x` with `sp(x) ⊆ sp(y)`: the specialization of
`y` lies on the irreducible component of `Spec(A° / A°°)` whose generic point is `sp(x)`. -/
theorem exists_isShilovPoint_canonicalSpecialization_le (y : spa (powerBoundedSubring A)) :
    ∃ x, IsShilovPoint x ∧
      (canonicalSpecialization x).asIdeal ≤ (canonicalSpecialization y).asIdeal := by
  obtain ⟨𝔭, h𝔭, h𝔭y⟩ :=
    Ideal.exists_minimalPrimes_le (J := (canonicalSpecialization y).asIdeal) bot_le
  obtain ⟨z, hz⟩ := canonicalSpecialization_surjective (A := A) ⟨𝔭, h𝔭.1.1⟩
  obtain ⟨x, hxz, -, hx⟩ := exists_specializes_isRankLeOne z
  -- `sp` is continuous, so `sp(x)` is a generization of `sp(z) = 𝔭`, hence equal to it
  have hle : (canonicalSpecialization x).asIdeal ≤ 𝔭 := by
    have h := (PrimeSpectrum.le_iff_specializes _ _).mpr
      (hxz.map (continuous_canonicalSpecialization (A := A)))
    rwa [hz] at h
  have heq : (canonicalSpecialization x).asIdeal = 𝔭 :=
    ((IsMinimalPrime.iff_minimal 𝔭).mp h𝔭).eq_of_le inferInstance hle
  exact ⟨x, ⟨hx, heq ▸ h𝔭⟩, heq.trans_le h𝔭y⟩

/-- **Every generic point of the canonical reduction carries a Shilov point.** For a Tate ring `A`,
every minimal prime `𝔭` of `A° / A°°` is the specialization of a Shilov point of `Spa(A, A°)`. -/
theorem exists_isShilovPoint_canonicalSpecialization_eq {𝔭 : Ideal (CanonicalReduction A)}
    (h𝔭 : 𝔭 ∈ minimalPrimes (CanonicalReduction A)) :
    ∃ x, IsShilovPoint x ∧ (canonicalSpecialization x).asIdeal = 𝔭 := by
  obtain ⟨y, hy⟩ := canonicalSpecialization_surjective (A := A) ⟨𝔭, h𝔭.1.1⟩
  obtain ⟨x, hx, hxy⟩ := exists_isShilovPoint_canonicalSpecialization_le y
  rw [hy] at hxy
  exact ⟨x, hx, ((IsMinimalPrime.iff_minimal 𝔭).mp h𝔭).eq_of_le inferInstance hxy⟩

/-- **The specializations of the Shilov points.** For a Tate ring `A`, the specialization map
sends the Shilov points of `Spa(A, A°)` onto the generic points of the irreducible components of
`Spec(A° / A°°)`, that is, onto the minimal primes of the canonical reduction. -/
theorem image_canonicalSpecialization_setOf_isShilovPoint :
    canonicalSpecialization '' {x : spa (powerBoundedSubring A) | IsShilovPoint x} =
      {𝔭 | 𝔭.asIdeal ∈ minimalPrimes (CanonicalReduction A)} := by
  refine Set.Subset.antisymm ?_ fun 𝔭 h𝔭 ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · obtain ⟨x, hx, hx𝔭⟩ := exists_isShilovPoint_canonicalSpecialization_eq h𝔭
    exact ⟨x, hx, PrimeSpectrum.ext hx𝔭⟩

/-- **Nonzero Hausdorff Tate rings have Shilov points.** If `A` is a nonzero Hausdorff Tate ring,
then `Spa(A, A°)` has a Shilov point. -/
theorem exists_isShilovPoint [T2Space A] [Nontrivial A] :
    ∃ x : spa (powerBoundedSubring A), IsShilovPoint x := by
  have hspa := spa_eq_empty_iff_subsingleton _ (Pair.powerBounded A).isRingOfIntegralElements
  rw [Pair.powerBounded_plus] at hspa
  obtain ⟨y, hy⟩ := Set.ne_empty_iff_nonempty.mp fun h ↦ not_subsingleton A (hspa.mp h)
  obtain ⟨x, hx, -⟩ := exists_isShilovPoint_canonicalSpecialization_le ⟨y, hy⟩
  exact ⟨x, hx⟩

/-- **Power-bounded elements of absolute value one at a Shilov point.** For a Tate ring `A` and
`a ∈ A°`, some Shilov point `x` has `|a(x)| = 1` exactly when `a` is not topologically nilpotent.
Equivalently, `a ∈ A°°` exactly when `|a(x)| < 1` at every Shilov point: the Shilov points detect
the topologically nilpotent elements of `A°`. -/
theorem exists_isShilovPoint_valuation_eq_one_iff (a : powerBoundedSubring A) :
    (∃ x : spa (powerBoundedSubring A), IsShilovPoint x ∧ (x : Spv A).valuation a = 1) ↔
      ¬ IsTopologicallyNilpotent (a : A) := by
  refine ⟨fun ⟨x, _, hx⟩ ha ↦ ?_, fun ha ↦ ?_⟩
  · -- The class of a topologically nilpotent `a` is zero, so it lies in `sp(x)`.
    have hmem : Ideal.Quotient.mk (topologicallyNilpotentIdeal A) a ∈
        (canonicalSpecialization x).asIdeal := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (mem_topologicallyNilpotentIdeal.mpr ha)]
      exact zero_mem _
    exact ((mk_mem_canonicalSpecialization_asIdeal_iff x a).mp hmem).ne hx
  · -- The canonical reduction is reduced, so the nonzero class of `a` avoids a minimal prime.
    have hmk : Ideal.Quotient.mk (topologicallyNilpotentIdeal A) a ∉
        sInf (minimalPrimes (CanonicalReduction A)) := by
      rw [minimalPrimes, Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced, Ideal.mem_bot,
        Ideal.Quotient.eq_zero_iff_mem, mem_topologicallyNilpotentIdeal]
      exact ha
    rw [Ideal.mem_sInf] at hmk
    push Not at hmk
    obtain ⟨𝔭, h𝔭, ha𝔭⟩ := hmk
    obtain ⟨x, hx, rfl⟩ := exists_isShilovPoint_canonicalSpecialization_eq h𝔭
    rw [mk_mem_canonicalSpecialization_asIdeal_iff, not_lt] at ha𝔭
    exact ⟨x, hx, le_antisymm (valuation_le_one_of_mem_spa x.property a.property) ha𝔭⟩

end TateRing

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
