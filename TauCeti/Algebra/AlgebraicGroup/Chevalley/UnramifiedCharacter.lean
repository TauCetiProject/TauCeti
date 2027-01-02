/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Borel
import TauCeti.Algebra.AlgebraicGroup.Chevalley.IntegralBorel
import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.RingTheory.DiscreteValuationRing.UnramifiedCharacter

/-!
# Unramified characters of the Borel subgroup of a Chevalley group

Let `D` be a Chevalley datum with group scheme `𝒢` over `ℤ`, torus `T` and `B = U T`, and let `R` be
a discrete valuation ring with fraction field `K` and uniformizer `ϖ`. A representation of `B(K)` on
its coefficient ring `A` is unramified if it is trivial on the elements that come from `𝒢(R)`. This
file shows that the values of such a representation at the points `T(ϖ ^ l)`, for
`l : Fin t.rank → ℤ`, can be prescribed by any character of the cocharacter lattice `ℤ ^ rank` with
values in the units of `A`.

The coinduction of such a representation to `𝒢(K)` consists of all equivariant functions, with no
condition of smoothness. Over a local field its smooth vectors are an unramified principal series of
`𝒢(K)`, with the same `𝒢(R)`-fixed vectors, as `𝒢(R)` is open.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.exists_apply_borelTorusPoints_zpow_eq`: the statement above.

## References

* P. Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure Math. 33.1 (1979),
  §3.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
  {R K A : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommSemiring A] {ϖ : Kˣ} {ϖ' : R}

/-- **Unramified characters of the Borel subgroup.** Every character `ψ` of the cocharacter lattice
is the function `l ↦ σ (T(ϖ ^ l))` for a representation `σ` of `B(K)` on the coefficient ring that
is trivial on the elements that come from `𝒢(R)`. -/
theorem exists_apply_borelTorusPoints_zpow_eq (hϖ : Irreducible ϖ') (h : algebraMap R K ϖ' = ϖ)
    (ψ : Multiplicative (Fin t.rank → ℤ) →* Aˣ) :
    ∃ σ : Representation A (D.borelSubgroup K) A,
      (∀ b : D.borelSubgroup K, (b : D.points K) ∈ ((D.pointsPresentation R).map
        (D.pointsPresentation K) (algebraMap R K)).range → σ b = 1) ∧
        ∀ l : Fin t.rank → ℤ, σ (D.borelTorusPoints K fun i ↦ ϖ ^ l i) 1 = ψ (.ofAdd l) := by
  obtain ⟨χ, hχ, hχψ⟩ := hϖ.exists_monoidHom_apply_zpow_eq h ψ
  refine ⟨.ofLinearCharacter (χ.comp (D.borelTorusParameter K)), fun b hb ↦ ?_, fun l ↦ ?_⟩
  · obtain ⟨r, hr⟩ := D.exists_units_eq_borelTorusParameter (IsFractionRing.injective R K) hb
    refine (Representation.ofLinearCharacter_apply_eq_one_iff _).mpr ?_
    rw [MonoidHom.comp_apply, hr]
    exact hχ r
  · simp [hχψ]

end TauCeti.DynkinType.ChevalleyDatum
