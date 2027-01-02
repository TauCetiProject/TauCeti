/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Corestriction.Coinvariants
public import TauCeti.NumberTheory.ClassFieldTheory.Local.CohomologicalDimension.Strict

/-!
# Corestriction on `H²` of a local field

Let `K` be a nonarchimedean local field with absolute Galois group `G_K = Gal(Kˢ/K)`. The cohomology
of `G_K` vanishes above degree two, for all discrete coefficients
(`TauCeti.ClassFieldTheory.subsingleton_continuousCohomology_galSeparableClosure_of_two_lt`). So
corestriction from an open subgroup `U` is surjective on `H²`, and for `U` normal it induces an
isomorphism

```text
H²(U, M)_{G_K ⧸ U} ≅ H²(G_K, M)
```

for every discrete `G_K`-module `M`, torsion or not. For the coefficients `ℤ/m(j) = μₘ^{⊗j}` and a
finite Galois extension `E/K` inside `Kˢ`, this is the descent isomorphism
`H²(G_E, ℤ/m(j))_{Gal(E/K)} ≅ H²(G_K, ℤ/m(j))`.

## Main results

* `TauCeti.ClassFieldTheory.corestriction_two_surjective`: corestriction `H²(U, M) → H²(G_K, M)` is
  surjective for every open subgroup `U`.
* `TauCeti.ClassFieldTheory.corestrictionCoinvariants_two_bijective`: the map
  `H²(U, M)_{G_K} → H²(G_K, M)` is bijective for `U` normal.
* `TauCeti.ClassFieldTheory.h2GaloisCoinvariantsEquiv`: the isomorphism
  `H²(G_E, M)_{Gal(E/K)} ≃+ H²(G_K, M)` for a finite Galois extension `E/K`, in particular for
  `M = ℤ/m(j)`, the module `TauCeti.FiniteTateTwist K m j`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (3.3.11) and
  (7.2.5).
-/

public section

namespace TauCeti.ClassFieldTheory

open ContCohomology _root_.TauCeti.ContinuousCohomology

open _root_.Representation (Coinvariants)

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]

section Subgroup

variable {U : Subgroup (AbsoluteGaloisGroup K)} [U.FiniteIndex]
  (hU : IsOpen (U : Set (AbsoluteGaloisGroup K)))

/-- **Corestriction is surjective on `H²` of a local field**, from every open subgroup `U` of `G_K`
and for every discrete `G_K`-module `M`, torsion or not. -/
theorem corestriction_two_surjective : Function.Surjective (corestriction U M hU 2) := by
  have := subsingleton_continuousCohomology_galSeparableClosure_of_two_lt (K := K)
    (DiscreteCoind.traceKer (AbsoluteGaloisGroup K) U M) (Nat.lt_succ_self 2)
  exact corestriction_surjective_of_subsingleton U M hU 2

/-- **Corestriction is an isomorphism `H²(U, M)_{G_K} ≅ H²(G_K, M)`** for an open normal subgroup
`U` of the absolute Galois group of a local field `K` and every discrete `G_K`-module `M`, torsion
or not. -/
theorem corestrictionCoinvariants_two_bijective [U.Normal] :
    Function.Bijective (corestrictionCoinvariants U M hU 2) := by
  have := subsingleton_continuousCohomology_galSeparableClosure_of_two_lt (K := K)
    (DiscreteCoind.traceKerCoverKer U M) (Nat.lt_succ_self 2)
  exact ⟨corestrictionCoinvariants_injective_of_subsingleton U M hU 2,
    (corestrictionCoinvariants_surjective_iff U M hU 2).2 (corestriction_two_surjective M hU)⟩

end Subgroup

variable (E : IntermediateField K (SeparableClosure K)) [Normal K E] [FiniteDimensional K E]

/-- **Galois descent for `H²` of a local field**: corestriction induces an isomorphism
`H²(G_E, M)_{Gal(E/K)} ≃ H²(G_K, M)`, for a finite Galois extension `E/K` of local fields and every
discrete `G_K`-module `M`, for instance a Tate twist `ℤ/m(j)`. -/
noncomputable def h2GaloisCoinvariantsEquiv :
    (galoisConjRepresentation E M 2).Coinvariants ≃+
      continuousCohomology 2 (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) M) :=
  galoisCorestrictionCoinvariantsEquiv
    (corestrictionCoinvariants_two_bijective M E.fixingSubgroup_isOpen)

/-- The descent isomorphism sends the class of `x` to its corestriction. -/
@[simp]
theorem h2GaloisCoinvariantsEquiv_mk
    (x : continuousCohomology 2 (ofDiscreteModule ℤ E.fixingSubgroup M)) :
    h2GaloisCoinvariantsEquiv M E (Coinvariants.mk _ x) =
      corestriction E.fixingSubgroup M E.fixingSubgroup_isOpen 2 x :=
  galoisCorestrictionCoinvariantsEquiv_mk ..

/-- The inverse of the descent isomorphism sends the corestriction of `x` to the class of `x`. -/
@[simp]
theorem h2GaloisCoinvariantsEquiv_symm_corestriction
    (x : continuousCohomology 2 (ofDiscreteModule ℤ E.fixingSubgroup M)) :
    (h2GaloisCoinvariantsEquiv M E).symm
        (corestriction E.fixingSubgroup M E.fixingSubgroup_isOpen 2 x) =
      Coinvariants.mk _ x :=
  galoisCorestrictionCoinvariantsEquiv_symm_corestriction ..

end TauCeti.ClassFieldTheory
