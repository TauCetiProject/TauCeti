/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Rescale
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints

/-!
# Conjugating a pinning by a point of its torus

Let `P` be a pinning (`TauCeti.Pinning`) of a reductive group `G = Spec H` over a ring `R` with
connected spectrum, with torus `T`, Borel subgroup `B` and root vectors `X_α`. An `R`-point `t` of
`T` gives a point `g` of `G`, and the inner automorphism `c_g : x ↦ g x g⁻¹` transports `P` to
another pinning of `G`. This file computes it: `c_g` fixes `T` with its parametrization and fixes
`B`, and it multiplies the root vector `X_α` by the value `α(t)` of the simple root `α` at `t`. In
other words the transported pinning is the rescaling (`TauCeti.Pinning.rescale`) of `P` by the
family of units `χ ↦ χ(t)`:

`P.comapOfIso c_g = P.rescale (χ ↦ χ(t))`.

There is no inverse in the exponent. The transport `P.comapOfIso e` applies the differential of the
group morphism with coordinate map `e` to the root vectors; the coordinate map of `c_g` is
`CommHopfAlgCat.innerConjugationIso H g`, its differential is the adjoint action `Ad g`, and `Ad g`
is multiplication by `α(t)` on the root space of `α`.

Consequently `c_g` fixes `P` exactly when every simple root is trivial at `t`. Every pinning with
torus `T` and Borel subgroup `B` is a rescaling of `P` (`TauCeti.Pinning.exists_rescale_eq`), and it
is the transport of `P` along `c_g` exactly when its units at the simple roots are the values of the
simple roots at `t`.

The point `t` is an algebra map out of the coordinate ring of the split torus, `g` is
`BialgHom.mapDomain P.torus.coordinateMap.hom t`, and `χ(t)` is
`TauCeti.DiagonalizableGroup.charOfPoint t.ofConv (Multiplicative.ofAdd χ)`.

## Main declarations

* `TauCeti.Pinning.comapOfIso_innerConjugationIso_borel`: conjugation by a point of the torus fixes
  the Borel subgroup. That it fixes the torus is
  `TauCeti.SplitMaximalTorus.comapOfIso_innerConjugationIso`.
* `TauCeti.Pinning.comapOfIso_innerConjugationIso`: conjugation by `t` is rescaling by `χ ↦ χ(t)`.
* `TauCeti.Pinning.comapOfIso_innerConjugationIso_eq_self_iff`: conjugation by `t` fixes the pinning
  exactly when `α(t) = 1` for every simple root `α`.
* `TauCeti.Pinning.rescale_eq_comapOfIso_innerConjugationIso_iff`: a rescaling by a family `c` is
  conjugation by `t` exactly when `α(t) = c α` for every simple root `α`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1, Remark 6.1.2 and §7.1.
* SGA 3, Exposé XXIII, 1.1 (épinglages).
-/

public section

open CategoryTheory WithConv

namespace TauCeti.Pinning

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum R)] {r : ℕ} (P : Pinning R H r)
  (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R))

/-- Conjugation by a point of the torus of a pinning fixes its Borel subgroup, which contains the
torus. -/
theorem comapOfIso_innerConjugationIso_borel :
    (P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom t))).borel =
      P.borel := by
  simp only [comapOfIso_borel, CommHopfAlgCat.innerConjugationIso_hom_hom,
    ← HopfIdeal.conjugate_eq_comapOfSurjective]
  exact P.torus.conjugate_mapDomain_coordinateMap_eq_self_of_le_definingIdeal t
    P.borel_le_torus

/-- **Conjugation by a point of the torus rescales a pinning.** The transport of a pinning along
conjugation by a point `t` of its torus has the same torus and the same Borel subgroup, and its root
vector at a simple root `α` is `α(t) • X_α`: it is the rescaling by the family `χ ↦ χ(t)`. -/
@[simp↓]
theorem comapOfIso_innerConjugationIso :
    P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom t)) =
      P.rescale fun χ ↦ DiagonalizableGroup.charOfPoint t.ofConv (Multiplicative.ofAdd χ) := by
  refine ext_rootVector ?_ ?_ fun α _ _ ↦ ?_
  · rw [comapOfIso_torus, rescale_torus, SplitMaximalTorus.comapOfIso_innerConjugationIso]
  · rw [comapOfIso_innerConjugationIso_borel, rescale_borel]
  · rw [comapOfIso_rootVector, rescale_rootVector, CommHopfAlgCat.innerConjugationIso_hom_hom,
      Derivation.dualCotangentMap_pointConjugationBialgEquiv,
      Derivation.basePointsRepresentation_mapDomain_of_mem_adjointWeightSpace _ _
        (P.rootVector_mem _)]
    -- The two sides differ only in the presentation of the character group: as the bundled
    -- `SplitTorus.characterGroup` in `P.torus.coordinateMap`, and as `Multiplicative (_ →₀ ℤ)`
    -- in the statement.
    rfl

/-- **A rescaling of a pinning is conjugation by a point `t` of the torus exactly when its units at
the simple roots are the values of the simple roots at `t`.** By
`TauCeti.Pinning.exists_rescale_eq` every pinning with the torus and the Borel subgroup of `P` is a
rescaling of `P`. -/
theorem rescale_eq_comapOfIso_innerConjugationIso_iff (c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ) :
    P.rescale c =
        P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom t)) ↔
      ∀ α, P.torus.IsSimpleRoot P.borel α →
        DiagonalizableGroup.charOfPoint t.ofConv (Multiplicative.ofAdd α) = c α := by
  rw [comapOfIso_innerConjugationIso, eq_comm, rescale_eq_rescale_iff]

/-- **Conjugation by a point `t` of the torus fixes a pinning exactly when every simple root is
trivial at `t`.** -/
theorem comapOfIso_innerConjugationIso_eq_self_iff :
    P.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain P.torus.coordinateMap.hom t)) = P ↔
      ∀ α, P.torus.IsSimpleRoot P.borel α →
        DiagonalizableGroup.charOfPoint t.ofConv (Multiplicative.ofAdd α) = 1 := by
  simpa only [rescale_one, Pi.one_apply, eq_comm (a := P)] using
    P.rescale_eq_comapOfIso_innerConjugationIso_iff t 1

end TauCeti.Pinning
