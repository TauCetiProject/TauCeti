/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Coroot

/-!
# Split maximal tori of closed subgroups

Let `G` be an affine group over a commutative ring `R` with a split maximal torus `T`, and let `K`
be a closed subgroup of `G` that contains `T`. Then `T` is a split maximal torus of `K`. A torus of
a geometric fibre of `K` that contains the fibre of `T` is also a torus of the fibre of `G`, so
maximality passes from `G` to `K`.

In Hopf coordinates, `K` is given by a Hopf ideal `I` of the coordinate ring `H` of `G`, and the
condition `T ⊆ K` is the inclusion `I ≤ T.definingIdeal`. The coordinate map of `T` as a torus of
`K` is the factorization of `H → R[ℤʳ]` through `H ⧸ I`.

## Main definitions

* `TauCeti.SplitMaximalTorus.codRestrict`: the torus `T` as a split maximal torus of `K`.

## Main results

* `TauCeti.SplitMaximalTorus.mkQuotient_comp_codRestrict_coordinateMap`: the inclusion of `T` in `K`
  followed by that of `K` in `G` is the inclusion of `T` in `G`.
* `TauCeti.SplitMaximalTorus.definingIdeal_codRestrict`: the Hopf ideal of `T` in `K`.
* `TauCeti.SplitMaximalTorus.cocharacter_codRestrict_comp` and
  `TauCeti.SplitMaximalTorus.mapDomain_mkQuotient_corootPoints_codRestrict`: for a fixed
  root datum `P` on the character lattice of `T`, the cocharacters of `T` and the homomorphisms
  `α_i^∨ : 𝔾ₘ → T` that `P` gives are compatible with the inclusion of `K` in `G`.
* `TauCeti.SplitMaximalTorus.comapOfIso_baseChange_codRestrict`: compatibility with base change.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XII, Définition 1.3 (maximal
  tori of group schemes), and Exposé XXII, §5.4 (subgroups that contain a split maximal torus).
-/

public section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus

universe u v w

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
  (T : SplitMaximalTorus R H r) {I : HopfIdeal R H} (hI : I ≤ T.definingIdeal)

private theorem toIdeal_le_ker (hI : I ≤ T.definingIdeal) :
    I.toIdeal ≤ RingHom.ker T.coordinateMap.hom.toAlgHom.toRingHom :=
  (HopfIdeal.toIdeal_le_toIdeal.mpr (hI.trans_eq T.definingIdeal_eq_kerOfSurjective)).trans_eq
    (HopfIdeal.kerOfSurjective_toIdeal _ _)

/-- **A split maximal torus of a closed subgroup.** If a closed subgroup `K` of `G`, with Hopf ideal
`I`, contains the split maximal torus `T` of `G`, then `T` is a split maximal torus of `K`. -/
noncomputable def codRestrict : SplitMaximalTorus R (CommHopfAlgCat.quotient H I) r where
  coordinateMap := CommHopfAlgCat.liftQuotient I T.coordinateMap (T.toIdeal_le_ker hI)
  surjective := CommHopfAlgCat.liftQuotient_surjective_of_surjective I _ _ T.surjective
  maximal k _ _ _ := by
    have hq := CommHopfAlgCat.mkQuotient_surjective H I
    have hs := CommHopfAlgCat.liftQuotient_surjective_of_surjective I _ (T.toIdeal_le_ker hI)
      T.surjective
    have h := T.isMaximalTorus_geometricFiber k
    have hT : T.definingIdeal = (HopfIdeal.kerOfSurjective _ hs).comapOfSurjective _ hq := by
      ext x
      rw [mem_definingIdeal, HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_kerOfSurjective,
        ← BialgHom.comp_apply, ← CommHopfAlgCat.hom_comp,
        CommHopfAlgCat.mkQuotient_comp_liftQuotient]
    rw [hT, CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective] at h
    exact HopfIdeal.IsMaximalTorus.of_comapOfSurjective
      (H := .of k (CommHopfAlgCat.baseChange (K := k) H))
      (K := .of k (CommHopfAlgCat.baseChange (K := k) (CommHopfAlgCat.quotient H I)))
      (ObjectProperty.homMk (CommHopfAlgCat.baseChangeMap (K := k) (CommHopfAlgCat.mkQuotient H I)))
      (CommHopfAlgCat.baseChangeMap_surjective _ hq) h

/-- The inclusion of `T` in `K` followed by the inclusion of `K` in `G` is the inclusion of `T` in
`G`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_codRestrict_coordinateMap :
    CommHopfAlgCat.mkQuotient H I ≫ (T.codRestrict hI).coordinateMap = T.coordinateMap :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- The inclusion of `T` in `K` followed by the inclusion of `K` in `G` is the inclusion of `T` in
`G`, as an identity of bialgebra homomorphisms. -/
-- `simp↓`, since `simp` would otherwise first rewrite the homomorphism underlying `mkQuotient`.
@[simp↓]
theorem hom_codRestrict_coordinateMap_comp :
    (T.codRestrict hI).coordinateMap.hom.comp (CommHopfAlgCat.mkQuotient H I).hom =
      T.coordinateMap.hom := by
  rw [← CommHopfAlgCat.hom_comp, mkQuotient_comp_codRestrict_coordinateMap]

/-- The Hopf ideal of `T` in `K` is the image of the Hopf ideal of `T` in `G`. -/
@[simp]
theorem definingIdeal_codRestrict :
    (T.codRestrict hI).definingIdeal = T.definingIdeal.map (CommHopfAlgCat.mkQuotient H I).hom := by
  ext x
  obtain ⟨x, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective H I x
  rw [mem_definingIdeal, ← BialgHom.comp_apply, hom_codRestrict_coordinateMap_comp,
    ← mem_definingIdeal]
  conv_lhs => rw [← HopfIdeal.comapOfSurjective_map_mkBialgHom hI]
  exact HopfIdeal.mem_comapOfSurjective

section Points

variable {A : Type*} [CommRing A] [Algebra R A]

/-- A point of `T`, regarded as a point of `K` and then of `G`, is that point of `T` regarded as a
point of `G`. -/
-- `simp↓`, since `simp` would otherwise first rewrite the homomorphism underlying `mkQuotient`.
@[simp↓]
theorem mapDomain_mkQuotient_codRestrict
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)) :
    (CommHopfAlgCat.mkQuotient H I).hom.mapDomain
        ((T.codRestrict hI).coordinateMap.hom.mapDomain t) =
      T.coordinateMap.hom.mapDomain t := by
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, hom_codRestrict_coordinateMap_comp]

variable {ι : Type v} {Y : Type w} [AddCommGroup Y] (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y)

/-- The cocharacter of `T` given by a coweight, as a cocharacter of `K`, composes with the inclusion
of `K` in `G` to the corresponding cocharacter of `G`. -/
-- `simp↓`, since `simp` would otherwise first rewrite the homomorphism underlying `mkQuotient`.
@[simp↓]
theorem cocharacter_codRestrict_comp (y : Y) :
    ((T.codRestrict hI).cocharacter P y).comp (CommHopfAlgCat.mkQuotient H I).hom =
      T.cocharacter P y := by
  rw [cocharacter_def, BialgHom.cocharacter_comp, hom_codRestrict_coordinateMap_comp,
    cocharacter_def]

/-- Let `P` be a root datum on the character lattice of `T`. On points, the homomorphism `𝔾ₘ → K`
given by a coroot of `P`, followed by the inclusion of `K` in `G`, is the homomorphism `𝔾ₘ → G`
given by this coroot. The roots of `P` need not be roots of `K`. -/
-- `simp↓`, since `simp` would otherwise first rewrite the homomorphism underlying `mkQuotient`.
@[simp↓]
theorem mapDomain_mkQuotient_corootPoints_codRestrict (i : ι) (c : Aˣ) :
    (CommHopfAlgCat.mkQuotient H I).hom.mapDomain ((T.codRestrict hI).corootPoints P i c) =
      T.corootPoints P i c := by
  rw [corootPoints_def, corootPoints_def, ← Cocharacter.pointsHom_comp,
    cocharacter_codRestrict_comp]

end Points

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S]

/-- **Compatibility with base change.** The base change of `T` as a torus of `K` is the base change
of `T` as a torus of the base change of `K`, under the identification of the two coordinate rings of
the base change of `K`. -/
theorem comapOfIso_baseChange_codRestrict :
    ((T.codRestrict hI).baseChange S).comapOfIso (CommHopfAlgCat.quotientBaseChangeIso I) =
      (T.baseChange S).codRestrict
        ((CommHopfAlgCat.baseChangeHopfIdeal_mono hI).trans_eq
          (T.definingIdeal_baseChange S).symm) := by
  ext1
  refine CommHopfAlgCat.mkQuotient_hom_ext ?_
  simp only [comapOfIso_coordinateMap, baseChange_coordinateMap, ← Category.assoc,
    CommHopfAlgCat.mkQuotient_comp_quotientBaseChangeIso_hom, ← CommHopfAlgCat.baseChangeMap_comp,
    mkQuotient_comp_codRestrict_coordinateMap]

end BaseChange

end TauCeti.SplitMaximalTorus
