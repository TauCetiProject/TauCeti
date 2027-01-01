/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.ClosedSubgroup
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.LinearAlgebra.RootSystem.Restrict

/-!
# Root groups of closed subgroups

Let `G` be an affine group over a commutative ring `R` with a split maximal torus `T` and a system
of root groups `x_i : 𝔾ₐ → G` for a root datum `P`. Let `K` be a closed subgroup of `G` that
contains `T`. This file shows when `K` inherits a system of root groups.

Let `p` be a set of roots that is stable under the reflections in its members. Suppose that `K`
contains `x_i` for every `i` in `p`, and that `Lie K` is contained in the sum of `Lie T` and the
images of `Lie x_i` for `i` in `p`. Then these `x_i` are a system of root groups of `K` for the
torus `T`. The root datum is the restriction of `P` to `p`: it has the same character and
cocharacter lattices, and only the roots and coroots in `p`.

The group `K` need not be smooth, and nothing is assumed about `G` beyond its root groups.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.codRestrict`: the system of root groups of `K`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.mkQuotient_comp_codRestrict_rootHom`: the root groups of `K`
  followed by the inclusion of `K` in `G` are the root groups of `G`.
* `TauCeti.SplitMaximalTorus.RootGroups.mapDomain_mkQuotient_rootPoints_codRestrict`: the same on
  points.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §5.4 and §5.10
  (subgroups of a split group that contain the torus).
* B. Conrad, *Reductive group schemes*, §5.1.
-/

public section

open CategoryTheory TauCeti.AdditiveGroup WithConv

namespace TauCeti.SplitMaximalTorus

universe u v w

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
  {T : SplitMaximalTorus R H r} {ι : Type v} {Y : Type w} [AddCommGroup Y]
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

namespace RootGroups

variable (D : T.RootGroups P) {I : HopfIdeal R H} (hI : I ≤ T.definingIdeal) (p : ι → Prop)
  (hp : ∀ i, p i → ∀ j, p (P.reflectionPerm i j) ↔ p j)
  (hx : ∀ i, p i → I ≤ HopfIdeal.kerOfSurjective (D.rootHom i).hom (D.rootHom_surjective i))
  (hLie : LinearMap.range (Derivation.dualCotangentMap (CommHopfAlgCat.mkQuotient H I).hom) ≤
    LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom) ⊔
      ⨆ i : {i // p i}, LinearMap.range (Derivation.dualCotangentMap (D.rootHom i).hom))

private theorem toIdeal_le_ker {i : ι}
    (h : I ≤ HopfIdeal.kerOfSurjective (D.rootHom i).hom (D.rootHom_surjective i)) :
    I.toIdeal ≤ RingHom.ker (D.rootHom i).hom.toAlgHom.toRingHom := fun _ hy ↦
  BialgHom.mem_ker_toAlgHom_toRingHom.mpr ((HopfIdeal.mem_kerOfSurjective _ _).mp (h hy))

private theorem hom_liftQuotient_comp {i : ι}
    (h : I ≤ HopfIdeal.kerOfSurjective (D.rootHom i).hom (D.rootHom_surjective i)) :
    (CommHopfAlgCat.liftQuotient I (D.rootHom i) (D.toIdeal_le_ker h)).hom.comp
      (CommHopfAlgCat.mkQuotient H I).hom = (D.rootHom i).hom := by
  rw [← CommHopfAlgCat.hom_comp, CommHopfAlgCat.mkQuotient_comp_liftQuotient]

private theorem mapDomain_mkQuotient_liftQuotient {i : ι}
    (h : I ≤ HopfIdeal.kerOfSurjective (D.rootHom i).hom (D.rootHom_surjective i))
    {A : Type*} [CommRing A] [Algebra R A] (x : WithConv (coordinateHopfAlgebra R →ₐ[R] A)) :
    (CommHopfAlgCat.mkQuotient H I).hom.mapDomain
        ((CommHopfAlgCat.liftQuotient I (D.rootHom i) (D.toIdeal_le_ker h)).hom.mapDomain x) =
      (D.rootHom i).hom.mapDomain x := by
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, D.hom_liftQuotient_comp h]

/-- **The root groups of a closed subgroup.** Let `K` be a closed subgroup that contains the torus
`T`, with Hopf ideal `I`, and let `p` be a set of roots that is stable under the reflections in its
members. If `K` contains the root groups `x_i` with `i` in `p`, and `Lie K` lies in the sum of
`Lie T` and the images of the differentials of these `x_i`, then they form a system of root groups
of `K` for `T` and the restriction of the root datum to `p`. -/
noncomputable def codRestrict : (T.codRestrict hI).RootGroups (P.restrictIdx p hp) where
  rootHom i := CommHopfAlgCat.liftQuotient I (D.rootHom i) (D.toIdeal_le_ker (hx i i.property))
  rootHom_surjective i :=
    CommHopfAlgCat.liftQuotient_surjective_of_surjective I _ _ (D.rootHom_surjective i)
  hasConjugationWeight i := by
    refine .of_comp (CommHopfAlgCat.mkQuotient_surjective H I) ?_
    rw [hom_codRestrict_coordinateMap_comp, D.hom_liftQuotient_comp (hx i i.property),
      RootPairing.restrictIdx_root]
    exact D.hasConjugationWeight i
  range_sup_iSup_range_eq_top := by
    have hinj := (CommHopfAlgCat.mkQuotient H I).hom.dualCotangentMap_injective_of_surjective
      (CommHopfAlgCat.mkQuotient_surjective H I)
    refine Submodule.map_injective_of_injective hinj (le_antisymm (Submodule.map_mono le_top) ?_)
    rw [Submodule.map_top, Submodule.map_sup, Submodule.map_iSup, ← LinearMap.range_comp,
      ← Derivation.dualCotangentMap_comp, hom_codRestrict_coordinateMap_comp]
    refine hLie.trans (sup_le_sup_left (iSup_mono fun i ↦ ?_) _)
    rw [← LinearMap.range_comp, ← Derivation.dualCotangentMap_comp,
      D.hom_liftQuotient_comp (hx i i.property)]
  mapDomain_mul_opposite i A _ _ a b c hc := by
    refine BialgHom.mapDomain_injective_of_surjective _
      (CommHopfAlgCat.mkQuotient_surjective H I) ?_
    simp only [map_mul, corootPoints_restrictIdx, RootPairing.coe_restrictIdx_reflectionPerm]
    have hi := (hp i i.property i).mpr i.property
    rw [mapDomain_mkQuotient_corootPoints_codRestrict,
      D.mapDomain_mkQuotient_liftQuotient (hx i i.property),
      D.mapDomain_mkQuotient_liftQuotient (hx _ hi), D.mapDomain_mkQuotient_liftQuotient (hx _ hi),
      D.mapDomain_mkQuotient_liftQuotient (hx i i.property)]
    exact D.mapDomain_mul_opposite i A a b c hc

/-- The root group `x_i` of `K`, followed by the inclusion of `K` in `G`, is the root group `x_i`
of `G`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_codRestrict_rootHom (i : {i // p i}) :
    CommHopfAlgCat.mkQuotient H I ≫ (D.codRestrict hI p hp hx hLie).rootHom i = D.rootHom i :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- The point `x_i(a)` of `K` is the point `x_i(a)` of `G`. -/
-- Not `@[simp]`: `simp` rewrites the homomorphism underlying `mkQuotient` first.
theorem mapDomain_mkQuotient_rootPoints_codRestrict {A : Type*} [CommRing A] [Algebra R A]
    (i : {i // p i}) (a : Multiplicative A) :
    (CommHopfAlgCat.mkQuotient H I).hom.mapDomain
        ((D.codRestrict hI p hp hx hLie).rootPoints i a) = D.rootPoints i a := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
  rw [rootPoints_ofAdd, rootPoints_ofAdd]
  exact D.mapDomain_mkQuotient_liftQuotient (hx i i.property) _

end RootGroups

end TauCeti.SplitMaximalTorus
