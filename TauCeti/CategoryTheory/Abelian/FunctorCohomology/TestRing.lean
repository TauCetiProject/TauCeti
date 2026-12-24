/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.LocallyConstant
public import TauCeti.Algebra.Category.Ring.TestRing
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.PartitionDescent

import TauCeti.CategoryTheory.Types.Basic
import TauCeti.RingTheory.Idempotents.Product

/-!
# Cohomology of functors on rings, computed on test rings

Let `Λ` be an abelian group. Write `LC_Λ` for the functor on test rings (`TauCeti.TestRingCat`)
sending a test ring `A` to the group of locally constant functions `Spec A → Λ`. The *cohomology*
of a functor on rings `Y : CommRingCat ⥤ Type` with coefficients in `Λ` is

`Hⁿ_Λ(Y) = Extⁿ(ℤ[Y|_Test], LC_Λ)`,

the Ext group, in functors from test rings to abelian groups, from the free abelian functor on the
restriction of `Y` to test rings to `LC_Λ`. A map `u : X ⟶ Y` gives the pull-back
`u* : Hⁿ_Λ(Y) ⟶ Hⁿ_Λ(X)`; `u` is a `Λ`-equivalence if `u*` is bijective in every degree, and `u`
has dense image if the image of its restriction to test rings is dense for `LC_Λ`
(`CategoryTheory.Subfunctor.IsDenseFor`).

On test rings the coefficient functor `LC_Λ` splits along idempotents
(`CategoryTheory.HasPartitions`): an idempotent `e` of a test ring `A` is killed universally by the
quotient map `A ⟶ A ⧸ (e)`, whose target is again a test ring, and two maps that identify `A` with
a product `B₁ × B₂` identify `LC_Λ(A)` with `LC_Λ(B₁) × LC_Λ(B₂)`. As any two elements of a test
ring become comparable for divisibility after splitting along an idempotent, `LC_Λ` has Zariski
descent when `Λ` lives in a universe containing `TestRingCat`
(`TauCeti.TestRingCat.hasZariskiDescent_locallyConstant`, from
`CategoryTheory.HasPartitions.hasZariskiDescent`).

The functor `Hom(B, -)` represented by a test ring `B`, restricted to test rings, is corepresented
by `B` itself, and so is every functor on test rings with a map to it that is bijective at every
test ring. The free abelian functor of such a functor is projective: such functors have no higher
cohomology, and in degree `0` the additive Yoneda lemma gives `H⁰_Λ(Hom(B, -)) = LC_Λ(B)`. When
`B` and `B'` have connected spectra, for instance when they are domains, both groups are `Λ` and
every map `Hom(B', -) ⟶ Hom(B, -)` is a `Λ`-equivalence.

## Main definitions

* `TauCeti.TestRingCat.locallyConstant Λ`: the coefficient functor `LC_Λ` on test rings.
* `TauCeti.TestRingCat.corepresentableByOfBijective`: a functor on test rings with a map to
  `Hom(B, -)|_Test` bijective at every test ring is corepresented by `B`.
* `TauCeti.TestRingCat.cohomology Λ Y n`: the cohomology `Hⁿ_Λ(Y)` of a functor on rings, and
  `TauCeti.TestRingCat.cohomologyMap Λ u n` the pull-back along `u : X ⟶ Y`.
* `TauCeti.TestRingCat.IsCohomologyEquiv Λ u`: `u` is a `Λ`-equivalence.
* `TauCeti.TestRingCat.HasDenseImage Λ u`: `u` has dense image for `Λ`.

## Main results

* `TauCeti.TestRingCat.hasPartitions_locallyConstant`: `LC_Λ` has partitions for the inclusion of
  test rings into rings.
* `TauCeti.TestRingCat.hasZariskiDescent_locallyConstant`: `LC_Λ` has Zariski descent for the
  inclusion of test rings into rings, for `Λ` in a universe containing `TestRingCat`.
* `TauCeti.TestRingCat.isCohomologyEquiv_of_bijective`: a map bijective at every test ring is a
  `Λ`-equivalence.
* `TauCeti.TestRingCat.subsingleton_ext_of_bijective` and
  `TauCeti.TestRingCat.bijective_ext_mk₀_of_bijective`: if a functor `T` on test rings maps to
  `Hom(B, -)|_Test` for a test ring `B` by a map bijective at every test ring, then for every
  `F : TestRingCat ⥤ AddCommGrpCat`, `Extⁿ(ℤ[T], F) = 0` for `n > 0`, and pull-back identifies
  `F(B)` with `Ext⁰(ℤ[T], F)`; for `F = LC_Λ` and a functor `Y` on rings over `Hom(B, -)` these are
  `TauCeti.TestRingCat.subsingleton_cohomology_of_bijective` and
  `TauCeti.TestRingCat.bijective_cohomologyMap_mk₀_of_bijective`.
* `TauCeti.TestRingCat.isExtEquivFor_locallyConstant_of_connectedSpace` and
  `TauCeti.TestRingCat.isCohomologyEquiv_of_connectedSpace`: maps between such functors over test
  rings with connected spectra are equivalences for `LC_Λ`.
* `TauCeti.TestRingCat.exists_cohomologyMap_eq_of_isColimit` and
  `TauCeti.TestRingCat.exists_cohomologyMap_eq_zero_of_isColimit`: for a filtered colimit `A` of
  test rings `A_j` preserved by the forgetful functor to types (for instance a small one),
  `Hⁿ_Λ(Hom(A, -))` is the colimit of the `Hⁿ_Λ(Hom(A_j, -))`: every class comes from some `A_j`,
  and a class at `A_j` that vanishes at `A` vanishes at some later `A_i`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, files
  `src/Lib/Cohomology/Etale/Basic.lean` (declarations `New.Variety.locConstCoeff`,
  `New.Variety.TestCohomology.map`, `New.Variety.IsTestCohomEquiv`,
  `New.Variety.HasCohomDenseImage`), `src/Lib/Cohomology/Etale/DenseSubfunctors.lean`
  (`New.Variety.hasPartitions_locConstCoeff`) and `src/Lib/Cohomology/Etale/FilteredLimits.lean`
  (`New.Variety.IsAcyclicOver.of_bijective`, `New.Variety.bijective_const_of_isDomain`,
  `New.Variety.IsAcyclicOver.isCohomEquiv`, `New.Variety.continuousUpTo_locConstCoeff`); Apache
  2.0, Copyright 2026 Anthropic, PBC. The definitions and statements are adapted from these
  declarations.
* `riemann-hypothesis`, https://github.com/leanprover-community/riemann-hypothesis at commit
  `bc0e48a9c6`, file `src/Lib/Cohomology/Etale/ProperFunctors.lean`, where the Zariski descent of
  `LC_Λ` (`hasZariskiDescent_locallyConstant` here) is the step `h_zar`, an application of
  `New.Variety.HasPartitions.hasZariskiDescent`; Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory Limits Abelian Opposite

universe t t' w u

namespace TauCeti.TestRingCat

variable (Λ : Type w) [AddCommGroup Λ]

/-- The coefficient functor `LC_Λ` on test rings: a test ring `A` goes to the group of locally
constant functions `Spec A → Λ`, and a map of test rings acts by pulling back along the induced
map of spectra. -/
abbrev locallyConstant : TestRingCat.{u} ⥤ AddCommGrpCat.{max u w} :=
  CommRingCat.isTestRing.ι ⋙ CommRingCat.locallyConstantSpec Λ

variable {Λ} in
/-- On elements, `LC_Λ` acts on maps of test rings as `PrimeSpectrum.locallyConstantFunctor Λ`, the
functor to types for which continuity along filtered colimits is stated. -/
private lemma locallyConstant_map_eq_locallyConstantFunctor_map {A B : TestRingCat.{u}} (φ : A ⟶ B)
    (g : LocallyConstant (PrimeSpectrum A.obj) Λ) :
    (locallyConstant Λ).map φ g = (PrimeSpectrum.locallyConstantFunctor Λ).map φ.hom g :=
  (CommRingCat.locallyConstantSpec_map_apply φ.hom g).trans
    (PrimeSpectrum.locallyConstantFunctor_map_apply φ.hom g).symm

/-- `LC_Λ` has *partitions* for the inclusion of test rings into rings: an idempotent `e` of a test
ring `A` is killed universally by the quotient map `A ⟶ A ⧸ (e)`, whose target is again a test ring
because the ideal `(e)` is radical; and two maps that identify `A` with a product `B₁ × B₂` identify
`LC_Λ(A)` with `LC_Λ(B₁) × LC_Λ(B₂)`, the spectrum of `A` being the disjoint union of those of `B₁`
and `B₂`. -/
theorem hasPartitions_locallyConstant :
    HasPartitions CommRingCat.isTestRing.ι (locallyConstant.{w, u} Λ) where
  exists_quotient {A e} he _ := by
    have : IsTestRing (CommRingCat.isTestRing.ι.obj A) :=
      (CommRingCat.isTestRing_iff _).1 A.property
    let I : Ideal A.obj := Ideal.span {e}
    let B : TestRingCat.{u} := ⟨CommRingCat.of (A.obj ⧸ I),
      (CommRingCat.isTestRing_iff _).2 (IsTestRing.quotient he.isRadical_span_singleton)⟩
    let π : A ⟶ B := ObjectProperty.homMk (CommRingCat.ofHom (Ideal.Quotient.mk I))
    refine ⟨B, π, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self e),
      Ideal.Quotient.mk_surjective, (Ideal.mk_ker (I := I)).le, fun B' f hf ↦ ?_⟩
    have hI (a : A.obj) (ha : a ∈ I) : f.hom a = 0 :=
      (Ideal.span_singleton_le_iff_mem (RingHom.ker f.hom.hom)).2 hf ha
    refine ⟨ObjectProperty.homMk (CommRingCat.ofHom (Ideal.Quotient.lift I f.hom.hom hI)),
      ObjectProperty.hom_ext _ (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)), fun g hg ↦ ?_⟩
    -- A map out of `A ⧸ (e)` is determined by its composite with the quotient map, which for `g`
    -- and for the lift of `f` is `f`.
    refine ObjectProperty.hom_ext _ (CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext
      (RingHom.ext fun x ↦ ?_)))
    exact (congrArg (fun φ : A ⟶ B' ↦ φ.hom x) hg).trans (Ideal.Quotient.lift_mk I _ hI).symm
  bijective_prod π₁ π₂ h := CommRingCat.locallyConstantSpec_map_prod_bijective π₁.hom π₂.hom h

/-- For a test ring `B`, the functor `Hom(B, -)` on rings, restricted to test rings, is
corepresented by `B`: maps of test rings are the ring maps between them. -/
noncomputable def corepresentableByUliftCoyoneda (B : TestRingCat.{u}) :
    (CommRingCat.isTestRing.ι ⋙ uliftCoyoneda.{w}.obj (op B.obj)).CorepresentableBy B :=
  ((Functor.CorepresentableBy.equivUliftCoyonedaIso _ _).symm (Iso.refl _)).whiskerLeft
    CommRingCat.isTestRing.fullyFaithfulι

/-- The corepresentation of `Hom(B, -)|_Test` by `B` sends a map of test rings to the underlying
ring map. The coercion is taken with values in `ULift (B.obj ⟶ C.obj)`, the `simp`-normal form of
the value of `Hom(B, -)|_Test` at `C`, so that the left-hand side is in `simp`-normal form. -/
@[simp]
lemma corepresentableByUliftCoyoneda_homEquiv (B : TestRingCat.{u}) {C : TestRingCat.{u}}
    (f : B ⟶ C) :
    DFunLike.coe (F := (B ⟶ C) ≃ ULift.{w} (B.obj ⟶ C.obj))
      (corepresentableByUliftCoyoneda.{w} B).homEquiv f = ULift.up f.hom := by
  rw [corepresentableByUliftCoyoneda, Functor.CorepresentableBy.whiskerLeft_homEquiv]
  -- The corepresentation of `Hom(B, -)` by `B` itself classifies a ring map by itself.
  rfl

/-- The functor `Hom(B, -)` on rings represented by a test ring `B`, restricted to test rings, is
corepresentable. -/
instance (B : TestRingCat.{u}) :
    (CommRingCat.isTestRing.ι ⋙ uliftCoyoneda.{w}.obj (op B.obj)).IsCorepresentable :=
  (corepresentableByUliftCoyoneda B).isCorepresentable

/-- A functor `T` on test rings with a map `q : T ⟶ Hom(B, -)|_Test` that is bijective at every
test ring is corepresented by the test ring `B`: `q` is an isomorphism onto a functor
corepresented by `B`. -/
noncomputable def corepresentableByOfBijective {T : TestRingCat.{u} ⥤ Type (max w u)}
    {B : TestRingCat.{u}} (q : T ⟶ CommRingCat.isTestRing.ι ⋙ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A)) : T.CorepresentableBy B :=
  have := (FunctorToTypes.isIso_iff_bijective q).2 hq
  (corepresentableByUliftCoyoneda B).ofIso (asIso q).symm

section Cohomology

variable [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max w u})]

/-- The cohomology `Hⁿ_Λ(Y) = Extⁿ(ℤ[Y|_Test], LC_Λ)` of a functor on rings `Y` with coefficients
in `Λ`: the Ext group, in functors from test rings to abelian groups, from the free abelian
functor on the restriction of `Y` to test rings to the locally constant functions with values in
`Λ`. -/
abbrev cohomology (Y : CommRingCat.{u} ⥤ Type (max w u)) (n : ℕ) : Type t :=
  Ext.{t} ((CommRingCat.isTestRing.ι ⋙ Y) ⋙ AddCommGrpCat.free) (locallyConstant Λ) n

variable {X Y Z : CommRingCat.{u} ⥤ Type (max w u)}

/-- The pull-back `u* : Hⁿ_Λ(Y) ⟶ Hⁿ_Λ(X)` along a map `u : X ⟶ Y` of functors on rings:
precomposition with the map `ℤ[X|_Test] ⟶ ℤ[Y|_Test]` induced by `u`. -/
noncomputable def cohomologyMap (u : X ⟶ Y) (n : ℕ) : cohomology Λ Y n →+ cohomology Λ X n :=
  (Ext.mk₀ (Functor.whiskerRight (CommRingCat.isTestRing.ι.whiskerLeft u)
    AddCommGrpCat.free)).precomp _ (zero_add n)

/-- The pull-back along `u` composes a class with the class of degree `0` of the map
`ℤ[X|_Test] ⟶ ℤ[Y|_Test]` induced by `u`. -/
lemma cohomologyMap_apply (u : X ⟶ Y) {n : ℕ} (x : cohomology Λ Y n) :
    cohomologyMap Λ u n x = (Ext.mk₀ (Functor.whiskerRight
      (CommRingCat.isTestRing.ι.whiskerLeft u) AddCommGrpCat.free)).comp x (zero_add n) :=
  (rfl)

/-- Pull-back along the identity is the identity. -/
@[simp]
lemma cohomologyMap_id (Y : CommRingCat.{u} ⥤ Type (max w u)) (n : ℕ) :
    cohomologyMap Λ (𝟙 Y) n = AddMonoidHom.id _ := by
  ext x
  rw [cohomologyMap_apply, Functor.whiskerLeft_id', Functor.whiskerRight_id', Ext.mk₀_id_comp,
    AddMonoidHom.id_apply]

/-- Pull-back is contravariantly functorial: pulling back along `u ≫ v` is pulling back along `v`
and then along `u`. -/
lemma cohomologyMap_comp (u : X ⟶ Y) (v : Y ⟶ Z) (n : ℕ) :
    cohomologyMap Λ (u ≫ v) n = (cohomologyMap Λ u n).comp (cohomologyMap Λ v n) := by
  ext x
  rw [AddMonoidHom.comp_apply, cohomologyMap_apply, cohomologyMap_apply, cohomologyMap_apply,
    Functor.whiskerLeft_comp, Functor.whiskerRight_comp, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_first_deg_zero]

/-- A map `u : X ⟶ Y` of functors on rings is a *`Λ`-equivalence* if the pull-back
`u* : Hⁿ_Λ(Y) ⟶ Hⁿ_Λ(X)` is bijective in every degree `n`. -/
def IsCohomologyEquiv (u : X ⟶ Y) : Prop :=
  ∀ n, Function.Bijective (cohomologyMap.{t} Λ u n)

/-- `u` is a `Λ`-equivalence exactly when the map `ℤ[X|_Test] ⟶ ℤ[Y|_Test]` it induces is an
equivalence for `LC_Λ`. -/
lemma isCohomologyEquiv_iff_isExtEquivFor (u : X ⟶ Y) :
    IsCohomologyEquiv.{t} Λ u ↔ IsExtEquivFor.{t} (locallyConstant Λ)
      (Functor.whiskerRight (CommRingCat.isTestRing.ι.whiskerLeft u) AddCommGrpCat.free) :=
  (isExtEquivFor_iff _).symm

/-- `Λ`-equivalences compose. -/
lemma IsCohomologyEquiv.comp {u : X ⟶ Y} {v : Y ⟶ Z} (hu : IsCohomologyEquiv.{t} Λ u)
    (hv : IsCohomologyEquiv.{t} Λ v) : IsCohomologyEquiv.{t} Λ (u ≫ v) := fun n ↦ by
  rw [cohomologyMap_comp]
  exact (hu n).comp (hv n)

/-- A map of functors on rings that is bijective at every test ring is a `Λ`-equivalence: its
restriction to test rings is an isomorphism. -/
lemma isCohomologyEquiv_of_bijective (u : X ⟶ Y)
    (hu : ∀ A : TestRingCat.{u}, Function.Bijective (u.app A.obj)) :
    IsCohomologyEquiv.{t} Λ u := by
  have := (FunctorToTypes.isIso_iff_bijective (CommRingCat.isTestRing.ι.whiskerLeft u)).2 hu
  rw [isCohomologyEquiv_iff_isExtEquivFor]
  exact isExtEquivFor_of_isIso _

/-- **Functors on test rings isomorphic to `Hom(B, -)|_Test` have no higher Ext.** If a functor
on test rings `T` maps to the functor `Hom(B, -)|_Test` represented by a test ring `B` by a map `q`
that is bijective at every test ring, then `Extⁿ(ℤ[T], F) = 0` for `n > 0`: `T` is corepresented
by `B`, so its free abelian functor is projective. -/
theorem subsingleton_ext_of_bijective (F : TestRingCat.{u} ⥤ AddCommGrpCat.{max w u})
    {T : TestRingCat.{u} ⥤ Type (max w u)} {B : TestRingCat.{u}}
    (q : T ⟶ CommRingCat.isTestRing.ι ⋙ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A)) (n : ℕ) :
    Subsingleton (Ext.{t} (T ⋙ AddCommGrpCat.free) F (n + 1)) := by
  have := (corepresentableByOfBijective q hq).isCorepresentable
  exact Ext.subsingleton_of_projective _ _ n

/-- **`Ext⁰` out of functors on test rings isomorphic to `Hom(B, -)|_Test`.** If a functor on
test rings `T` maps to the functor `Hom(B, -)|_Test` represented by a test ring `B` by a map `q`
that is bijective at every test ring, pull-back along `q` identifies `F(B)` with `Ext⁰(ℤ[T], F)`:
an element `g ∈ F(B)` goes to the pull-back of the class of the morphism `ℤ[Hom(B, -)|_Test] ⟶ F`
corresponding to `g` under the additive Yoneda lemma. -/
theorem bijective_ext_mk₀_of_bijective (F : TestRingCat.{u} ⥤ AddCommGrpCat.{max w u})
    {T : TestRingCat.{u} ⥤ Type (max w u)} {B : TestRingCat.{u}}
    (q : T ⟶ CommRingCat.isTestRing.ι ⋙ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A)) :
    Function.Bijective fun g : F.obj B ↦
      (Ext.mk₀ (Functor.whiskerRight q AddCommGrpCat.free)).comp (Ext.mk₀.{t}
        (((corepresentableByUliftCoyoneda B).freeHomAddEquiv F).symm g)) (zero_add 0) := by
  have := (FunctorToTypes.isIso_iff_bijective q).2 hq
  exact ((isExtEquivFor_of_isIso.{t} (F := F) (Functor.whiskerRight q _)).bijective 0).comp
    ((Ext.mk₀_bijective _ _).comp (AddEquiv.bijective _))

/-- **Functors on rings isomorphic to `Hom(B, -)` on test rings have no higher cohomology.** If a
functor on rings `Y` maps to the functor `Hom(B, -)` represented by a test ring `B` by a map `q`
that is bijective at every test ring, then `Hⁿ_Λ(Y) = 0` for `n > 0`. This is
`subsingleton_ext_of_bijective` for `LC_Λ` and the restriction of `q` to test rings. -/
theorem subsingleton_cohomology_of_bijective {B : TestRingCat.{u}}
    (q : Y ⟶ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A.obj)) (n : ℕ) :
    Subsingleton (cohomology.{t} Λ Y (n + 1)) :=
  subsingleton_ext_of_bijective (locallyConstant Λ) (CommRingCat.isTestRing.ι.whiskerLeft q) hq n

/-- **`H⁰_Λ` of functors on rings isomorphic to `Hom(B, -)` on test rings.** If a functor on rings
`Y` maps to the functor `Hom(B, -)` represented by a test ring `B` by a map `q` that is bijective
at every test ring, pull-back along `q` identifies `LC_Λ(B)` with `H⁰_Λ(Y)`. This is
`bijective_ext_mk₀_of_bijective` for `LC_Λ` and the restriction of `q` to test rings. -/
theorem bijective_cohomologyMap_mk₀_of_bijective {B : TestRingCat.{u}}
    (q : Y ⟶ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A.obj)) :
    Function.Bijective fun g : LocallyConstant (PrimeSpectrum B.obj) Λ ↦
      cohomologyMap.{t} Λ q 0 (Ext.mk₀
        (((corepresentableByUliftCoyoneda B).freeHomAddEquiv (locallyConstant Λ)).symm g)) :=
  bijective_ext_mk₀_of_bijective (locallyConstant Λ) (CommRingCat.isTestRing.ι.whiskerLeft q) hq

/-- **Maps between functors corepresented by test rings with connected spectra are
equivalences.** Let `T` and `T'` be functors on test rings corepresented by test rings `B` and
`B'` whose spectra are connected, for instance domains. Then every map `u : T' ⟶ T` is an
equivalence for `LC_Λ`: both cohomologies are `Λ` in degree `0` and vanish above. This applies to
a functor `T` with a map `T ⟶ Hom(B, -)` bijective at every test ring, which
`TauCeti.TestRingCat.corepresentableByOfBijective` turns into a corepresentation. -/
theorem isExtEquivFor_locallyConstant_of_connectedSpace
    {T T' : TestRingCat.{u} ⥤ Type (max w u)} {B B' : TestRingCat.{u}}
    [ConnectedSpace (PrimeSpectrum B.obj)] [ConnectedSpace (PrimeSpectrum B'.obj)]
    (e : T.CorepresentableBy B) (e' : T'.CorepresentableBy B') (u : T' ⟶ T) :
    IsExtEquivFor.{t} (locallyConstant Λ) (Functor.whiskerRight u AddCommGrpCat.free) := by
  have : ConnectedSpace (PrimeSpectrum (CommRingCat.isTestRing.ι.obj B)) :=
    ‹ConnectedSpace (PrimeSpectrum B.obj)›
  have : ConnectedSpace (PrimeSpectrum (CommRingCat.isTestRing.ι.obj B')) :=
    ‹ConnectedSpace (PrimeSpectrum B'.obj)›
  rw [e.isExtEquivFor_whiskerRight_free_iff e']
  exact CommRingCat.locallyConstantSpec_map_bijective _

/-- **Maps between functors isomorphic on test rings to `Hom(B, -)` and `Hom(B', -)`, for test
rings `B` and `B'` with connected spectra, are `Λ`-equivalences.** Let `X` and `X'` map to the
functors `Hom(B, -)` and `Hom(B', -)` represented by test rings `B` and `B'` with connected
spectra, for instance domains, by maps bijective at every test ring. Then every map `u : X' ⟶ X` is
a `Λ`-equivalence. For example, for a valuation ring `O` of an algebraically closed field `K`, the
map `Hom(K, -) ⟶ Hom(O, -)` induced by `O ⊆ K` is a `Λ`-equivalence. -/
theorem isCohomologyEquiv_of_connectedSpace {X X' : CommRingCat.{u} ⥤ Type (max w u)}
    {B B' : TestRingCat.{u}} [ConnectedSpace (PrimeSpectrum B.obj)]
    [ConnectedSpace (PrimeSpectrum B'.obj)] (q : X ⟶ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A.obj))
    (q' : X' ⟶ uliftCoyoneda.{w}.obj (op B'.obj))
    (hq' : ∀ A : TestRingCat.{u}, Function.Bijective (q'.app A.obj)) (u : X' ⟶ X) :
    IsCohomologyEquiv.{t} Λ u := by
  rw [isCohomologyEquiv_iff_isExtEquivFor]
  exact isExtEquivFor_locallyConstant_of_connectedSpace Λ
    (corepresentableByOfBijective (CommRingCat.isTestRing.ι.whiskerLeft q) hq)
    (corepresentableByOfBijective (CommRingCat.isTestRing.ι.whiskerLeft q') hq') _

/-- **Pull-back of degree-`0` classes along a map of test rings.** For a map of test rings
`φ : B ⟶ B'`, the pull-back `H⁰_Λ(Hom(B, -)) ⟶ H⁰_Λ(Hom(B', -))` along `Hom(B', -) ⟶ Hom(B, -)`
is, under the identifications of `H⁰_Λ(Hom(B, -))` and `H⁰_Λ(Hom(B', -))` with the locally constant
functions on `Spec B` and `Spec B'` (`CategoryTheory.Functor.CorepresentableBy.extZeroAddEquiv`),
the pull-back of locally constant functions along `Spec φ`. The coercion is taken with values in
`(CommRingCat.locallyConstantSpec Λ).obj B'.obj`, the `simp`-normal form of the value of `LC_Λ` at
`B'`, so that the left-hand side is in `simp`-normal form. -/
@[simp]
theorem extZeroAddEquiv_cohomologyMap_uliftCoyoneda_map {B B' : TestRingCat.{u}} (φ : B ⟶ B')
    (x : cohomology.{t} Λ (uliftCoyoneda.{w}.obj (op B.obj)) 0) :
    DFunLike.coe (F := cohomology.{t} Λ (uliftCoyoneda.{w}.obj (op B'.obj)) 0 ≃+
        (CommRingCat.locallyConstantSpec Λ).obj B'.obj)
      ((corepresentableByUliftCoyoneda B').extZeroAddEquiv (locallyConstant Λ))
      (cohomologyMap Λ (uliftCoyoneda.map φ.hom.op) 0 x) =
      (locallyConstant Λ).map φ
        ((corepresentableByUliftCoyoneda B).extZeroAddEquiv (locallyConstant Λ) x) := by
  rw [cohomologyMap_apply, (corepresentableByUliftCoyoneda B).extZeroAddEquiv_mk₀_whiskerRight_comp
    (corepresentableByUliftCoyoneda B')]
  -- It remains to see that the map of test rings classifying `Hom(B', -) ⟶ Hom(B, -)` is `φ`.
  congr 3
  rw [Equiv.symm_apply_eq]
  simp

section FilteredColimit

variable {J : Type*} [Category J] [IsFiltered J] {L : J ⥤ TestRingCat.{u}} {c : Cocone L}
  [PreservesColimit (L ⋙ CommRingCat.isTestRing.ι) (forget CommRingCat.{u})]

/-- **Continuity along filtered colimits of test rings, surjectivity.** Let `c` be a cocone over a
filtered diagram of test rings `A_j` that is a colimit `A` in `CommRingCat`, preserved by the
forgetful functor to types (which is automatic for a small diagram, `J : Type u` with
`[SmallCategory J]`). Then every class in `Hⁿ_Λ(Hom(A, -))` is pulled back from
`Hⁿ_Λ(Hom(A_j, -))` for some `j`. In degree `0` both sides are the locally constant functions on
the spectra, which commute with such colimits, and in positive degree both sides vanish. -/
theorem exists_cohomologyMap_eq_of_isColimit
    (hc : IsColimit (CommRingCat.isTestRing.ι.mapCocone c)) (n : ℕ)
    (x : cohomology.{t} Λ (uliftCoyoneda.{w}.obj (op c.pt.obj)) n) :
    ∃ (j : J) (y : cohomology.{t} Λ (uliftCoyoneda.{w}.obj (op (L.obj j).obj)) n),
      cohomologyMap Λ (uliftCoyoneda.map (c.ι.app j).hom.op) n y = x := by
  rcases n with _ | n
  · let E (B : TestRingCat.{u}) :=
      (corepresentableByUliftCoyoneda.{w} B).extZeroAddEquiv.{t} (locallyConstant Λ)
    obtain ⟨j, g, hg⟩ := PrimeSpectrum.locallyConstantFunctor_isColimit_exists_rep hc (E c.pt x)
    refine ⟨j, (E (L.obj j)).symm g, (E c.pt).injective ?_⟩
    rw [extZeroAddEquiv_cohomologyMap_uliftCoyoneda_map, AddEquiv.apply_symm_apply,
      locallyConstant_map_eq_locallyConstantFunctor_map]
    exact hg
  · obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
    have := subsingleton_cohomology_of_bijective.{t} Λ (B := c.pt) (𝟙 _)
      (fun _ ↦ Function.bijective_id) n
    exact ⟨j, 0, @Subsingleton.elim _ this _ _⟩

/-- **Continuity along filtered colimits of test rings, injectivity.** Let `c` be a cocone over a
filtered diagram of test rings `A_j` that is a colimit `A` in `CommRingCat`, preserved by the
forgetful functor to types (which is automatic for a small diagram, `J : Type u` with
`[SmallCategory J]`). A class in `Hⁿ_Λ(Hom(A_j, -))` whose pull-back to `Hⁿ_Λ(Hom(A, -))` vanishes
already vanishes in `Hⁿ_Λ(Hom(A_i, -))` for some `j ⟶ i`. With
`exists_cohomologyMap_eq_of_isColimit`, this says that `Hⁿ_Λ(Hom(A, -))` is the colimit of the
`Hⁿ_Λ(Hom(A_j, -))`. -/
theorem exists_cohomologyMap_eq_zero_of_isColimit
    (hc : IsColimit (CommRingCat.isTestRing.ι.mapCocone c)) {n : ℕ} {j : J}
    (y : cohomology.{t} Λ (uliftCoyoneda.{w}.obj (op (L.obj j).obj)) n)
    (hy : cohomologyMap Λ (uliftCoyoneda.map (c.ι.app j).hom.op) n y = 0) :
    ∃ (i : J) (f : j ⟶ i), cohomologyMap Λ (uliftCoyoneda.map (L.map f).hom.op) n y = 0 := by
  rcases n with _ | n
  · let E (B : TestRingCat.{u}) :=
      (corepresentableByUliftCoyoneda.{w} B).extZeroAddEquiv.{t} (locallyConstant Λ)
    have hg : (locallyConstant Λ).map (c.ι.app j) (E (L.obj j) y) =
        (locallyConstant Λ).map (c.ι.app j) 0 := by
      rw [← extZeroAddEquiv_cohomologyMap_uliftCoyoneda_map, hy, map_zero, map_zero]
    rw [locallyConstant_map_eq_locallyConstantFunctor_map,
      locallyConstant_map_eq_locallyConstantFunctor_map] at hg
    obtain ⟨i, f, hf⟩ :=
      PrimeSpectrum.locallyConstantFunctor_isColimit_exists_of_rep_eq hc _ _ hg
    refine ⟨i, f, (E (L.obj i)).injective ?_⟩
    rw [extZeroAddEquiv_cohomologyMap_uliftCoyoneda_map, map_zero,
      ← map_zero (ConcreteCategory.hom ((locallyConstant Λ).map (L.map f))),
      locallyConstant_map_eq_locallyConstantFunctor_map,
      locallyConstant_map_eq_locallyConstantFunctor_map]
    exact hf
  · have := subsingleton_cohomology_of_bijective.{t} Λ (B := L.obj j) (𝟙 _)
      (fun _ ↦ Function.bijective_id) n
    exact ⟨j, 𝟙 j, @Subsingleton.elim _ this _ _⟩

end FilteredColimit

/-- A map `u : X ⟶ Y` of functors on rings has *dense image* for `Λ` if the image of its
restriction to test rings is dense for `LC_Λ` (`CategoryTheory.Subfunctor.IsDenseFor`). -/
def HasDenseImage (u : X ⟶ Y) : Prop :=
  (Subfunctor.range (CommRingCat.isTestRing.ι.whiskerLeft u)).IsDenseFor.{t} (locallyConstant Λ)

/-- Unfolds `TauCeti.TestRingCat.HasDenseImage`. -/
lemma hasDenseImage_iff (u : X ⟶ Y) :
    HasDenseImage.{t} Λ u ↔
      (Subfunctor.range (CommRingCat.isTestRing.ι.whiskerLeft u)).IsDenseFor.{t}
        (locallyConstant Λ) :=
  Iff.rfl

/-- A map of functors on rings that is onto at every test ring has dense image: its image on test
rings is everything. -/
lemma HasDenseImage.of_surjective (u : X ⟶ Y)
    (hu : ∀ A : TestRingCat.{u}, Function.Surjective (u.app A.obj)) :
    HasDenseImage.{t} Λ u := by
  have : Epi (CommRingCat.isTestRing.ι.whiskerLeft u) :=
    (NatTrans.epi_iff_epi_app _).2 fun A ↦ (epi_iff_surjective _).2 (hu A)
  rw [hasDenseImage_iff, Subfunctor.range_eq_top]
  exact Subfunctor.isDenseFor_top _

end Cohomology

/-- `LC_Λ` has Zariski descent for the inclusion of test rings into rings: it has partitions
(`TauCeti.TestRingCat.hasPartitions_locallyConstant`), and in a test ring any two elements become
comparable for divisibility after splitting along an idempotent. The coefficients `Λ` live in a
universe containing `TestRingCat.{u}`, as the density calculus behind Zariski descent needs. -/
theorem hasZariskiDescent_locallyConstant (Λ : Type (max (u + 1) w)) [AddCommGroup Λ]
    [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max (u + 1) w})]
    [∀ X : TestRingCat.{u} ⥤ Type (max (u + 1) w),
      HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{max (u + 1) w})] :
    HasZariskiDescent.{t} CommRingCat.isTestRing.ι (locallyConstant.{max (u + 1) w, u} Λ) :=
  HasPartitions.hasZariskiDescent.{t, t', w, u, u, u + 1} (hasPartitions_locallyConstant Λ)
    (𝟙 _) (fun _ _ _ h ↦ by simpa using h) fun A a b ↦ by
      have : IsTestRing (CommRingCat.isTestRing.ι.obj A) :=
        (CommRingCat.isTestRing_iff _).1 A.property
      simpa using IsTestRing.exists_isIdempotentElem_dvd_mul a b

end TauCeti.TestRingCat
