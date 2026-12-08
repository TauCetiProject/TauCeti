/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Monic
public import TauCeti.Algebra.Category.Ring.LocallyConstant
public import TauCeti.Algebra.Category.Ring.TestRing
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ZariskiDescent

import Mathlib.RingTheory.AdjoinRoot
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
a product `B₁ × B₂` identify `LC_Λ(A)` with `LC_Λ(B₁) × LC_Λ(B₂)`.

The functor `Hom(B, -)` represented by a test ring `B`, restricted to test rings, is corepresented
by `B` itself, so its free abelian functor is projective: test rings have no higher cohomology,
and in degree `0` the additive Yoneda lemma gives `H⁰_Λ(Hom(B, -)) = LC_Λ(B)`. When `B` and `B'`
have connected spectra, for instance when they are domains, both groups are `Λ` and every map
`Hom(B', -) ⟶ Hom(B, -)` is a `Λ`-equivalence.

## Main definitions

* `TauCeti.TestRingCat.locallyConstant Λ`: the coefficient functor `LC_Λ` on test rings.
* `TauCeti.TestRingCat.cohomology Λ Y n`: the cohomology `Hⁿ_Λ(Y)` of a functor on rings, and
  `TauCeti.TestRingCat.cohomologyMap Λ u n` the pull-back along `u : X ⟶ Y`.
* `TauCeti.TestRingCat.IsCohomologyEquiv Λ u`: `u` is a `Λ`-equivalence.
* `TauCeti.TestRingCat.HasDenseImage Λ u`: `u` has dense image for `Λ`.

## Main results

* `TauCeti.TestRingCat.hasPartitions_locallyConstant`: `LC_Λ` has partitions for the inclusion of
  test rings into rings.
* `TauCeti.TestRingCat.isCohomologyEquiv_of_bijective`: a map bijective at every test ring is a
  `Λ`-equivalence.
* `TauCeti.TestRingCat.subsingleton_ext_of_bijective` and
  `TauCeti.TestRingCat.bijective_ext_mk₀_of_bijective`: if a functor `T` on test rings maps to
  `Hom(B, -)|_Test` for a test ring `B` by a map bijective at every test ring, then
  `Extⁿ(ℤ[T], LC_Λ) = 0` for `n > 0`, and pull-back identifies `LC_Λ(B)` with
  `Ext⁰(ℤ[T], LC_Λ)`; for a functor `Y` on rings over `Hom(B, -)` these are
  `TauCeti.TestRingCat.subsingleton_cohomology_of_bijective` and
  `TauCeti.TestRingCat.bijective_cohomologyMap_mk₀_of_bijective`.
* `TauCeti.TestRingCat.isExtEquivFor_locallyConstant_of_connectedSpace` and
  `TauCeti.TestRingCat.isCohomologyEquiv_of_connectedSpace`: maps between such functors over test
  rings with connected spectra are equivalences for `LC_Λ`.
* `TauCeti.TestRingCat.hasDenseImage_adjoinRoot`: adjoining a root of a monic polynomial of
  positive degree is onto at every test ring, so it has dense image.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, files
  `src/Lib/Cohomology/Etale/Basic.lean` (declarations `New.Variety.locConstCoeff`,
  `New.Variety.TestCohomology.map`, `New.Variety.IsTestCohomEquiv`,
  `New.Variety.HasCohomDenseImage`), `src/Lib/Cohomology/Etale/DenseSubfunctors.lean`
  (`New.Variety.hasPartitions_locConstCoeff`) and `src/Lib/Cohomology/Etale/FilteredLimits.lean`
  (`New.Variety.IsAcyclicOver.of_bijective`, `New.Variety.bijective_const_of_isDomain`,
  `New.Variety.IsAcyclicOver.isCohomEquiv`); Apache 2.0, Copyright 2026 Anthropic, PBC. The
  definitions and statements are adapted from these declarations.
-/

public section

open CategoryTheory Abelian Opposite Polynomial

universe t w u

namespace TauCeti.TestRingCat

variable (Λ : Type w) [AddCommGroup Λ]

/-- The coefficient functor `LC_Λ` on test rings: a test ring `A` goes to the group of locally
constant functions `Spec A → Λ`, and a map of test rings acts by pulling back along the induced
map of spectra. -/
abbrev locallyConstant : TestRingCat.{u} ⥤ AddCommGrpCat.{max u w} :=
  CommRingCat.isTestRing.ι ⋙ CommRingCat.locallyConstantSpec Λ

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
ring map. -/
lemma corepresentableByUliftCoyoneda_homEquiv (B : TestRingCat.{u}) {C : TestRingCat.{u}}
    (f : B ⟶ C) :
    (corepresentableByUliftCoyoneda.{w} B).homEquiv f = ULift.up f.hom := by
  rw [corepresentableByUliftCoyoneda, Functor.CorepresentableBy.whiskerLeft_homEquiv]
  -- The corepresentation of `Hom(B, -)` by `B` itself classifies a ring map by itself.
  rfl

/-- The functor `Hom(B, -)` on rings represented by a test ring `B`, restricted to test rings, is
corepresentable. -/
instance (B : TestRingCat.{u}) :
    (CommRingCat.isTestRing.ι ⋙ uliftCoyoneda.{w}.obj (op B.obj)).IsCorepresentable :=
  (corepresentableByUliftCoyoneda B).isCorepresentable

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
  have (A : TestRingCat.{u}) : IsIso ((CommRingCat.isTestRing.ι.whiskerLeft u).app A) :=
    (isIso_iff_bijective _).2 (hu A)
  have := NatIso.isIso_of_isIso_app (CommRingCat.isTestRing.ι.whiskerLeft u)
  rw [isCohomologyEquiv_iff_isExtEquivFor]
  exact isExtEquivFor_of_isIso _

/-- **Test rings have no higher cohomology.** If a functor on test rings `T` maps to the functor
`Hom(B, -)|_Test` represented by a test ring `B` by a map `q` that is bijective at every test ring,
then `Extⁿ(ℤ[T], LC_Λ) = 0` for `n > 0`: `T` is corepresented by `B`, so its free abelian functor
is projective. -/
theorem subsingleton_ext_of_bijective {T : TestRingCat.{u} ⥤ Type (max w u)} {B : TestRingCat.{u}}
    (q : T ⟶ CommRingCat.isTestRing.ι ⋙ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A)) (n : ℕ) :
    Subsingleton (Ext.{t} (T ⋙ AddCommGrpCat.free) (locallyConstant Λ) (n + 1)) := by
  have (A : TestRingCat.{u}) : IsIso (q.app A) := (isIso_iff_bijective _).2 (hq A)
  have := NatIso.isIso_of_isIso_app q
  have : T.IsCorepresentable :=
    ((corepresentableByUliftCoyoneda B).ofIso (asIso q).symm).isCorepresentable
  exact ⟨fun x y ↦ (Ext.eq_zero_of_projective x).trans (Ext.eq_zero_of_projective y).symm⟩

/-- **Test rings in degree `0`.** If a functor on test rings `T` maps to the functor
`Hom(B, -)|_Test` represented by a test ring `B` by a map `q` that is bijective at every test ring,
pull-back along `q` identifies `LC_Λ(B)` with `Ext⁰(ℤ[T], LC_Λ)`: a locally constant function `g`
on `Spec B` goes to the pull-back of the class of the morphism `ℤ[Hom(B, -)|_Test] ⟶ LC_Λ`
corresponding to `g` under the additive Yoneda lemma. -/
theorem bijective_ext_mk₀_of_bijective {T : TestRingCat.{u} ⥤ Type (max w u)}
    {B : TestRingCat.{u}} (q : T ⟶ CommRingCat.isTestRing.ι ⋙ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A)) :
    Function.Bijective fun g : LocallyConstant (PrimeSpectrum B.obj) Λ ↦
      (Ext.mk₀ (Functor.whiskerRight q AddCommGrpCat.free)).comp (Ext.mk₀.{t}
        (((corepresentableByUliftCoyoneda B).freeHomAddEquiv (locallyConstant Λ)).symm g))
        (zero_add 0) := by
  have (A : TestRingCat.{u}) : IsIso (q.app A) := (isIso_iff_bijective _).2 (hq A)
  have := NatIso.isIso_of_isIso_app q
  exact ((isExtEquivFor_of_isIso.{t} (F := locallyConstant Λ) (Functor.whiskerRight q _)).bijective
    0).comp
    ((Ext.mk₀_bijective _ _).comp (AddEquiv.bijective _))

/-- **Functors over test rings have no higher cohomology.** If a functor on rings `Y` maps to the
functor `Hom(B, -)` represented by a test ring `B` by a map `q` that is bijective at every test
ring, then `Hⁿ_Λ(Y) = 0` for `n > 0`. This is `subsingleton_ext_of_bijective` for the restriction
of `q` to test rings. -/
theorem subsingleton_cohomology_of_bijective {B : TestRingCat.{u}}
    (q : Y ⟶ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A.obj)) (n : ℕ) :
    Subsingleton (cohomology.{t} Λ Y (n + 1)) :=
  subsingleton_ext_of_bijective Λ (CommRingCat.isTestRing.ι.whiskerLeft q) hq n

/-- **Functors over test rings in degree `0`.** If a functor on rings `Y` maps to the functor
`Hom(B, -)` represented by a test ring `B` by a map `q` that is bijective at every test ring,
pull-back along `q` identifies `LC_Λ(B)` with `H⁰_Λ(Y)`. This is `bijective_ext_mk₀_of_bijective`
for the restriction of `q` to test rings. -/
theorem bijective_cohomologyMap_mk₀_of_bijective {B : TestRingCat.{u}}
    (q : Y ⟶ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A.obj)) :
    Function.Bijective fun g : LocallyConstant (PrimeSpectrum B.obj) Λ ↦
      cohomologyMap.{t} Λ q 0 (Ext.mk₀
        (((corepresentableByUliftCoyoneda B).freeHomAddEquiv (locallyConstant Λ)).symm g)) :=
  bijective_ext_mk₀_of_bijective Λ (CommRingCat.isTestRing.ι.whiskerLeft q) hq

/-- **Maps between test rings with connected spectra are equivalences.** Let `T` and `T'` be
functors on test rings corepresented by test rings `B` and `B'` whose spectra are connected, for
instance domains. Then every map `u : T' ⟶ T` is an equivalence for `LC_Λ`: both cohomologies are
`Λ` in degree `0` and vanish above. This applies to a functor `T` with a map `T ⟶ Hom(B, -)`
bijective at every test ring, which `CategoryTheory.Functor.CorepresentableBy.equivUliftCoyonedaIso`
turns into a corepresentation. -/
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

/-- **Maps between test rings with connected spectra are `Λ`-equivalences.** Let `X` and `X'` map
to the functors `Hom(B, -)` and `Hom(B', -)` represented by test rings `B` and `B'` with connected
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
  have (A : TestRingCat.{u}) : IsIso ((CommRingCat.isTestRing.ι.whiskerLeft q).app A) :=
    (isIso_iff_bijective _).2 (hq A)
  have (A : TestRingCat.{u}) : IsIso ((CommRingCat.isTestRing.ι.whiskerLeft q').app A) :=
    (isIso_iff_bijective _).2 (hq' A)
  have := NatIso.isIso_of_isIso_app (CommRingCat.isTestRing.ι.whiskerLeft q)
  have := NatIso.isIso_of_isIso_app (CommRingCat.isTestRing.ι.whiskerLeft q')
  rw [isCohomologyEquiv_iff_isExtEquivFor]
  exact isExtEquivFor_locallyConstant_of_connectedSpace Λ
    ((corepresentableByUliftCoyoneda B).ofIso (asIso (CommRingCat.isTestRing.ι.whiskerLeft q)).symm)
    ((corepresentableByUliftCoyoneda B').ofIso
      (asIso (CommRingCat.isTestRing.ι.whiskerLeft q')).symm) _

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
  have htop : Subfunctor.range (CommRingCat.isTestRing.ι.whiskerLeft u) = ⊤ :=
    top_le_iff.1 fun A y _ ↦ hu A y
  rw [hasDenseImage_iff, htop]
  exact Subfunctor.isDenseFor_top _

/-- Adjoining a root of a monic polynomial `p` of positive degree over a ring `A` gives a map
`Hom(A[X] ⧸ (p), -) ⟶ Hom(A, -)` with dense image: it is onto at every test ring, where the image
of `p` has a root. It need not be onto at other rings: for `p = X ^ 2 + 1` over `ℤ` there is no
ring map `ℤ[X] ⧸ (p) ⟶ ℤ`. -/
theorem hasDenseImage_adjoinRoot {A : CommRingCat.{u}} {p : A[X]} (hp : p.Monic)
    (hdeg : 0 < p.natDegree) :
    HasDenseImage.{t} Λ
      (uliftCoyoneda.{w}.map (CommRingCat.ofHom (algebraMap A (AdjoinRoot p))).op) := by
  refine HasDenseImage.of_surjective Λ _ fun C ⟨g⟩ ↦ ?_
  -- The image of `p` in the test ring `C` has a root `r`, and `A[X] ⧸ (p) ⟶ C`, `X ↦ r`, lifts `g`.
  obtain ⟨r, hr⟩ : ∃ r : C.obj, (p.map g.hom).IsRoot r := by
    cases subsingleton_or_nontrivial C.obj
    · exact ⟨0, Subsingleton.elim _ _⟩
    · exact IsAbsolutelyIntegrallyClosed.exists_root (p.map g.hom) (hp.map _)
        ((hp.natDegree_map g.hom).symm ▸ hdeg)
  have hr : p.eval₂ g.hom r = 0 := by rwa [← eval_map]
  exact ⟨⟨CommRingCat.ofHom (AdjoinRoot.lift g.hom r hr)⟩,
    ULift.ext (CommRingCat.hom_ext (RingHom.ext fun x ↦ AdjoinRoot.lift_of (h := hr)))⟩

end Cohomology

end TauCeti.TestRingCat
