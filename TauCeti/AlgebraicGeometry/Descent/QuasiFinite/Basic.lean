/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Fpqc
public import TauCeti.AlgebraicGeometry.Descent.LocallyQuasiFinite
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
public import TauCeti.AlgebraicGeometry.Descent.QuasiAffine
public import TauCeti.AlgebraicGeometry.Descent.Saturation
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum.KernelPair

/-!
# Descent of separated locally quasi-finite morphisms

Let `p : S' ⟶ S` be a surjective, flat and universally open morphism of schemes, for instance a
surjective flat morphism locally of finite presentation. This file shows that every
descent datum relative to `p` on a scheme `X` over `S'` which is separated, locally of finite type
and locally quasi-finite is effective, and that the descended scheme has the same properties over
`S` (`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_locallyQuasiFinite`). Neither `p` nor
`X ⟶ S'` is assumed quasi-compact. The Stacks Project includes local finite type in the definition
of a locally quasi-finite morphism; Mathlib's `LocallyQuasiFinite` does not.

Suppose first that `S` and `S'` are affine. Saturating the affine opens of `X` gives a cover of `X`
by stable quasi-compact opens. By Zariski's main theorem each of them is quasi-affine, so the
restriction of the datum to it is effective by quasi-affine descent
(`TauCeti.DescentDatum.exists_isQuasiAffine_baseChange_hom_isIso_saturation`). The descended schemes
glue (`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_iSup_eq_top`). A general `p` reduces to
this case by `TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_forall_isAffine`, and the
properties of `X ⟶ S'` descend.

The conjunction of the three properties of `X ⟶ S'` satisfies fppf descent
(`descendsAlong_locallyOfFiniteType_inf_locallyQuasiFinite_inf_isSeparated`, in the namespace
`TauCeti.AlgebraicGeometry`).

## Main results

* `TauCeti.DescentDatum.exists_isQuasiAffine_baseChange_hom_isIso_restrict`: over affine schemes,
  the restriction of the descent datum to a quasi-compact stable open is effective.
* `TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_locallyQuasiFinite`: **effective descent
  for separated locally quasi-finite morphisms**.
* `descendsAlong_locallyOfFiniteType_inf_locallyQuasiFinite_inf_isSeparated`, in the namespace
  `TauCeti.AlgebraicGeometry`: being locally of finite type, locally quasi-finite and separated
  satisfies fppf descent.

## References

* [Stacks Project, Lemma 37.57.1](https://stacks.math.columbia.edu/tag/02W8)
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace TauCeti.DescentDatum

universe u

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} (D : DescentDatum p X)

/-- The restriction of a descent datum on a scheme that is separated, locally of finite type and
locally quasi-finite over the cover to any quasi-compact stable open is effective, with
quasi-affine descended scheme, when the cover is a faithfully flat morphism of affine schemes. -/
theorem exists_isQuasiAffine_baseChange_hom_isIso_restrict [IsAffine S] [IsAffine S']
    [Flat p] [Surjective p] [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [LocallyQuasiFinite X.hom] (U : X.left.Opens) (hU : D.IsStable U)
    (hc : IsCompact (U : Set X.left)) :
    ∃ X₀ : Over S, X₀.left.IsQuasiAffine ∧
      ∃ f : Hom (baseChange p X₀) (D.restrict U hU), IsIso f.hom := by
  have : CompactSpace U.toScheme := isCompact_univ_iff.mp <| by
    rwa [U.ι.isOpenEmbedding.isEmbedding.isCompact_iff, Set.image_univ, Scheme.Opens.range_ι]
  have : (Over.mk (U.ι ≫ X.hom)).left.IsQuasiAffine :=
    Scheme.IsQuasiAffine.of_locallyQuasiFinite (X := U.toScheme) (U.ι ≫ X.hom)
  exact (D.restrict U hU).exists_isQuasiAffine_baseChange_hom_isIso

/-- The restriction of a descent datum on a scheme that is separated, locally of finite type and
locally quasi-finite over the cover to the saturation of an affine open descends to a quasi-affine
scheme, when the cover is a faithfully flat, universally open morphism of affine schemes. The
saturations cover the scheme by `iSup_saturation_affineOpens_eq_top`. -/
theorem exists_isQuasiAffine_baseChange_hom_isIso_saturation [IsAffine S] [IsAffine S']
    [Flat p] [Surjective p] [UniversallyOpen p] [IsSeparated X.hom]
    [LocallyOfFiniteType X.hom] [LocallyQuasiFinite X.hom] (U : X.left.affineOpens) :
    ∃ X₀ : Over S, X₀.left.IsQuasiAffine ∧
      ∃ f : Hom (baseChange p X₀) (D.restrict (D.saturation D.isOpenMap_act U.val)
        (isStable_saturation D.isOpenMap_act U.val)), IsIso f.hom :=
  D.exists_isQuasiAffine_baseChange_hom_isIso_restrict (D.saturation D.isOpenMap_act U.val)
    (isStable_saturation D.isOpenMap_act U.val)
    (isCompact_saturation D.isOpenMap_act U.val U.property.isCompact)

/-- Effective descent of separated locally quasi-finite morphisms along a surjective, flat,
universally open morphism of affine schemes. -/
private theorem exists_baseChange_hom_isIso_of_locallyQuasiFinite_of_isAffine [IsAffine S]
    [IsAffine S'] [Flat p] [Surjective p] [UniversallyOpen p] [IsSeparated X.hom]
    [LocallyOfFiniteType X.hom] [LocallyQuasiFinite X.hom] :
    ∃ (X₀ : Over S) (f : Hom (baseChange p X₀) D), IsIso f.hom :=
  exists_baseChange_hom_isIso_of_iSup_eq_top _ (iSup_saturation_affineOpens_eq_top D.isOpenMap_act)
    (fun U ↦ isStable_saturation D.isOpenMap_act U.val) fun U ↦
      have ⟨X₀, _, f, hf⟩ := D.exists_isQuasiAffine_baseChange_hom_isIso_saturation U
      ⟨X₀, f, hf⟩

/-- **Effective descent for separated locally quasi-finite morphisms**
(Stacks, Lemma 37.57.1 (02W8)). Let `p : S' ⟶ S` be surjective, flat and universally open, for
instance surjective, flat and locally of finite presentation. Every descent datum relative to `p` on
a scheme separated, locally of finite type and locally quasi-finite over `S'` is isomorphic to the
canonical descent datum on the base change of a scheme over `S` with the same properties. -/
theorem exists_baseChange_hom_isIso_of_locallyQuasiFinite [Flat p] [Surjective p]
    [UniversallyOpen p] [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [LocallyQuasiFinite X.hom] :
    ∃ X₀ : Over S, IsSeparated X₀.hom ∧ LocallyOfFiniteType X₀.hom ∧ LocallyQuasiFinite X₀.hom ∧
      ∃ f : Hom (baseChange p X₀) D, IsIso f.hom := by
  obtain ⟨X₀, f, hf⟩ := D.exists_baseChange_hom_isIso_of_forall_isAffine
    (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated) @UniversallyOpen
    (fun _ _ g _ ↦ inferInstanceAs (UniversallyOpen g))
    (fun _ _ _ _ p _ _ X D _ ⟨⟨_, _⟩, _⟩ ↦
      D.exists_baseChange_hom_isIso_of_locallyQuasiFinite_of_isAffine) ‹_› ⟨⟨‹_›, ‹_›⟩, ‹_›⟩
  -- Instance search does not apply Mathlib's locality of `LocallyOfFiniteType`.
  have : IsZariskiLocalAtTarget @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFiniteType
  exact ⟨X₀, f.mem_of_descendsAlong (P := @IsSeparated) ‹_›,
    f.mem_of_descendsAlong (P := @LocallyOfFiniteType) ‹_›,
    .of_isPullback_of_surjective f.isPullback_hom, f, hf⟩

end TauCeti.DescentDatum

namespace TauCeti.AlgebraicGeometry

universe u

/-- Being locally of finite type, locally quasi-finite and separated satisfies fppf descent. -/
instance descendsAlong_locallyOfFiniteType_inf_locallyQuasiFinite_inf_isSeparated :
    MorphismProperty.DescendsAlong
      (@LocallyOfFiniteType.{u} ⊓ @LocallyQuasiFinite ⊓ @IsSeparated)
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
  have : MorphismProperty.DescendsAlong @LocallyQuasiFinite.{u}
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    .of_le (Q := @Surjective) (inf_le_left.trans inf_le_left)
  have : MorphismProperty.DescendsAlong (@LocallyOfFiniteType.{u} ⊓ @LocallyQuasiFinite)
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    .inf (P := @LocallyOfFiniteType) (W := @LocallyQuasiFinite)
  have : MorphismProperty.DescendsAlong
      (@LocallyOfFiniteType.{u} ⊓ @LocallyQuasiFinite ⊓ @IsSeparated)
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    .inf (P := @LocallyOfFiniteType ⊓ @LocallyQuasiFinite) (W := @IsSeparated)
  exact MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation _

end TauCeti.AlgebraicGeometry
