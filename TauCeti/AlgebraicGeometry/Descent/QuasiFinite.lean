/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasiAffine
public import TauCeti.AlgebraicGeometry.Descent.Saturation
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Stable affine-open saturations of separated locally quasi-finite descent data

Over affine bases, a separated locally quasi-finite descent datum has a stable cover with
effective restrictions. Over a universally open, quasi-compact change of base,
saturating affine opens gives stable quasi-compact opens.
Zariski's main theorem then makes each saturation quasi-affine over the affine covering scheme,
so quasi-affine descent applies. This is the local step of [Stacks, Lemma 37.57.1](https://stacks.math.columbia.edu/tag/02W8).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace TauCeti.DescentDatum

universe u

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} (D : DescentDatum p X)

/-- The restriction of a separated locally quasi-finite descent datum to any quasi-compact stable
open is effective over an affine faithfully flat cover of an affine scheme. -/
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

/-- The restriction of a separated locally quasi-finite descent datum to the saturation of an
affine open descends to a quasi-affine scheme. The saturations cover the scheme by
`iSup_saturation_affineOpens_eq_top`. -/
theorem exists_isQuasiAffine_baseChange_hom_isIso_saturation [IsAffine S] [IsAffine S']
    [Flat p] [Surjective p] [UniversallyOpen p] [IsSeparated X.hom]
    [LocallyOfFiniteType X.hom] [LocallyQuasiFinite X.hom] (U : X.left.affineOpens) :
    ∃ X₀ : Over S, X₀.left.IsQuasiAffine ∧
      ∃ f : Hom (baseChange p X₀) (D.restrict (D.saturation U.val)
        (D.isStable_saturation U.val)), IsIso f.hom :=
  D.exists_isQuasiAffine_baseChange_hom_isIso_restrict (D.saturation U.val)
    (D.isStable_saturation U.val) (D.isCompact_saturation U.val U.property.isCompact)

end TauCeti.DescentDatum
