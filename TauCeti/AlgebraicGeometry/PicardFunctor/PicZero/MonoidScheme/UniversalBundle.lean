/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Representable.UniversalBundle

/-!
# The Picard bidual morphism from the swapped universal bundle

The universal bundle of a represented translation-invariant rigidified Picard functor carries a
second trivialization along the unit of the parameter scheme. This rigidifies the bundle with
the factors interchanged. The swapped family's Mumford class is trivial, so it defines a point
of the translation-invariant rigidified Picard functor of the parameter scheme.

For a monoid scheme `G`, when `P` represents its translation-invariant rigidified Picard
functor and `Q` represents the same functor for `P`, the swap map specializes to
`rigidifiedPicardZeroBidualMap : G ⟶ Q`. The theorem `eq_rigidifiedPicardZeroBidualMap_iff`
characterizes the map by identifying its pullback of the bidual universal bundle with the
swapped family as rigidified bundles.

See J. S. Milne, *Abelian Varieties*, I §8, Theorem 8.9, for the use of the switched Poincaré
bundle in biduality.
-/

public section

open CategoryTheory Limits MonoidalCategory MonObj Opposite TauCeti.GroupScheme

namespace CategoryTheory.Functor.RepresentableBy

open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {S : Scheme.{u}} {G P : Over S} [MonObj G]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)

local notation "Lₛ" => hP.universalRigidifiedLineBundleSwap (rigidifiedPicardZeroFunctorι G)
  hP.rigidifiedPicardZeroUniversalBundle hP.mk_rigidifiedPicardZeroUniversalBundle
local notation "hLₛ" => hP.mk_universalRigidifiedLineBundleSwap_mem (rigidifiedPicardZeroFunctorι G)
  hP.rigidifiedPicardZeroUniversalBundle hP.mk_rigidifiedPicardZeroUniversalBundle

variable {Q : Over S}
  (hQ : letI := CommGrpObj.ofRepresentableBy P _ hP
    (rigidifiedPicardZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Q)

/-- The bidual morphism to a representative of the translation-invariant rigidified Picard
functor of `P` classifies the swapped universal bundle on `G ×ₛ P`. -/
def rigidifiedPicardZeroBidualMap : G ⟶ Q :=
  hP.universalRigidifiedLineBundleSwapMap (rigidifiedPicardZeroFunctorι G)
    hP.rigidifiedPicardZeroUniversalBundle hP.mk_rigidifiedPicardZeroUniversalBundle hQ

/-- The bidual morphism corresponds to the swapped universal bundle in the representing
equivalence. -/
@[simp]
theorem homEquiv'_rigidifiedPicardZeroBidualMap :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    hQ.homEquiv' (hP.rigidifiedPicardZeroBidualMap hQ) = rigidifiedPicardZeroFunctor.mk P
      (RigidifiedLineBundleClass.mk Lₛ) hLₛ := by
  simpa only [rigidifiedPicardZeroBidualMap] using
    hP.homEquiv'_universalRigidifiedLineBundleSwapMap (rigidifiedPicardZeroFunctorι G)
      hP.rigidifiedPicardZeroUniversalBundle hP.mk_rigidifiedPicardZeroUniversalBundle hQ

/-- At any test point, the bidual map classifies the restriction of the swapped family. -/
@[simp]
theorem homEquiv'_comp_rigidifiedPicardZeroBidualMap {T : Over S} (a : T ⟶ G) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    hQ.homEquiv' (a ≫ hP.rigidifiedPicardZeroBidualMap hQ) =
      (rigidifiedPicardZeroFunctor P).map a.op (rigidifiedPicardZeroFunctor.mk P
        (RigidifiedLineBundleClass.mk Lₛ) hLₛ) := by
  simpa only [rigidifiedPicardZeroBidualMap] using
    hP.homEquiv'_comp_universalRigidifiedLineBundleSwapMap (rigidifiedPicardZeroFunctorι G)
      hP.rigidifiedPicardZeroUniversalBundle hP.mk_rigidifiedPicardZeroUniversalBundle hQ a

/-- Pulling the bidual universal family back along the bidual morphism recovers the swapped
universal family with its rigidification preserved. -/
theorem nonempty_rigidifiedIso_pullback_rigidifiedPicardZeroBidualMap :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    Nonempty (RigidifiedIso (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap P.hom η[P].left _
        (hP.rigidifiedPicardZeroBidualMap hQ)) hQ.rigidifiedPicardZeroUniversalBundle)
      Lₛ) := by
  simpa only [rigidifiedPicardZeroBidualMap] using
    hP.nonempty_rigidifiedIso_pullback_universalRigidifiedLineBundleSwapMap
      (rigidifiedPicardZeroFunctorι G) hP.rigidifiedPicardZeroUniversalBundle
      hP.mk_rigidifiedPicardZeroUniversalBundle hQ

/-- A map into the bidual representative is the bidual morphism exactly when pulling back
its universal family gives the switched family as a rigidified line bundle. -/
theorem eq_rigidifiedPicardZeroBidualMap_iff (d : G ⟶ Q) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    d = hP.rigidifiedPicardZeroBidualMap hQ ↔
      Nonempty (RigidifiedIso (RigidifiedLineBundle.pullback
        (baseChangeSection_comp_baseChangeMap P.hom η[P].left _ d)
        hQ.rigidifiedPicardZeroUniversalBundle) Lₛ) := by
  simpa only [rigidifiedPicardZeroBidualMap] using
    hP.eq_universalRigidifiedLineBundleSwapMap_iff (rigidifiedPicardZeroFunctorι G)
      hP.rigidifiedPicardZeroUniversalBundle hP.mk_rigidifiedPicardZeroUniversalBundle hQ d

end

end CategoryTheory.Functor.RepresentableBy
