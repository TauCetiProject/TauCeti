/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Translation.Basic
public import TauCeti.CategoryTheory.Monoidal.Grp.TranslationQuotient
import TauCeti.CategoryTheory.EffectiveEpi.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# The group structure on a quotient of an elliptic curve

An fppf quotient of an elliptic curve by translations along a closed subscheme is a commutative
group scheme. The quotient projection is a homomorphism and its scheme-theoretic kernel is the
closed subscheme.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData}
  {Q : Over S} (p : Over.mk E.structureMap ⟶ Q)
  (hp : IsKernelPair p.left (pullback.fst _ (I.subschemeι ≫ E.structureMap))
    (E.subschemeTranslation I))

include hp in
/-- The kernel pair of the projection over `S` is translation along the closed subscheme. -/
private theorem isKernelPair_translation_over :
    IsKernelPair p (fst _ _) (translationAlong (Over.homMk I.subschemeι :
      Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap)) := by
  apply IsPullback.of_map_of_faithful (Over.forget S)
  simpa only [Over.forget_map, Over.fst_left, Over.mk_hom, subschemeTranslation_def] using hp

include hp in
/-- The fibre of a translation quotient over the image of the zero section is the given
closed subscheme of the elliptic curve. -/
theorem isPullback_subschemeι_quotient_zero :
    IsPullback I.subschemeι (I.subschemeι ≫ E.structureMap) p.left (E.zero ≫ p.left) :=
  (isPullback_one_of_isKernelPair_translation _ p (isKernelPair_translation_over p hp)).map
    (Over.forget S)

include hp in
/-- The fppf quotient of an elliptic curve by translations along a closed subscheme is a
commutative group scheme in which the projection is a homomorphism. -/
theorem exists_quotientGrpObj
    [Flat p.left] [Surjective p.left] [LocallyOfFinitePresentation p.left] :
    ∃ (_ : GrpObj Q), IsCommMonObj Q ∧ IsMonHom p := by
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  -- the square and the cube of `p` are fppf covers, hence effective epimorphisms
  have : Flat (p ⊗ₘ p).left := MorphismProperty.tensorHom_left _ inferInstance inferInstance
  have : Surjective (p ⊗ₘ p).left := MorphismProperty.tensorHom_left _ inferInstance inferInstance
  have : LocallyOfFinitePresentation (p ⊗ₘ p).left :=
    MorphismProperty.tensorHom_left _ inferInstance inferInstance
  have : Flat ((p ⊗ₘ p) ⊗ₘ p).left :=
    MorphismProperty.tensorHom_left _ inferInstance inferInstance
  have : Surjective ((p ⊗ₘ p) ⊗ₘ p).left :=
    MorphismProperty.tensorHom_left _ inferInstance inferInstance
  have : LocallyOfFinitePresentation ((p ⊗ₘ p) ⊗ₘ p).left :=
    MorphismProperty.tensorHom_left _ inferInstance inferInstance
  exact exists_commGrpObj_of_isKernelPair_translation _ p (isKernelPair_translation_over p hp)

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
