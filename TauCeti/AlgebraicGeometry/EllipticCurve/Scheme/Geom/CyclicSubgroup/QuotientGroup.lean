/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Translation
public import TauCeti.CategoryTheory.Monoidal.Grp.TranslationQuotient
import TauCeti.CategoryTheory.EffectiveEpi.Over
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
private theorem isKernelPair_translation_over :
    let i : Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap :=
      Over.homMk I.subschemeι
    IsKernelPair p (fst _ _) (fst _ _ * (snd _ _ ≫ i)) := by
  let G := Over.mk E.structureMap
  let H := Over.mk (I.subschemeι ≫ E.structureMap)
  let i : H ⟶ G := Over.homMk I.subschemeι
  change IsKernelPair p (fst G H) (fst G H * (snd G H ≫ i))
  apply IsPullback.of_map_of_faithful (Over.forget S)
  change IsKernelPair p.left (pullback.fst _ _) (fst G H * (snd G H ≫ i)).left
  rw [E.hom_mul_left]
  simpa only [G, H, i, Over.fst_left, Over.snd_left, Over.comp_left, Over.homMk_left,
    Over.mk_hom, subschemeTranslation_eq] using hp

include hp in
/-- The fibre of a translation quotient over the image of the zero section is the given
closed subscheme of the elliptic curve. -/
theorem isPullback_subschemeι_quotient_zero :
    IsPullback I.subschemeι (I.subschemeι ≫ E.structureMap) p.left (E.zero ≫ p.left) := by
  let i : Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap :=
    Over.homMk I.subschemeι
  exact (isPullback_one_of_isKernelPair_translation i p
    (isKernelPair_translation_over p hp)).map (Over.forget S)

private theorem tensorHom_left_mem {X Y U V : Over S} (a : X ⟶ Y) (b : U ⟶ V)
    (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    (ha : P a.left) (hb : P b.left) : P (a ⊗ₘ b).left := by
  rw [Over.tensorHom_left]
  exact P.pullbackMap ha hb (Over.w a).symm (Over.w b).symm

private theorem fppf_tensorHom {X Y U V : Over S} (a : X ⟶ Y) (b : U ⟶ V)
    [Flat a.left] [Flat b.left] [Surjective a.left] [Surjective b.left]
    [LocallyOfFinitePresentation a.left] [LocallyOfFinitePresentation b.left] :
    Flat (a ⊗ₘ b).left ∧ Surjective (a ⊗ₘ b).left ∧ LocallyOfFinitePresentation (a ⊗ₘ b).left := by
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  exact ⟨tensorHom_left_mem a b @Flat inferInstance inferInstance,
    tensorHom_left_mem a b @Surjective inferInstance inferInstance,
    tensorHom_left_mem a b @LocallyOfFinitePresentation inferInstance inferInstance⟩

include hp in
/-- The fppf quotient of an elliptic curve by translations along a closed subscheme is a
commutative group scheme in which the projection is a homomorphism. -/
theorem exists_quotientGrpObj
    [Flat p.left] [Surjective p.left] [LocallyOfFinitePresentation p.left] :
    ∃ (_ : GrpObj Q), IsCommMonObj Q ∧ IsMonHom p := by
  obtain ⟨_, _, _⟩ := fppf_tensorHom p p
  obtain ⟨_, _, _⟩ := fppf_tensorHom (p ⊗ₘ p) p
  exact exists_commGrpObj_of_isKernelPair_translation _ p (isKernelPair_translation_over p hp)

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
