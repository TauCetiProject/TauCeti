/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.SourceTopology

import Mathlib.CategoryTheory.Sites.CoverPreserving
import TauCeti.CategoryTheory.Sites.Hypercover.Zero

/-!
# Base change of covers on the affine-source étale site

Affine base change is continuous and preserves pullbacks on affine-source étale
objects, so it preserves covering sieves and 1-hypercovers. A base-changed affine-source family
covers exactly when its inclusion in the whole small étale site covers.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

universe w u

/-- Base change along an affine morphism preserves covering sieves on affine sources. -/
theorem Hom.coverPreserving_affineEtaleSourceBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] :
    CoverPreserving Y.affineEtaleSourceTopology X.affineEtaleSourceTopology
      f.affineEtaleSourceBaseChange :=
  CoverPreserving.of_isContinuous _ _ _

/-- Affine-source base change preserves étale 1-hypercovers. -/
instance Hom.preservesOneHypercovers_affineEtaleSourceBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] :
    f.affineEtaleSourceBaseChange.PreservesOneHypercovers.{w} Y.affineEtaleSourceTopology
      X.affineEtaleSourceTopology :=
  Functor.PreservesOneHypercovers.of_coverPreserving f.coverPreserving_affineEtaleSourceBaseChange

end AlgebraicGeometry.Scheme

open AlgebraicGeometry CategoryTheory.Bicategory Opposite

namespace TauCeti.AlgebraicGeometry.Scheme

universe u

/-- A base-changed affine-source family covers exactly when the corresponding base-changed
family in the whole small étale site covers. -/
theorem ofArrows_affineEtale_map_mem_iff {X Y : AffineScheme.{u}} (f : X ⟶ Y)
    {V : Y.obj.AffineEtaleSource} {ι : Type*} {W : ι → Y.obj.AffineEtaleSource}
    (g : ∀ l, W l ⟶ V) :
    Sieve.ofArrows _ (fun l ↦ (affineEtalePseudofunctor.map f.op.toLoc).toFunctor.map (g l)) ∈
      X.obj.affineEtaleSourceTopology
        ((affineEtalePseudofunctor.map f.op.toLoc).toFunctor.obj V) ↔
    Sieve.ofArrows _ (fun l ↦ (AffineScheme.forgetToScheme.map f).smallEtaleBaseChange.map
        (Y.obj.affineEtaleSource.ι.map (g l))) ∈
      X.obj.smallEtaleTopology
        ((AffineScheme.forgetToScheme.map f).smallEtaleBaseChange.obj
          (Y.obj.affineEtaleSource.ι.obj V)) := by
  let Q := (affineEtalePseudofunctor.map f.op.toLoc).toFunctor
  let ιX := X.obj.affineEtaleSource.ι
  have hpush :
      Sieve.ofArrows _ (fun l ↦ Q.map (g l)) ∈ X.obj.affineEtaleSourceTopology (Q.obj V) ↔
      (Sieve.ofArrows _ (fun l ↦ Q.map (g l))).functorPushforward ιX ∈
        X.obj.smallEtaleTopology (ιX.obj (Q.obj V)) :=
    (ιX.functorPushforward_mem_iff _ _).symm
  have hfamily :
      (Sieve.ofArrows (fun l ↦ Q.obj (W l)) (fun l ↦ Q.map (g l))).functorPushforward ιX =
        Sieve.ofArrows (fun l ↦ ιX.obj (Q.obj (W l))) (fun l ↦ ιX.map (Q.map (g l))) :=
    Sieve.functorPushforward_ofArrows ιX (fun l ↦ Q.map (g l))
  rw [hfamily] at hpush
  refine hpush.trans ?_
  let e := Cat.Hom.toNatIso (affineEtalePseudofunctorInclusion.naturality f.op.toLoc)
  constructor
  · exact GrothendieckTopology.ofArrows_cover_of_iso_family _ _ _ (e.symm.app V)
      (fun l ↦ e.symm.app (W l)) (fun l ↦ e.inv.naturality (g l))
  · exact GrothendieckTopology.ofArrows_cover_of_iso_family _ _ _ (e.app V) (fun l ↦ e.app (W l))
      (fun l ↦ (e.hom.naturality (g l)))

end TauCeti.AlgebraicGeometry.Scheme
