/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.SourceTopology

import Mathlib.CategoryTheory.Sites.CoverPreserving
import TauCeti.CategoryTheory.Sites.Grothendieck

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

/-- A base-changed affine-source family covers exactly when the corresponding base-changed
family in the whole small étale site covers. -/
theorem Hom.ofArrows_affineEtaleSourceBaseChange_map_mem_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] {V : Y.AffineEtaleSource} {ι : Type*} {W : ι → Y.AffineEtaleSource}
    (g : ∀ l, W l ⟶ V) :
    Sieve.ofArrows _ (fun l ↦ f.affineEtaleSourceBaseChange.map (g l)) ∈
      X.affineEtaleSourceTopology (f.affineEtaleSourceBaseChange.obj V) ↔
    Sieve.ofArrows _ (fun l ↦ f.smallEtaleBaseChange.map (Y.affineEtaleSource.ι.map (g l))) ∈
      X.smallEtaleTopology (f.smallEtaleBaseChange.obj (Y.affineEtaleSource.ι.obj V)) := by
  let B := f.affineEtaleSourceBaseChange
  let ιX := X.affineEtaleSource.ι
  have hfamily :
      (Sieve.ofArrows (fun l ↦ B.obj (W l)) (fun l ↦ B.map (g l))).functorPushforward ιX =
        Sieve.ofArrows (fun l ↦ ιX.obj (B.obj (W l))) (fun l ↦ ιX.map (B.map (g l))) :=
    Sieve.functorPushforward_ofArrows ιX (fun l ↦ B.map (g l))
  rw [← ιX.functorPushforward_mem_iff _ X.smallEtaleTopology, hfamily]
  let e := f.affineEtaleSourceBaseChangeCompιIso
  exact GrothendieckTopology.ofArrows_mem_iff_of_iso _ _ _ (e.app V)
    (fun l ↦ e.app (W l)) (fun l ↦ e.hom.naturality (g l))

end AlgebraicGeometry.Scheme
