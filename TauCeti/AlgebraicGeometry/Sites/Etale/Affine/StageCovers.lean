/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.SourceTopology

import Mathlib.CategoryTheory.Sites.CoverPreserving

/-!
# Base change of covers on the affine-source étale site

Affine base change is continuous and preserves pullbacks on affine-source étale
objects, so it preserves covering sieves and 1-hypercovers.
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
