/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.Pseudofunctor

import TauCeti.AlgebraicGeometry.Sites.Etale.BaseChange

/-!
# Terminal objects in affine-source étale sites

The identity étale object of an affine scheme is terminal in its affine-source site, and affine
base change takes it to a terminal object. The resulting comparisons along morphisms of affine
schemes are compatible with the unit and composition comparisons of the affine-source
pseudofunctor, as needed to apply section continuity at these terminal objects. See
[Stacks Project, Theorem 59.51.3](https://stacks.math.columbia.edu/tag/09YQ) for the continuity
calculation on the affine small étale site.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.AffineScheme

universe u

local notation "B" => affineEtalePseudofunctor

/-- The identity étale map of an affine scheme is an object of its affine-source site. -/
abbrev affineEtaleSourceTerminal (X : AffineScheme.{u}) : X.obj.AffineEtaleSource :=
  ⟨Scheme.Etale.mk (𝟙 X.obj), inferInstanceAs (IsAffine X.obj)⟩

/-- The identity object is terminal in the affine-source site. -/
def isTerminalAffineEtaleSourceTerminal (X : AffineScheme.{u}) :
    IsTerminal X.affineEtaleSourceTerminal :=
  IsTerminal.isTerminalOfObj X.obj.affineEtaleSource.ι _ (Scheme.Etale.mkIdTerminal X.obj)

/-- Affine base change takes the identity object to a terminal object. -/
def isTerminalAffineEtaleSourceTerminalBaseChange {X Y : AffineScheme.{u}} (f : X ⟶ Y) :
    IsTerminal (((B).map f.op.toLoc).toFunctor.obj Y.affineEtaleSourceTerminal) := by
  let g := AffineScheme.forgetToScheme.map f
  let : IsAffine (AffineScheme.forgetToScheme.obj X) := inferInstanceAs (IsAffine X.obj)
  let : IsAffine (AffineScheme.forgetToScheme.obj Y) := inferInstanceAs (IsAffine Y.obj)
  let : IsAffineHom g := isAffineHom_of_isAffine _
  let U := Y.affineEtaleSourceTerminal
  let e := (eqToIso (affineEtalePseudofunctor_map_toFunctor f)).app U
  let q := g.affineEtaleSourceBaseChangeCompιIso.app U
  let r := g.smallEtaleBaseChangeObjIdIso
  have h : IsTerminal (X.obj.affineEtaleSource.ι.obj (g.affineEtaleSourceBaseChange.obj U)) :=
    (Scheme.Etale.mkIdTerminal X.obj).ofIso (q ≪≫ r).symm
  exact (IsTerminal.isTerminalOfObj X.obj.affineEtaleSource.ι _ h).ofIso e.symm

/-- The terminal object of the source is the base change of the terminal object of the
target. -/
def affineEtaleSourceTerminalBaseChangeIso {X Y : AffineScheme.{u}} (f : X ⟶ Y) :
    X.affineEtaleSourceTerminal ≅
      ((B).map f.op.toLoc).toFunctor.obj Y.affineEtaleSourceTerminal :=
  X.isTerminalAffineEtaleSourceTerminal.uniqueUpToIso
    (isTerminalAffineEtaleSourceTerminalBaseChange f)

/-- The terminal comparison along an identity agrees with the pseudofunctor unit. -/
theorem affineEtaleSourceTerminalBaseChangeIso_id {X : AffineScheme.{u}} (f : X ⟶ X)
    (hf : f = 𝟙 X) :
    (affineEtaleSourceTerminalBaseChangeIso f).hom ≫ (Cat.Hom.toNatIso ((B).mapId' f.op.toLoc
        (congrArg (fun f : X ⟶ X ↦ f.op.toLoc) hf))).hom.app X.affineEtaleSourceTerminal =
      𝟙 X.affineEtaleSourceTerminal :=
  X.isTerminalAffineEtaleSourceTerminal.hom_ext _ _

/-- Terminal comparisons compose through the pseudofunctor composition comparison. -/
theorem affineEtaleSourceTerminalBaseChangeIso_comp {X Y Z : AffineScheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    (affineEtaleSourceTerminalBaseChangeIso fg).hom ≫ (Cat.Hom.toNatIso ((B).mapComp'
        g.op.toLoc f.op.toLoc fg.op.toLoc (by rw [← h]; rfl))).hom.app
          Z.affineEtaleSourceTerminal =
      (affineEtaleSourceTerminalBaseChangeIso f).hom ≫
        ((B).map f.op.toLoc).toFunctor.map (affineEtaleSourceTerminalBaseChangeIso g).hom :=
  ((isTerminalAffineEtaleSourceTerminalBaseChange fg).ofIso
    ((Cat.Hom.toNatIso ((B).mapComp' g.op.toLoc f.op.toLoc fg.op.toLoc
      (by rw [← h]; rfl))).app Z.affineEtaleSourceTerminal)).hom_ext _ _

end AlgebraicGeometry.AffineScheme
