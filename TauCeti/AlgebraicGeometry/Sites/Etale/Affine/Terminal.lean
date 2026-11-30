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
abbrev etaleSourceTerminal (X : AffineScheme.{u}) : X.obj.AffineEtaleSource :=
  ⟨Scheme.Etale.mk (𝟙 X.obj), inferInstanceAs (IsAffine X.obj)⟩

/-- The identity object is terminal in the affine-source site. -/
def isTerminalEtaleSourceTerminal (X : AffineScheme.{u}) :
    IsTerminal X.etaleSourceTerminal :=
  IsTerminal.isTerminalOfObj X.obj.affineEtaleSource.ι _ (Scheme.Etale.mkIdTerminal X.obj)

/-- Affine base change takes the identity object to a terminal object. -/
def isTerminalEtaleSourceTerminalBaseChange {X Y : AffineScheme.{u}} (f : X ⟶ Y) :
    IsTerminal (((B).map f.op.toLoc).toFunctor.obj Y.etaleSourceTerminal) := by
  let g := AffineScheme.forgetToScheme.map f
  let : IsAffine (AffineScheme.forgetToScheme.obj X) := inferInstanceAs (IsAffine X.obj)
  let : IsAffine (AffineScheme.forgetToScheme.obj Y) := inferInstanceAs (IsAffine Y.obj)
  let : IsAffineHom g := isAffineHom_of_isAffine _
  let U := Y.etaleSourceTerminal
  let e := (eqToIso (affineEtalePseudofunctor_map_toFunctor f)).app U
  let q := g.affineEtaleSourceBaseChangeCompιIso.app U
  let r := g.smallEtaleBaseChangeObjIdIso
  have h : IsTerminal (X.obj.affineEtaleSource.ι.obj (g.affineEtaleSourceBaseChange.obj U)) :=
    (Scheme.Etale.mkIdTerminal X.obj).ofIso (q ≪≫ r).symm
  exact (IsTerminal.isTerminalOfObj X.obj.affineEtaleSource.ι _ h).ofIso e.symm

/-- The terminal object of the source is the base change of the terminal object of the
target. -/
def etaleSourceTerminalBaseChangeIso {X Y : AffineScheme.{u}} (f : X ⟶ Y) :
    X.etaleSourceTerminal ≅ ((B).map f.op.toLoc).toFunctor.obj Y.etaleSourceTerminal :=
  X.isTerminalEtaleSourceTerminal.uniqueUpToIso (isTerminalEtaleSourceTerminalBaseChange f)

/-- The terminal comparison along an identity agrees with the pseudofunctor unit. -/
theorem etaleSourceTerminalBaseChangeIso_id {X : AffineScheme.{u}} (f : X ⟶ X)
    (hf : f = 𝟙 X) :
    (etaleSourceTerminalBaseChangeIso f).hom ≫ (Cat.Hom.toNatIso ((B).mapId' f.op.toLoc
        (congrArg (fun f : X ⟶ X ↦ f.op.toLoc) hf))).hom.app X.etaleSourceTerminal =
      𝟙 X.etaleSourceTerminal :=
  X.isTerminalEtaleSourceTerminal.hom_ext _ _

/-- Terminal comparisons compose through the pseudofunctor composition comparison. -/
theorem etaleSourceTerminalBaseChangeIso_comp {X Y Z : AffineScheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    (etaleSourceTerminalBaseChangeIso fg).hom ≫ (Cat.Hom.toNatIso ((B).mapComp' g.op.toLoc
        f.op.toLoc fg.op.toLoc (by rw [← h]; rfl))).hom.app
          Z.etaleSourceTerminal =
      (etaleSourceTerminalBaseChangeIso f).hom ≫
        ((B).map f.op.toLoc).toFunctor.map (etaleSourceTerminalBaseChangeIso g).hom :=
  ((isTerminalEtaleSourceTerminalBaseChange fg).ofIso
    ((Cat.Hom.toNatIso ((B).mapComp' g.op.toLoc f.op.toLoc fg.op.toLoc
      (by rw [← h]; rfl))).app Z.etaleSourceTerminal)).hom_ext _ _

end AlgebraicGeometry.AffineScheme
