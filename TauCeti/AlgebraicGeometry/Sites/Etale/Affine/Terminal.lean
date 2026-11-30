/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.Pseudofunctor

import TauCeti.AlgebraicGeometry.Sites.Etale.BaseChange

/-!
# Terminal objects in affine-source étale diagrams

The identity objects of the affine-source sites form a compatible family under
base change along an inverse system of affine schemes. The comparisons also
commute with the legs of any cone, as needed to apply section continuity at
these terminal objects. See [Stacks Project, Theorem 59.51.3](https://stacks.math.columbia.edu/tag/09YQ)
for the continuity calculation on the affine small étale site.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti.AlgebraicGeometry.Scheme

universe u

/-- The identity étale map of an affine scheme is an object of its affine-source site. -/
abbrev affineEtaleSourceTerminal (X : AffineScheme.{u}) : X.obj.AffineEtaleSource :=
  ⟨Scheme.Etale.mk (𝟙 X.obj), inferInstanceAs (IsAffine X.obj)⟩

/-- The identity object is terminal in the affine-source site. -/
def isTerminalAffineEtaleSourceTerminal (X : AffineScheme.{u}) :
    IsTerminal (affineEtaleSourceTerminal X) :=
  IsTerminal.isTerminalOfObj X.obj.affineEtaleSource.ι _ (Scheme.Etale.mkIdTerminal X.obj)

/-- Affine base change takes the identity object to a terminal object. -/
def isTerminalAffineEtaleSourceTerminalBaseChange {X Y : AffineScheme.{u}} (f : X ⟶ Y) :
    IsTerminal ((affineEtalePseudofunctor.map f.op.toLoc).toFunctor.obj
      (affineEtaleSourceTerminal Y)) := by
  let g := AffineScheme.forgetToScheme.map f
  let : IsAffine (AffineScheme.forgetToScheme.obj X) := inferInstanceAs (IsAffine X.obj)
  let : IsAffine (AffineScheme.forgetToScheme.obj Y) := inferInstanceAs (IsAffine Y.obj)
  let : IsAffineHom g := isAffineHom_of_isAffine _
  let U := affineEtaleSourceTerminal Y
  let e := (eqToIso (affineEtalePseudofunctor_map_toFunctor f)).app U
  let q := g.affineEtaleSourceBaseChangeCompιIso.app U
  let r := g.smallEtaleBaseChangeObjIdIso
  have h : IsTerminal (X.obj.affineEtaleSource.ι.obj (g.affineEtaleSourceBaseChange.obj U)) :=
    (Scheme.Etale.mkIdTerminal X.obj).ofIso (q ≪≫ r).symm
  exact (IsTerminal.isTerminalOfObj X.obj.affineEtaleSource.ι _ h).ofIso e.symm

section

variable {I : Type*} [Category* I] {D : I ⥤ AffineScheme.{u}ᵒᵖ}
variable (c : Cocone D)

local notation "B" => affineEtalePseudofunctor
local notation "U" => fun i ↦ affineEtaleSourceTerminal (Opposite.unop (D.obj i))
local notation "X" => affineEtaleSourceTerminal c.pt.unop

/-- Transition between the terminal étale objects at two stages. -/
def affineEtaleTerminalStageMap {i j : I} (a : i ⟶ j) :
    (U) j ⟶ ((B).map (D.map a).toLoc).toFunctor.obj ((U) i) :=
  (isTerminalAffineEtaleSourceTerminalBaseChange (D.map a).unop).from ((U) j)

instance {i j : I} (a : i ⟶ j) : IsIso (affineEtaleTerminalStageMap (D := D) a) := by
  let e := (isTerminalAffineEtaleSourceTerminal ((D.obj j).unop)).uniqueUpToIso
    (isTerminalAffineEtaleSourceTerminalBaseChange (D.map a).unop)
  exact e.isIso_hom

/-- The stage transition at an identity agrees with the pseudofunctor unit. -/
theorem affineEtaleTerminalStageMap_id (i : I) :
    affineEtaleTerminalStageMap (D := D) (𝟙 i) ≫ (Cat.Hom.toNatIso ((B).mapId' (D.map (𝟙 i)).toLoc
        (congrArg Quiver.Hom.toLoc (D.map_id i)))).hom.app ((U) i) =
      𝟙 ((U) i) :=
  (isTerminalAffineEtaleSourceTerminal ((D.obj i).unop)).hom_ext _ _

/-- Terminal stage transitions compose through the pseudofunctor comparison. -/
theorem affineEtaleTerminalStageMap_comp {i j k : I} (a : i ⟶ j) (g : j ⟶ k) :
    affineEtaleTerminalStageMap (D := D) (a ≫ g) ≫ (Cat.Hom.toNatIso ((B).mapComp' (D.map a).toLoc
        (D.map g).toLoc (D.map (a ≫ g)).toLoc
        (congrArg Quiver.Hom.toLoc (D.map_comp a g).symm))).hom.app ((U) i) =
      affineEtaleTerminalStageMap (D := D) g ≫
        ((B).map (D.map g).toLoc).toFunctor.map (affineEtaleTerminalStageMap (D := D) a) :=
  ((isTerminalAffineEtaleSourceTerminalBaseChange (D.map (a ≫ g)).unop).ofIso
    ((Cat.Hom.toNatIso ((B).mapComp' (D.map a).toLoc
        (D.map g).toLoc (D.map (a ≫ g)).toLoc
        (congrArg Quiver.Hom.toLoc (D.map_comp a g).symm))).app ((U) i))).hom_ext _ _

/-- The terminal object at the cocone point is the pullback of each stage terminal. -/
def affineEtaleTerminalStageLimitIso (i : I) :
    (X) ≅ ((B).map (c.ι.app i).toLoc).toFunctor.obj ((U) i) :=
  (isTerminalAffineEtaleSourceTerminal c.pt.unop).uniqueUpToIso
    (isTerminalAffineEtaleSourceTerminalBaseChange (c.ι.app i).unop)

/-- The terminal stage limit comparisons are compatible with each transition. -/
theorem affineEtaleTerminalStageLimitIso_app {i j : I} (a : i ⟶ j) :
    (affineEtaleTerminalStageLimitIso c j).hom ≫
        ((B).map (c.ι.app j).toLoc).toFunctor.map (affineEtaleTerminalStageMap (D := D) a) ≫
        (Cat.Hom.toNatIso ((B).mapComp' (D.map a).toLoc
          (c.ι.app j).toLoc (c.ι.app i).toLoc
          (congrArg Quiver.Hom.toLoc (c.w a)))).inv.app ((U) i) =
      (affineEtaleTerminalStageLimitIso c i).hom :=
  (isTerminalAffineEtaleSourceTerminalBaseChange (c.ι.app i).unop).hom_ext _ _

end

end TauCeti.AlgebraicGeometry.Scheme
