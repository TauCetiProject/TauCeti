/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.AssociatedCoefficient.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Torsor.Defs
import TauCeti.RingTheory.PicardGroup.RankOne

/-!
# Torsors under the spectrum of a Hopf algebra and their associated bundles

Let `A` be a commutative Hopf algebra over a commutative ring `R`, `G = Spec A` and
`S` an `R`-scheme with structure morphism `s : S ⟶ Spec R`.
A `TauCeti.GroupScheme.HopfTorsor A s` is a torsor `P` under `G` over `S` for the fpqc topology.
It defines the functor `V ↦ P ×^G V` from comodules over `A` to
modules on `S`. This is `TauCeti.GroupScheme.associatedCoefficient` with values in all modules,
where direct images and their derived functors are defined.

## Main definitions

* `TauCeti.GroupScheme.HopfTorsor.bundle`: the functor `V ↦ P ×^G V`.
* `TauCeti.GroupScheme.HopfTorsor.bundlePullbackIso`: the pullback of `P ×^G V` to `P` is `𝒪_P ⊗ V`.

## Main results

* `TauCeti.GroupScheme.HopfTorsor.isFiniteLocallyFree_bundle` and
  `TauCeti.GroupScheme.HopfTorsor.rank_bundle`: a finite projective underlying module gives a finite
  locally free sheaf whose rank at each point is the rank of the module at its image in `Spec R`.
* `TauCeti.GroupScheme.HopfTorsor.isInvertible_bundle`: an invertible underlying module gives an
  invertible sheaf.
-/

public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Functor
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

namespace TauCeti.GroupScheme

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  {S : Scheme.{u}} {s : S ⟶ Spec (.of R)}

namespace HopfTorsor

variable (P : HopfTorsor A s)

/-- The functor `V ↦ P ×^G V` from comodules to modules on the base. -/
-- The source and target of the right side of `bundle_map` use the underlying coefficient
-- modules. Its statement and both frame equations need these objects to agree definitionally.
@[expose]
def bundle : ComoduleCat.{u, u, u} R A ⥤ S.Modules :=
  associatedCoefficient P.property le_rfl ⋙ QuasicoherentSheaf.toModules S

/-- The bundle functor is the associated coefficient functor followed by the inclusion. -/
theorem bundle_def : P.bundle =
    associatedCoefficient P.property le_rfl ⋙ QuasicoherentSheaf.toModules S :=
  rfl

-- Keep the bundle in normal form so that its rank and frame lemmas still apply.
-- The equations for the functor, objects and maps are for explicit rewriting.
/-- The bundle of a comodule is the underlying sheaf of modules of its associated coefficient. -/
theorem bundle_obj (V : ComoduleCat.{u, u, u} R A) :
    P.bundle.obj V = ((associatedCoefficient P.property le_rfl).obj V).obj := by
  rw [bundle_def, Functor.comp_obj, QuasicoherentSheaf.toModules_obj]

/-- The bundle map is the underlying morphism of the associated coefficient map. -/
theorem bundle_map {V W : ComoduleCat.{u, u, u} R A} (f : V ⟶ W) :
    P.bundle.map f = ((associatedCoefficient P.property le_rfl).map f).hom := by
  -- By `bundle_def` and `Functor.comp_map`, the left side is the inclusion applied to the map.
  exact QuasicoherentSheaf.toModules_map _ ((associatedCoefficient P.property le_rfl).map f)

/-- Every associated bundle is quasi-coherent. -/
instance (V : ComoduleCat.{u, u, u} R A) : (P.bundle.obj V).IsQuasicoherent := by
  rw [bundle_obj]
  exact ((associatedCoefficient P.property le_rfl).obj V).property

/-- The bundle of a comodule whose underlying `R`-module is finitely generated and projective
is finite locally free. -/
theorem isFiniteLocallyFree_bundle (V : ComoduleCat.{u, u, u} R A) [Module.Finite R V]
    [Module.Projective R V] : Scheme.Modules.isFiniteLocallyFree S (P.bundle.obj V) := by
  rw [bundle_obj]
  exact isFiniteLocallyFree_associatedCoefficient P.property le_rfl V

/-- For a comodule `V` whose underlying `R`-module is finitely generated and projective, the rank
of its bundle at `y` is the rank of that module at the image of `y` in `Spec R`. -/
@[simp]
theorem rank_bundle (V : ComoduleCat.{u, u, u} R A) [Module.Finite R V] [Module.Projective R V]
    (y : S) : FiniteLocallyFreeSheaf.rank ⟨P.bundle.obj V, P.isFiniteLocallyFree_bundle V⟩ y =
      Module.rankAtStalk (R := R) V (s y) := by
  simp only [bundle_obj]
  exact rank_associatedCoefficient P.property le_rfl V y

/-- The bundle of a comodule whose underlying module is invertible is an invertible sheaf. -/
theorem isInvertible_bundle (V : ComoduleCat.{u, u, u} R A) [Module.Invertible R V] :
    SheafOfModules.isInvertible S (P.bundle.obj V) :=
  (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one
    ⟨P.bundle.obj V, P.isFiniteLocallyFree_bundle V⟩).2 fun y ↦
      (P.rank_bundle V y).trans (Module.Invertible.rankAtStalk_eq_one (s y))

/-- The pullback of `P ×^G V` to the total space is `𝒪_P ⊗ V`, naturally in `V`. -/
def bundlePullbackIso : P.bundle ⋙ Scheme.Modules.pullback P.obj.X.hom ≅
    forget₂ (ComoduleCat.{u, u, u} R A) (ModuleCat.{u} R) ⋙
      tilde.functor (.of R) ⋙ Scheme.Modules.pullback s ⋙ Scheme.Modules.pullback P.obj.X.hom :=
  isoWhiskerRight (associatedCoefficientPullbackIso P.property le_rfl)
    (QuasicoherentSheaf.toModules _)

-- As for `associatedCoefficientPullbackIso`, keep both components out of the simp set
-- so that `Iso.hom_inv_id_app` and `Iso.inv_hom_id_app` can cancel them.
/-- The forward frame map is the underlying morphism of the forward component of
`associatedCoefficientPullbackIso`. -/
theorem bundlePullbackIso_hom_app (V : ComoduleCat.{u, u, u} R A) :
    P.bundlePullbackIso.hom.app V =
      ((associatedCoefficientPullbackIso P.property le_rfl).hom.app V).hom := by
  rw [bundlePullbackIso]
  -- The component is given by `Functor.isoWhiskerRight_hom` and `Functor.whiskerRight_app`.
  exact QuasicoherentSheaf.toModules_map _
    ((associatedCoefficientPullbackIso P.property le_rfl).hom.app V)

/-- The inverse frame map is the underlying morphism of the inverse component of
`associatedCoefficientPullbackIso`. -/
theorem bundlePullbackIso_inv_app (V : ComoduleCat.{u, u, u} R A) :
    P.bundlePullbackIso.inv.app V =
      ((associatedCoefficientPullbackIso P.property le_rfl).inv.app V).hom := by
  rw [bundlePullbackIso]
  -- The component is given by `Functor.isoWhiskerRight_inv` and `Functor.whiskerRight_app`.
  exact QuasicoherentSheaf.toModules_map _
    ((associatedCoefficientPullbackIso P.property le_rfl).inv.app V)

end HopfTorsor

end TauCeti.GroupScheme
