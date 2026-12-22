/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ProSimplicialSet.Pointed
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.HomotopyGroup

/-!
# Homotopy pro-groups of pointed pro-simplicial sets

A pointed pro-simplicial set is a pro-object of pointed simplicial sets
(`TauCeti.Pro.underEquivalence`), so every functor `G` on pointed simplicial sets prolongs to
pointed pro-simplicial sets by `CategoryTheory.Functor.mapProUnder`, functorially in pointed
morphisms. On the pointed pro-simplicial set presented by a diagram `F` with compatible vertices
`x`, the prolongation is the pro-object presented by `G` applied levelwise to the pointed diagram
(`TauCeti.ProSSet.mapProUnderObjMkPointedIso`), and on a constant pointed pro-simplicial set it is
the constant pro-object on the value of `G` (`CategoryTheory.Functor.postConstCompMapProUnderIso`).

Applied to the homotopy groups of pointed simplicial sets, this gives the homotopy pro-groups
`π_N(X, x) = (π_N(X_i, x_i))_i` of a pointed pro-simplicial set, indexed as in Mathlib by the type
`N` of cube directions, as a pro-group (`TauCeti.ProSSet.homotopyProGroupFunctor`) and, when `N`
has two distinct directions, as a pro-object of commutative groups
(`TauCeti.ProSSet.homotopyProCommGroupFunctor`). The levels are the homotopy groups of the
geometric realizations, so no Kan condition is needed, and for finite `N` a levelwise weak
equivalence of pointed diagrams induces isomorphisms of all homotopy pro-groups.

## References

* D. C. Isaksen, *A model structure on the category of pro-simplicial sets*, Trans. Amer. Math.
  Soc. 353 (2001), §§4–6.
-/

public section

noncomputable section

open CategoryTheory HomotopicalAlgebra
open scoped Simplicial

universe u

namespace TauCeti.ProSSet

variable {D : Type*} [Category.{u} D] {I : Type u} [SmallCategory I] [IsCofiltered I]

/-- **Prolonged invariants of presented pointed pro-simplicial sets.** On the pointed
pro-simplicial set presented by a diagram `F` with compatible vertices `x`, the prolongation of a
functor `G` on pointed simplicial sets is the pro-object presented by `G` applied levelwise to the
pointed diagram. -/
def mapProUnderObjMkPointedIso (G : PointedSSet.{u} ⥤ D) (F : I ⥤ SSet.{u}) (x : Vertices F) :
    G.mapProUnder.obj (mkPointed F x) ≅ Pro.mk (pointedDiagram F x ⋙ G) :=
  G.mapProUnderIso.app _ ≪≫ G.mapPro.mapIso (underEquivalenceInverseObjMkPointedIso F x) ≪≫
    G.limCompMapProIso.app (pointedDiagram F x)

variable (N : Type) [DecidableEq N]

/-- The homotopy pro-group `π_N(X, x)` of a pointed pro-simplicial set: the pro-group of the
homotopy groups `π_N(X_i, x_i)` of the levels of a pointed presentation. -/
abbrev homotopyProGroupFunctor [Nonempty N] : PointedProSSet.{u} ⥤ Pro GrpCat.{u} :=
  (PointedSSet.homotopyGroupFunctor N).mapProUnder

/-- The homotopy pro-group `π_N(X, x)` of a pointed pro-simplicial set, as a pro-object of
commutative groups when `N` has two distinct directions. -/
abbrev homotopyProCommGroupFunctor [Nontrivial N] : PointedProSSet.{u} ⥤ Pro CommGrpCat.{u} :=
  (PointedSSet.homotopyCommGroupFunctor N).mapProUnder

open SSet.modelCategoryQuillen

/-- **Levelwise weak equivalences induce isomorphisms of homotopy pro-groups.** A map of cofiltered
diagrams of pointed simplicial sets which is levelwise a weak equivalence induces an isomorphism
of `π_N` of the pointed pro-simplicial sets they present. -/
theorem isIso_homotopyProGroupFunctor_map_toUnder_map_lim_map [Finite N] [Nonempty N]
    {F F' : I ⥤ PointedSSet.{u}} (a : F ⟶ F') [∀ i, WeakEquivalence (a.app i).right] :
    IsIso ((homotopyProGroupFunctor N).map ((Pro.toUnder Δ[0]).map (Pro.lim.map a))) :=
  Functor.isIso_mapProUnder_map_toUnder_map_lim_map _ a

/-- A map of cofiltered diagrams of pointed simplicial sets which is levelwise a weak equivalence
induces an isomorphism of the commutative homotopy pro-groups `π_N`. -/
theorem isIso_homotopyProCommGroupFunctor_map_toUnder_map_lim_map [Finite N] [Nontrivial N]
    {F F' : I ⥤ PointedSSet.{u}} (a : F ⟶ F') [∀ i, WeakEquivalence (a.app i).right] :
    IsIso ((homotopyProCommGroupFunctor N).map ((Pro.toUnder Δ[0]).map (Pro.lim.map a))) :=
  Functor.isIso_mapProUnder_map_toUnder_map_lim_map _ a

end TauCeti.ProSSet
