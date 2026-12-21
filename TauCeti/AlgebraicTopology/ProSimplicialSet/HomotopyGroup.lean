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
pointed pro-simplicial sets by `TauCeti.Pro.mapProUnder G`, functorially in pointed morphisms.
On the pointed pro-simplicial set presented by a diagram `F` with compatible vertices `x`, the
prolongation is the pro-object presented by `G` applied levelwise to the pointed diagram
(`TauCeti.ProSSet.mapProUnderObjMkPointedIso`), and on a constant pointed pro-simplicial set it is
the constant pro-object on the value of `G` (`TauCeti.Pro.postConstCompMapProUnderIso`).

Applied to the homotopy groups of pointed simplicial sets, this gives the homotopy pro-groups
`π_{n+1}(X, x) = (π_{n+1}(X_i, x_i))_i` of a pointed pro-simplicial set as a pro-group
(`TauCeti.ProSSet.homotopyProGroup`), and `π_{n+2}(X, x)` as a pro-object of commutative groups
(`TauCeti.ProSSet.homotopyProCommGroup`). The levels are the homotopy groups of the geometric
realizations, so no Kan condition is needed, and a levelwise weak equivalence of pointed diagrams
induces isomorphisms of all homotopy pro-groups.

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
    (Pro.mapProUnder G).obj (mkPointed F x) ≅ Pro.mk (pointedDiagram F x ⋙ G) :=
  G.mapPro.mapIso (underEquivalenceInverseObjMkPointedIso F x) ≪≫
    G.limCompMapProIso.app (pointedDiagram F x)

/-- The `(n + 1)`-st homotopy pro-group `π_{n+1}(X, x)` of a pointed pro-simplicial set: the
pro-group of the homotopy groups `π_{n+1}(X_i, x_i)` of the levels of a pointed presentation. -/
abbrev homotopyProGroup (n : ℕ) : PointedProSSet.{u} ⥤ Pro GrpCat.{u} :=
  Pro.mapProUnder (PointedSSet.homotopyGroupFunctor n)

/-- The `(n + 2)`-nd homotopy pro-group `π_{n+2}(X, x)` of a pointed pro-simplicial set, as a
pro-object of commutative groups. -/
abbrev homotopyProCommGroup (n : ℕ) : PointedProSSet.{u} ⥤ Pro CommGrpCat.{u} :=
  Pro.mapProUnder (PointedSSet.homotopyCommGroupFunctor n)

open SSet.modelCategoryQuillen

/-- **Levelwise weak equivalences induce isomorphisms of homotopy pro-groups.** A map of cofiltered
diagrams of pointed simplicial sets which is levelwise a weak equivalence induces an isomorphism
of `π_{n+1}` of the pointed pro-simplicial sets they present. -/
theorem isIso_homotopyProGroup_map_toUnder_map_lim_map (n : ℕ) {F F' : I ⥤ PointedSSet.{u}}
    (a : F ⟶ F') [∀ i, WeakEquivalence (a.app i).right] :
    IsIso ((homotopyProGroup n).map ((Pro.toUnder Δ[0]).map (Pro.lim.map a))) :=
  Pro.isIso_mapProUnder_map_toUnder_map_lim_map _ a

/-- A map of cofiltered diagrams of pointed simplicial sets which is levelwise a weak equivalence
induces an isomorphism of the abelian homotopy pro-groups `π_{n+2}`. -/
theorem isIso_homotopyProCommGroup_map_toUnder_map_lim_map (n : ℕ)
    {F F' : I ⥤ PointedSSet.{u}} (a : F ⟶ F') [∀ i, WeakEquivalence (a.app i).right] :
    IsIso ((homotopyProCommGroup n).map ((Pro.toUnder Δ[0]).map (Pro.lim.map a))) :=
  Pro.isIso_mapProUnder_map_toUnder_map_lim_map _ a

end TauCeti.ProSSet
