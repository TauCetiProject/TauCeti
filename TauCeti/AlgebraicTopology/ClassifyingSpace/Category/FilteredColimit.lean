/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Basic
public import TauCeti.Topology.Category.BasedTopologicalSpace.CompactApproximation
public import TauCeti.Topology.Category.TopCat.ZerothHomotopy
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.FilteredColimit
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.FilteredColimit
import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Colimit

/-!
# Classifying spaces of filtered colimits of categories

Let `D : J ⥤ Cat` be a filtered diagram of small categories with colimit cocone `c`. The homology,
the path components and the homotopy groups of the classifying space `B c.pt` are the colimits of
those of the classifying spaces `B (D j)`.

* **Homology.** For every `n` and every coefficient object `R` of an abelian category in which
  colimits of shape `J` are exact, such as a module over a ring, the comparison map
  `colim_j Hₙ(B (D j); R) ⟶ Hₙ(B (colim D); R)` is an isomorphism
  (`TauCeti.CategoryTheory.classifyingSpace_filteredColimit_homology`). Equivalently, the functor
  `𝒞 ↦ Hₙ(B𝒞; R)` preserves colimits of shape `J`
  (`TauCeti.CategoryTheory.preservesColimitsOfShape_classifyingSpaceFunctor_comp_singularHomology`),
  so the classifying spaces of any colimit cocone over `D`, not only the chosen colimit, induce a
  colimit cocone in homology.
* **Path components.** The functor `𝒞 ↦ π₀(B𝒞)` to sets preserves colimits of shape `J`
  (`TauCeti.CategoryTheory.preservesColimitsOfShape_classifyingSpaceFunctor_comp_zerothHomotopy`).
* **Homotopy groups.** A base point `q` of a stage `B (D j)` has an image in `B (D k)` for every
  `f : j ⟶ k`, and the homotopy groups of `B c.pt` at the image of `q` are the colimits of the
  homotopy groups of the spaces `B (D k)` at these images
  (`TauCeti.CategoryTheory.isColimitHomotopyGroupClassifyingSpace`). For the vertex of an object
  `x` of `D j`, these base points are the vertices of the images of `x`
  (`CategoryTheory.Functor.classifyingSpaceMap_vertex`).

Consequently, if the transition functors of the diagram induce homotopy equivalences of classifying
spaces, then so does the functor from each stage to the colimit
(`TauCeti.CategoryTheory.exists_homotopyEquiv_classifyingSpaceMap_ι_app`): it induces
isomorphisms on all homotopy groups, and Whitehead's theorem applies since classifying spaces have
CW type.

These statements combine two facts: the nerve commutes with filtered colimits of categories
(`CategoryTheory.nerveFunctor.createsColimitsOfShape`), and maps from compact spaces to the
geometric realization of a filtered colimit of simplicial sets come from the diagram, uniquely up to
a later stage (`SSet.isCoherentCompactApprox_toTop_mapCocone`), since a compact subset of a
realization lies in the realization of a finite subcomplex. For homology, the compact spaces are the
standard simplices (`SSet.preservesColimitsOfShape_toTop_comp_singularHomology`).

The categories have their objects and morphisms in one universe `u`, the setting in which
`Cat.{u, u}` has colimits and the nerve creates filtered colimits. Their classifying spaces lie in
`TopCat.{u}`, so the coefficients have coproducts indexed by types in `Type u`, as singular chains
need, and the diagram is indexed by a category that is small in `Type u`. For modules this means
`ModuleCat.{u} A`, over a ring `A` in any universe.

## Main results

* `TauCeti.CategoryTheory.preservesColimitsOfShape_classifyingSpaceFunctor_comp_singularHomology`:
  `𝒞 ↦ Hₙ(B𝒞; R)` preserves filtered colimits of shape `J` when they are exact in the
  coefficients.
* `TauCeti.CategoryTheory.classifyingSpace_filteredColimit_homology`: the comparison map from
  `colim_j Hₙ(B (D j); R)` to `Hₙ(B (colim D); R)` is an isomorphism.
* `TauCeti.CategoryTheory.isCoherentCompactApprox_classifyingSpaceFunctor_mapCocone`: the
  classifying spaces of the stages approximate that of a filtered colimit coherently on compact
  sets.
* `TauCeti.CategoryTheory.preservesColimitsOfShape_classifyingSpaceFunctor_comp_zerothHomotopy`:
  `𝒞 ↦ π₀(B𝒞)` preserves filtered colimits.
* `TauCeti.CategoryTheory.isColimitHomotopyGroupClassifyingSpace`: the homotopy groups of the
  classifying space of a filtered colimit are the colimits of those of the stages.
* `TauCeti.CategoryTheory.isWeakHomotopyEquivalence_classifyingSpaceMap_ι_app`,
  `TauCeti.CategoryTheory.exists_homotopyEquiv_classifyingSpaceMap_ι_app`: filtered colimits along
  homotopy equivalences.

## References

* D. Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in Math.
  341, Springer, 1973, §1, Proposition 3, its proof and its Corollary 1, p. 92.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145, AMS, 2013, Chapter IV, Exercise 3.5.
-/

public section

open CategoryTheory Limits AlgebraicTopology

universe u

namespace TauCeti.CategoryTheory

variable {C : Type*} [Category C] [HasCoproducts.{u} C] [Abelian C] (R : C) (n : ℕ)
  {J : Type u} [SmallCategory J] [IsFiltered J] [HasColimitsOfShape J C]
  [HasExactColimitsOfShape J C]

/-- **Homology of classifying spaces preserves filtered colimits.** For a small filtered category
`J` whose colimits are exact in an abelian category `C`, the `n`-th singular homology
`Hₙ(B𝒞; R)` of the classifying space of a small category `𝒞`, with coefficients in `R : C`,
preserves colimits of shape `J`. -/
instance preservesColimitsOfShape_classifyingSpaceFunctor_comp_singularHomology :
    PreservesColimitsOfShape J
      (classifyingSpaceFunctor.{u, u} ⋙ (singularHomologyFunctor C n).obj R) :=
  -- `classifyingSpaceFunctor` is the nerve followed by geometric realization.
  inferInstanceAs (PreservesColimitsOfShape J
    (nerveFunctor.{u, u} ⋙ SSet.toTop ⋙ (singularHomologyFunctor C n).obj R))

/-- **Homology of classifying spaces commutes with filtered colimits.** For a filtered diagram
`D` of small categories, indexed by a small category `J` whose colimits are exact in an abelian
category `C`, the comparison map `colim_j Hₙ(B (D j); R) ⟶ Hₙ(B (colim D); R)`, induced by the
classifying spaces of the colimit inclusions, is an isomorphism for every coefficient object
`R : C` and every degree `n`. -/
theorem classifyingSpace_filteredColimit_homology (D : J ⥤ Cat.{u, u}) :
    IsIso (colimit.post D (classifyingSpaceFunctor ⋙ (singularHomologyFunctor C n).obj R)) :=
  inferInstance

section Homotopy

variable {J : Type u} [SmallCategory J] {D : J ⥤ Cat.{u, u}} {c : Cocone D}

/-- **The classifying spaces of the stages of a filtered diagram of categories approximate that of
the colimit.** For a colimit cocone `c` over a filtered (or empty) diagram of small categories, the
classifying spaces of the stages approximate `B c.pt` coherently on compact sets. -/
theorem isCoherentCompactApprox_classifyingSpaceFunctor_mapCocone [IsFilteredOrEmpty J]
    (hc : IsColimit c) : (classifyingSpaceFunctor.mapCocone c).IsCoherentCompactApprox :=
  SSet.isCoherentCompactApprox_toTop_mapCocone (isColimitOfPreserves nerveFunctor hc)

/-- **Path components of classifying spaces preserve filtered colimits.** The functor sending a
small category `𝒞` to the set `π₀(B𝒞)` of path components of its classifying space preserves
filtered colimits. -/
instance preservesColimitsOfShape_classifyingSpaceFunctor_comp_zerothHomotopy [IsFiltered J] :
    PreservesColimitsOfShape J
      (classifyingSpaceFunctor.{u, u} ⋙ TauCeti.TopCat.zerothHomotopyFunctor) where
  preservesColimit := ⟨fun hc ↦ ⟨TopCat.isColimitMapCoconeZerothHomotopyFunctor
    (isCoherentCompactApprox_classifyingSpaceFunctor_mapCocone hc)⟩⟩

/-- **Homotopy groups of classifying spaces commute with filtered colimits.** Let `c` be a colimit
cocone over a filtered diagram `D` of small categories, and `q` a point of the classifying space of
a stage `D j`. Then the homotopy group `π_N(B c.pt)` at the image of `q` is the colimit, over the
morphisms `f : j ⟶ k`, of the groups `π_N(B (D k))` at the images of `q`. -/
noncomputable def isColimitHomotopyGroupClassifyingSpace [IsFilteredOrEmpty J] (hc : IsColimit c)
    {j : J} (q : classifyingSpace (D.obj j)) (N : Type*) [DecidableEq N] [Finite N] [Nonempty N] :
    IsColimit ((BasedTopologicalSpace.homotopyGroupFunctor N).mapCocone
      (BasedTopologicalSpace.underCocone (F := D ⋙ classifyingSpaceFunctor) q
        (classifyingSpaceFunctor.mapCocone c))) :=
  BasedTopologicalSpace.isColimitMapCoconeHomotopyGroupFunctor
    (F := D ⋙ classifyingSpaceFunctor) q N
    (isCoherentCompactApprox_classifyingSpaceFunctor_mapCocone hc)

/-- **Filtered colimits along weak homotopy equivalences.** Let `c` be a colimit cocone over a
filtered diagram `D` of small categories. If the transition functors `D j ⥤ D k` out of a stage
`D j` induce weak homotopy equivalences of classifying spaces, then so does the functor
`D j ⥤ c.pt`. -/
theorem isWeakHomotopyEquivalence_classifyingSpaceMap_ι_app [IsFilteredOrEmpty J]
    (hc : IsColimit c) {j : J} (hD : ∀ ⦃k : J⦄ (f : j ⟶ k),
      (D.map f).toFunctor.classifyingSpaceMap.hom.IsWeakHomotopyEquivalence) :
    (c.ι.app j).toFunctor.classifyingSpaceMap.hom.IsWeakHomotopyEquivalence :=
  (isCoherentCompactApprox_classifyingSpaceFunctor_mapCocone hc).isWeakHomotopyEquivalence_ι_app hD

/-- **Filtered colimits along homotopy equivalences** (Quillen). Let `c` be a colimit cocone over a
filtered diagram `D` of small categories. If the transition functors `D j ⥤ D k` out of a stage
`D j` induce homotopy equivalences of classifying spaces, then so does the functor `D j ⥤ c.pt`. -/
theorem exists_homotopyEquiv_classifyingSpaceMap_ι_app [IsFilteredOrEmpty J] (hc : IsColimit c)
    {j : J} (hD : ∀ ⦃k : J⦄ (f : j ⟶ k),
      ∃ e : ContinuousMap.HomotopyEquiv (classifyingSpace (D.obj j)) (classifyingSpace (D.obj k)),
        e.toFun = (D.map f).toFunctor.classifyingSpaceMap.hom) :
    ∃ e : ContinuousMap.HomotopyEquiv (classifyingSpace (D.obj j)) (classifyingSpace c.pt),
      e.toFun = (c.ι.app j).toFunctor.classifyingSpaceMap.hom := by
  have (C : Cat.{u, u}) : CWType (classifyingSpace C) := SSet.cwType_toTop _
  refine (ContinuousMap.isWeakHomotopyEquivalence_iff_exists_homotopyEquiv _).1
    (isWeakHomotopyEquivalence_classifyingSpaceMap_ι_app hc fun k f ↦ ?_)
  exact (ContinuousMap.isWeakHomotopyEquivalence_iff_exists_homotopyEquiv _).2 (hD f)

end Homotopy

end TauCeti.CategoryTheory
