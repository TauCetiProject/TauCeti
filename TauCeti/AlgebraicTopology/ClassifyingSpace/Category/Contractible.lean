/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Op
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Properties
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.CostructuredArrow
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.FilteredColimit
import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Colimit

/-!
# Filtered categories have contractible classifying spaces

The classifying space of a filtered category is contractible, and so is that of a cofiltered
category. In particular this holds for a nonempty directed preorder, such as `ℤ`, which need not
have a least or a greatest element; for a category with a terminal or an initial object it is
`CategoryTheory.Limits.IsTerminal.contractibleSpace_classifyingSpace` and its dual, which hold
without any filteredness and are used here.

The nerve of any category `C` is the colimit, over `c : C`, of the nerves of its slices `Over c`
(`CategoryTheory.Functor.isColimitNerveCostructuredArrowCocone` for the identity functor). Each
slice has a terminal object, so its classifying space is contractible, and all the maps between the
classifying spaces of the slices are homotopy equivalences. When `C` is filtered this is a filtered
colimit, so the map `B (Over c) → BC` is a weak homotopy equivalence
(`SSet.isCoherentCompactApprox_toTop_mapCocone`), and `BC` is contractible by Whitehead's theorem.

Filteredness is needed: the nerve of every category is a colimit of nerves of categories with a
terminal object, but the classifying space of the discrete category on two objects, for instance, is
not contractible.

## Main results

* `CategoryTheory.IsFiltered.contractibleSpace_classifyingSpace`: the classifying space of a
  filtered category is contractible.
* `CategoryTheory.IsCofiltered.contractibleSpace_classifyingSpace`: the classifying space of a
  cofiltered category is contractible.

## References

* D. Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in Math.
  341, Springer, 1973, §1, Proposition 3, Corollary 2, p. 93.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145, AMS, 2013, Chapter IV, Exercise 3.4.
-/

public section

open CategoryTheory TauCeti TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace

universe v u

namespace CategoryTheory

/-- The classifying space of a filtered category whose objects and morphisms lie in the same
universe is contractible. -/
private theorem contractibleSpace_classifyingSpace_of_smallCategory (C : Type u) [SmallCategory C]
    [IsFiltered C] : ContractibleSpace (classifyingSpace C) := by
  obtain ⟨c⟩ := IsFiltered.nonempty (C := C)
  -- The classifying spaces of the slices are contractible, as slices have terminal objects.
  have (d : C) : ContractibleSpace (classifyingSpace (CostructuredArrow (𝟭 C) d)) :=
    CostructuredArrow.mkIdTerminal.contractibleSpace_classifyingSpace
  have h : (SSet.toTop.map ((𝟭 C).nerveCostructuredArrowProj c)).hom.IsWeakHomotopyEquivalence :=
    (SSet.isCoherentCompactApprox_toTop_mapCocone
      (𝟭 C).isColimitNerveCostructuredArrowCocone).isWeakHomotopyEquivalence_ι_app (j := c)
        fun d f ↦ ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace
          (X := classifyingSpace (CostructuredArrow (𝟭 C) c))
          (Y := classifyingSpace (CostructuredArrow (𝟭 C) d)) _
  have : CWType (classifyingSpace (CostructuredArrow (𝟭 C) c)) := SSet.cwType_toTop _
  have : CWType (classifyingSpace C) := SSet.cwType_toTop _
  exact h.homotopyEquiv.symm.contractibleSpace

variable (C : Type u) [Category.{v} C]

/-- **The classifying space of a filtered category is contractible** (Quillen). -/
instance IsFiltered.contractibleSpace_classifyingSpace [IsFiltered C] :
    ContractibleSpace (classifyingSpace C) :=
  have := contractibleSpace_classifyingSpace_of_smallCategory (AsSmall.{max u v} C)
  (asSmallHomeomorph.{max u v} C).contractibleSpace

/-- **The classifying space of a cofiltered category is contractible.** -/
instance IsCofiltered.contractibleSpace_classifyingSpace [IsCofiltered C] :
    ContractibleSpace (classifyingSpace C) :=
  (opHomeomorph C).symm.contractibleSpace

end CategoryTheory
