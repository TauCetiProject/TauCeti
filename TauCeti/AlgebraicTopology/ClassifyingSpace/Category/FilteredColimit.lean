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
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.FilteredColimit
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.FilteredColimit

/-!
# Homology of classifying spaces commutes with filtered colimits

Let `D : J ⥤ Cat` be a filtered diagram of small categories. The singular homology of the
classifying space of its colimit is the colimit of the singular homology of the classifying spaces
`B (D j)`: for every `n` and every coefficient object `R` of an abelian category in which colimits
of shape `J` are exact, such as a module over a ring, the comparison map
`colim_j Hₙ(B (D j); R) ⟶ Hₙ(B (colim D); R)` is an isomorphism
(`TauCeti.CategoryTheory.classifyingSpace_filteredColimit_homology`). Equivalently, the functor
`𝒞 ↦ Hₙ(B𝒞; R)` preserves colimits of shape `J`
(`TauCeti.CategoryTheory.preservesColimitsOfShape_classifyingSpaceFunctor_comp_singularHomology`),
so the classifying spaces of any colimit cocone over `D`, not only the chosen colimit, induce a
colimit cocone in homology.

This combines two facts: the nerve commutes with filtered colimits of categories
(`CategoryTheory.nerveFunctor.createsColimitsOfShape`), and the singular homology of geometric
realizations commutes with filtered colimits of simplicial sets
(`SSet.preservesColimitsOfShape_toTop_comp_singularHomology`), since a singular simplex of the
realization of a filtered colimit lies in the realization of a finite subcomplex, which comes from
the diagram.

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

## References

* D. Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in Math.
  341, Springer, 1973, §1, Proposition 3 and its proof, p. 92.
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

end TauCeti.CategoryTheory
