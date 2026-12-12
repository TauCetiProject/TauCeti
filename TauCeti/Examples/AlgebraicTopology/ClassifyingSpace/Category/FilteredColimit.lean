/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.FilteredColimit

/-!
# Checks: homology of classifying spaces with module coefficients and filtered colimits

`TauCeti.CategoryTheory.classifyingSpace_filteredColimit_homology` says that for a filtered
diagram `D` of small categories, `colim_j Hₙ(B (D j); R) ⟶ Hₙ(B (colim D); R)` is an isomorphism
whenever colimits of the shape of `D` are exact in the coefficients. These checks apply it with
coefficients in a module `M` over a ring `A` whose universe is unrelated to that of the
categories, the case of a fixed left module over any unital ring:

* the comparison map is an isomorphism;
* `C ↦ Hₙ(BC; M)` preserves all small filtered colimits;
* for any colimit cocone `c` over `D`, every class of `Hₙ(B c.pt; M)` comes from some
  `Hₙ(B (D j); M)`, and a class of `Hₙ(B (D j); M)` that vanishes in `Hₙ(B c.pt; M)` already
  vanishes in some later `Hₙ(B (D k); M)`.

## References

* D. Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in Math.
  341, Springer, 1973, §1, Proposition 3, p. 92.
-/

public section

open CategoryTheory Limits AlgebraicTopology TauCeti.CategoryTheory

universe u v

namespace TauCeti.Examples

variable {A : Type v} [Ring A] (M : ModuleCat.{u} A) (n : ℕ) {J : Type u} [SmallCategory J]
  [IsFiltered J]

/-- With coefficients in a module over a ring in any universe, the comparison map
`colim_j Hₙ(B (D j); M) ⟶ Hₙ(B (colim D); M)` is an isomorphism. -/
example (D : J ⥤ Cat.{u, u}) :
    IsIso (colimit.post D
      (classifyingSpaceFunctor ⋙ (singularHomologyFunctor (ModuleCat.{u} A) n).obj M)) :=
  classifyingSpace_filteredColimit_homology M n D

/-- `C ↦ Hₙ(BC; M)` preserves all small filtered colimits of small categories. -/
example : PreservesFilteredColimits
    (classifyingSpaceFunctor.{u, u} ⋙ (singularHomologyFunctor (ModuleCat.{u} A) n).obj M) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

variable {D : J ⥤ Cat.{u, u}} {c : Cocone D}

/-- Every homology class of the classifying space of a filtered colimit of categories comes from
the classifying space of a member of the diagram. -/
example (hc : IsColimit c)
    (x : ((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).obj (classifyingSpace c.pt)) :
    ∃ (j : J) (y : ((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).obj
      (classifyingSpace (D.obj j))),
      ((singularHomologyFunctor _ n).obj M).map (c.ι.app j).toFunctor.classifyingSpaceMap y = x :=
  -- The legs of the image cocone are `classifyingSpaceMap`s, by `classifyingSpaceFunctor_map`.
  Concrete.isColimit_exists_rep _
    (isColimitOfPreserves (classifyingSpaceFunctor ⋙ (singularHomologyFunctor _ n).obj M) hc) x

/-- A homology class of the classifying space of a member of a filtered diagram of categories
which vanishes in the classifying space of the colimit already vanishes in the classifying space
of a later member. -/
example (hc : IsColimit c) {j : J}
    (y : ((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).obj (classifyingSpace (D.obj j)))
    (hy : ((singularHomologyFunctor _ n).obj M).map (c.ι.app j).toFunctor.classifyingSpaceMap y =
      0) :
    ∃ (k : J) (f : j ⟶ k),
      ((singularHomologyFunctor _ n).obj M).map (D.map f).toFunctor.classifyingSpaceMap y = 0 := by
  obtain ⟨k, f, g, h⟩ := Concrete.isColimit_exists_of_rep_eq _
    (isColimitOfPreserves (classifyingSpaceFunctor ⋙ (singularHomologyFunctor _ n).obj M) hc)
    y 0 (by rw [map_zero]; exact hy)
  exact ⟨k, f, h.trans (map_zero _)⟩

end TauCeti.Examples
