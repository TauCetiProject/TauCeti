/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TruncationTower
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda

/-!
# Uniform stabilization of truncation cohomology on a site

Under the vanishing hypothesis of
`DerivedCategory.isIso_shift_map_postnikovTower_obj_map_of_cohomologyBound`,
the cohomology of canonical truncations stabilizes uniformly over a family of site objects.

## References

* Stacks Project, Lemma 21.23.7 (Tag 0D6M).
-/

public section

universe u v w w'

namespace TauCeti.CategoryTheory

open _root_.CategoryTheory Limits _root_.DerivedCategory _root_.DerivedCategory.TStructure
open TauCeti.DerivedCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasDerivedCategory.{w'} (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- For a complex `E` of abelian sheaves, suppose that over `V` the
cohomology of the sheaf `Hʲ(E)` vanishes in degrees `p > b (p + j)`. Then for every
`n ≥ TauCeti.DerivedCategory.truncationCohomologyBound b m`, the Postnikov tower
transition from stage `n + 1` to stage `n`
induces isomorphisms on cohomology over `V` in degrees `m - 1` and `m`.
For a family of objects, apply the theorem at each member with the same bound. -/
theorem isIso_shift_map_postnikovTower_obj_map_of_isZero_sheafH'
    (V : C)
    (E : DerivedCategory (Sheaf J AddCommGrpCat.{v})) (b : ℤ → ℤ) (m : ℤ)
    (hvan : ∀ (p : ℕ) (j : ℤ), b (p + j) < p →
      IsZero (Sheaf.H'.{w} ((homologyFunctor _ j).obj E) p V))
    (n : ℕ) (hn : truncationCohomologyBound b m ≤ n) :
    let F := preadditiveCoyoneda.obj (Opposite.op ((singleFunctor _ 0).obj
      ((freeYonedaSheafFunctor J).obj V)))
    let f := (t.postnikovTower.obj E).map (homOfLE (Order.le_succ n)).op
    IsIso ((F.shift (m - 1)).map f) ∧ IsIso ((F.shift m).map f) := by
  refine DerivedCategory.isIso_shift_map_postnikovTower_obj_map_of_cohomologyBound
    ((freeYonedaSheafFunctor J).obj V) E b m ?_ n hn
  intro p k h
  have hv := hvan p k h
  rw [sheafH'_eq] at hv
  exact hv

end TauCeti.CategoryTheory
