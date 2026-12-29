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

Under the vanishing hypothesis of `isIso_shift_map_natTransTruncGEOfLE_app_of_cohomologyBound`,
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

/-- For a complex `E` of abelian sheaves, suppose that over every member `V i` the
cohomology of the sheaf `Hʲ(E)` vanishes in degrees `p > b (p + j)`. Then for every
`n ≥ TauCeti.DerivedCategory.truncationCohomologyBound b m`, the canonical
transition from `-n-1` to `-n`
induces isomorphisms on cohomology over `V i` in degrees `m - 1` and `m`, uniformly in `i`.
The family need not cover, since the argument applies separately to each member. -/
theorem isIso_shift_map_natTransTruncGEOfLE_app_of_cohomologyBound
    {ι : Type*} (V : ι → C)
    (E : DerivedCategory (Sheaf J AddCommGrpCat.{v})) (b : ℤ → ℤ) (m : ℤ)
    (hvan : ∀ i (p : ℕ) (j : ℤ), b (p + j) < p →
      IsZero (Sheaf.H'.{w} ((homologyFunctor _ j).obj E) p (V i)))
    (n : ℕ) (hn : truncationCohomologyBound b m ≤ n) (i : ι) :
    let F := preadditiveCoyoneda.obj (Opposite.op ((singleFunctor _ 0).obj
      ((freeYonedaSheafFunctor J).obj (V i))))
    let f := (t.natTransTruncGEOfLE (-(n : ℤ) - 1) (-(n : ℤ) - 1 + 1) (by omega)).app E
    IsIso ((F.shift (m - 1)).map f) ∧ IsIso ((F.shift m).map f) := by
  refine _root_.DerivedCategory.isIso_shift_map_natTransTruncGEOfLE_app_of_cohomologyBound
    (fun j ↦ (freeYonedaSheafFunctor J).obj (V j)) E b m ?_ n hn i
  intro j p k h
  have hv := hvan j p k h
  rw [sheafH'_eq] at hv
  exact hv

end TauCeti.CategoryTheory
