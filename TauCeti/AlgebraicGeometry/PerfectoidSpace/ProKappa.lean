/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Pro.Basic
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Bounded pro-objects

For a category `C` and a cardinal `κ`, `HasKappaSmallPresentation` asks for a small
cofiltered presentation with lifted arrow count strictly below `κ`. The full subcategory
of such pro-objects is `ProKappa`. For a small cofiltered diagram satisfying this bound,
`HasKappaSmallPresentation.of_diagram` gives membership. For any small category,
`lift_mk_lt_of_arrow_bound` gives the same strict bound on the lifted object count.

## References

* Peter Scholze, *Étale cohomology of diamonds*, Proposition 7.10 and the description
  of `Pro_κ` on p. 33, https://arxiv.org/abs/1709.07343.
-/

@[expose] public section

open CategoryTheory Cardinal

namespace TauCeti.PerfectoidSpace

universe v u

variable {C : Type u} [Category.{v} C] {κ : Cardinal.{v + 1}}

/-- A pro-object has a `κ`-small presentation if it is isomorphic to the pro-object
of a small cofiltered diagram whose lifted total arrow count is strictly below `κ`. -/
def HasKappaSmallPresentation (κ : Cardinal.{v + 1}) : ObjectProperty (Pro C) :=
  fun Z ↦ ∃ (I : Type v) (_ : SmallCategory I) (_ : IsCofiltered I) (D : I ⥤ C),
    lift.{v + 1} #(Σ i j : I, i ⟶ j) < κ ∧ Nonempty (Z ≅ Pro.mk D)

/-- The full subcategory of pro-objects admitting a `κ`-small presentation. -/
-- The abbreviation lets the full subcategory instances apply directly.
abbrev ProKappa (κ : Cardinal.{v + 1}) (C : Type u) [Category.{v} C] :=
  (HasKappaSmallPresentation (C := C) κ).FullSubcategory

variable {I : Type v} [SmallCategory I]

/-- A small cofiltered diagram with lifted total arrow count strictly below `κ`
presents an object of `ProKappa κ C`. -/
theorem HasKappaSmallPresentation.of_diagram [IsCofiltered I] (D : I ⥤ C)
    (h : lift.{v + 1} #(Σ i j : I, i ⟶ j) < κ) :
    HasKappaSmallPresentation κ (Pro.mk D) :=
  ⟨I, inferInstance, inferInstance, D, h, ⟨Iso.refl _⟩⟩

/-- If the lifted total arrow count of a small category is strictly below `κ`,
then its lifted object count is strictly below `κ`. -/
theorem lift_mk_lt_of_arrow_bound (h : lift.{v + 1} #(Σ i j : I, i ⟶ j) < κ) :
    lift.{v + 1} #I < κ := by
  let f : I → Σ i j : I, i ⟶ j := fun i ↦ ⟨i, i, 𝟙 i⟩
  have hf : Function.Injective f := fun _ _ e ↦ congrArg Sigma.fst e
  exact lt_of_le_of_lt (lift_le.mpr (mk_le_of_injective hf)) h

end TauCeti.PerfectoidSpace
