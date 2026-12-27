/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# Cohomology of compatible truncation towers

In the derived category of an abelian category, suppose stage `n` lies in degrees at least
`-n` and the transition from stage `n + 1` induces an isomorphism after truncating its source
at `-n`. Then the cohomology tower in degree `m` is eventually constant at `(-m).toNat`.

## References

* Bhatt and Scholze, *The pro-étale topology for schemes*, Proposition 3.3.3.
-/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Functor

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

open DerivedCategory TStructure

/-- For a compatible truncation tower, all transitions in degree `m` to stages
`n ≥ max(0, -m)` are isomorphisms. -/
theorem isEventuallyConstantTo_comp_homologyFunctor_of_isIso_descTruncGE
    (F : ℕᵒᵖ ⥤ DerivedCategory C) [∀ n : ℕ, t.IsGE (F.obj (op n)) (-(n : ℤ))]
    (h : ∀ n : ℕ, IsIso (t.descTruncGE (F.map (homOfLE (Order.le_succ n)).op) (-(n : ℤ))))
    (m : ℤ) : (F ⋙ homologyFunctor C m).IsEventuallyConstantTo (op (-m).toNat) := by
  apply Functor.isEventuallyConstantTo_of_isIso_map_succ
  intro n hn
  have hnm : -(n : ℤ) ≤ m := by omega
  have := isIso_homologyFunctor_map_truncGEπ_app (F.obj (op (Order.succ n))) hnm
  have := h n
  rw [Functor.comp_map, ← t.π_descTruncGE (F.map (homOfLE (Order.le_succ n)).op) (-(n : ℤ)),
    Functor.map_comp]
  infer_instance

end CategoryTheory.Functor
