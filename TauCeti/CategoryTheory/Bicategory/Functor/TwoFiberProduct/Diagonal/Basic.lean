/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Diagonal

/-!
# The relative diagonal of a strong transformation

For a strong transformation `α : F ⟶ H` of pseudofunctors `LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`, the
relative diagonal `TauCeti.Stack.twoFiberProduct.diagonal α : F ⟶ F ×_H F` is induced by the
identities of `F` and the identity `2`-cell of `α`. Its component over `X` is the diagonal
functor `CategoricalPullback.diag (α.app X)`. When the fibres of `H` are groupoids, the
component of the diagonal over `X` is an equivalence exactly when the component of `α` is fully
faithful (Stacks, Lemma 100.8.4).

## Main declarations

* `TauCeti.Stack.twoFiberProduct.diagonal`: the relative diagonal `F ⟶ twoFiberProduct α α`,
  with `diagonalCompFst` and `diagonalCompSnd` identifying its projections with the identity.
* `TauCeti.Stack.twoFiberProduct.isEquivalence_diagonal_app_iff`: over a groupoid fibre of `H`,
  the component of the diagonal is an equivalence exactly when that of `α` is fully faithful.

## References

* [Stacks Project, Lemma 100.8.4, Tag 04ZZ](https://stacks.math.columbia.edu/tag/04ZZ)
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}} (α : F ⟶ H)

/-- The relative diagonal `F ⟶ F ×_H F` of a strong transformation `α : F ⟶ H`: the morphism
into the 2-fibre product of `α` with itself induced by the identities of `F` and the identity
`2`-cell of `α`. -/
@[expose]
def diagonal : F ⟶ twoFiberProduct α α :=
  lift α α (𝟙 F) (𝟙 F) (Iso.refl _)

/-- The component over `X` of the relative diagonal is the diagonal functor of the component of
`α` into its categorical self-pullback. -/
@[simp]
lemma diagonal_app_toFunctor (X : LocallyDiscrete Cᵒᵖ) :
    ((diagonal α).app X).toFunctor = CategoricalPullback.diag (α.app X).toFunctor :=
  (rfl)

/-- The structure isomorphism of the image of `x` under the relative diagonal is the identity of
the image of `x` under `α`. -/
lemma diagonal_app_obj_iso_hom (X : LocallyDiscrete Cᵒᵖ) (x : F.obj X) :
    (((diagonal α).app X).toFunctor.obj x).iso.hom = 𝟙 ((α.app X).toFunctor.obj x) :=
  (rfl)

/-- The first projection of the relative diagonal is the identity. -/
@[expose]
def diagonalCompFst : diagonal α ≫ fst α α ≅ 𝟙 F :=
  liftCompFst α α (𝟙 F) (𝟙 F) (Iso.refl _)

/-- The second projection of the relative diagonal is the identity. -/
@[expose]
def diagonalCompSnd : diagonal α ≫ snd α α ≅ 𝟙 F :=
  liftCompSnd α α (𝟙 F) (𝟙 F) (Iso.refl _)

/-- When the fibre of `H` over `X` is a groupoid, the component over `X` of the relative diagonal
of `α` is an equivalence exactly when the component of `α` is fully faithful. -/
theorem isEquivalence_diagonal_app_iff (X : LocallyDiscrete Cᵒᵖ) [IsGroupoid (H.obj X)] :
    ((diagonal α).app X).toFunctor.IsEquivalence ↔
      (α.app X).toFunctor.Full ∧ (α.app X).toFunctor.Faithful := by
  rw [diagonal_app_toFunctor]
  exact CategoricalPullback.isEquivalence_diag_iff_of_isGroupoid _

end TauCeti.Stack.twoFiberProduct
