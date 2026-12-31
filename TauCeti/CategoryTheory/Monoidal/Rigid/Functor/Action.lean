/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Action.Coefficient
public import TauCeti.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.CategoryTheory.Monoidal.Rigid.Endofunctor

/-!
# Exact pairings under monoidal functors to actions

Let `T : C ⥤ Action V Γ` be a strong monoidal functor, so that `Γ` acts on the values of a monoidal
functor from `C` to `V`. For morphisms `a : 𝟙 ⟶ X ⊗ Y` and `b : X ⊗ Y ⟶ 𝟙` of `C`, the endomorphism
`CategoryTheory.Functor.twoLegCoefficient` of the unit of `V` is given by the action of `γ₁` on
`T.obj X` and of `γ₂` on `T.obj Y` between the images of `a` and `b`.

The case of interest is an exact pairing `(X, Y)` in a braided category, with `a` the coevaluation
and `b` the braiding followed by the evaluation. Their images are the coevaluation of the pairing
`T.mapExactPairing X Y` and the evaluation of the image of the swapped pairing `(Y, X)`
(`CategoryTheory.Functor.twoLegCoefficient_exactPairing`). The image of the composite `a ≫ b` is the
value of `twoLegCoefficient` at `γ₁ = γ₂` (`CategoryTheory.Functor.twoLegCoefficient_self`). For
`Y = Xᘁ` in a symmetric rigid category with its canonical pivotal structure, such as the category of
finite-dimensional vector spaces, `a ≫ b` is the dimension of `X`, that is, the trace of `𝟙 X`
(`TauCeti.trace_eq_braiding`).

If `V` is the category of endofunctors of `D`, then the underlying functors of `T.obj X` and
`T.obj Y` are adjoint, and the unit and the counit of the adjunction are equivariant
(`CategoryTheory.Functor.exactPairingAdjunction_unit_comp_ρ` and
`CategoryTheory.Functor.ρ_comp_exactPairingAdjunction_counit`). For the Hecke action on sheaves on
the stack of `G`-bundles, `Γ` is a Weil group, the unit and the counit are the creation and
annihilation of a pair of legs, and `γ₁` and `γ₂` are the monodromies of the two legs.

## Main declarations

* `CategoryTheory.Functor.twoLegCoefficient_exactPairing`: `twoLegCoefficient` of the coevaluation
  and the braided evaluation of an exact pairing.
* `CategoryTheory.Functor.exactPairingAdjunction_unit_comp_ρ` and
  `CategoryTheory.Functor.ρ_comp_exactPairingAdjunction_counit`: equivariance of the adjunction of
  an exact pairing.
* `CategoryTheory.Functor.exactPairingSwapAdjunction_unit_comp_ρ` and
  `CategoryTheory.Functor.ρ_comp_exactPairingSwapAdjunction_counit`: equivariance of the adjunction
  in the other direction, for braided `C`.
* `CategoryTheory.Functor.twoLegCoefficient_exactPairing_eq_unit_comp_ρ_comp_counit`:
  `twoLegCoefficient` as the composite of the unit of one adjunction, the horizontal composite of
  the actions of `γ₁` and `γ₂`, and the counit of the other adjunction.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Theorem IX.2.2, Definition VIII.4.2 and Proposition IX.6.5.
-/

public section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

namespace CategoryTheory

namespace Functor

variable {C : Type*} [Category* C] [MonoidalCategory C] {V : Type*} [Category* V]
  [MonoidalCategory V]

section Monoid

variable {Γ : Type*} [Monoid Γ] (T : C ⥤ Action V Γ) [T.Monoidal] {X Y : C}

/-- For an exact pairing `(X, Y)` in a braided category, `twoLegCoefficient` of the coevaluation and
the braided evaluation is formed from the coevaluation of the image of `(X, Y)` and the evaluation
of the image of the swapped pairing `(Y, X)`. -/
theorem twoLegCoefficient_exactPairing [BraidedCategory C] [ExactPairing X Y] (γ₁ γ₂ : Γ) :
    T.twoLegCoefficient (η_ X Y) ((β_ X Y).hom ≫ ε_ X Y) γ₁ γ₂ =
      (@ExactPairing.coevaluation _ _ _ (T.obj X) (T.obj Y) (T.mapExactPairing X Y)).hom ≫
        (((T.obj X).ρ γ₁).asHom ⊗ₘ ((T.obj Y).ρ γ₂).asHom) ≫
          (@ExactPairing.evaluation _ _ _ (T.obj Y) (T.obj X)
            (letI := BraidedCategory.exactPairing_swap X Y; T.mapExactPairing Y X)).hom := by
  rw [mapExactPairing_coevaluation, mapExactPairing_evaluation,
    TauCeti.exactPairing_swap_evaluation, twoLegCoefficient_def]

end Monoid

/-! ### Equivariance of the adjunction of an exact pairing -/

section Adjunction

attribute [local instance] endofunctorMonoidalCategory

variable {D : Type*} [Category* D] {Γ : Type*} [Monoid Γ] (T : C ⥤ Action (D ⥤ D) Γ) [T.Monoidal]
  (X Y : C) [ExactPairing X Y]

/-- For a strong monoidal functor `T` to endofunctors with an action of `Γ`, the unit of the
adjunction of an exact pairing underlies the coevaluation of the image pairing. -/
theorem comp_forget_exactPairingAdjunction_unit :
    ((T ⋙ Action.forget _ _).exactPairingAdjunction X Y).unit =
      (ε T ≫ T.map (η_ X Y) ≫ δ T X Y).hom := by
  rw [exactPairingAdjunction_unit]
  simp

/-- For a strong monoidal functor `T` to endofunctors with an action of `Γ`, the counit of the
adjunction of an exact pairing underlies the evaluation of the image pairing. -/
theorem comp_forget_exactPairingAdjunction_counit :
    ((T ⋙ Action.forget _ _).exactPairingAdjunction X Y).counit =
      (μ T Y X ≫ T.map (ε_ X Y) ≫ η T).hom := by
  rw [exactPairingAdjunction_counit]
  simp

/-- For braided `C`, the unit of the adjunction `T.obj Y ⊣ T.obj X` of an exact pairing `(X, Y)`
underlies the image of the coevaluation followed by the inverse braiding. -/
theorem comp_forget_exactPairingSwapAdjunction_unit [BraidedCategory C] :
    ((T ⋙ Action.forget _ _).exactPairingSwapAdjunction X Y).unit =
      (ε T ≫ T.map (η_ X Y ≫ (β_ Y X).inv) ≫ δ T Y X).hom := by
  let := BraidedCategory.exactPairing_swap X Y
  simpa only [exactPairingSwapAdjunction_unit, exactPairingAdjunction_unit,
    TauCeti.exactPairing_swap_coevaluation] using T.comp_forget_exactPairingAdjunction_unit Y X

/-- For braided `C`, the counit of the adjunction `T.obj Y ⊣ T.obj X` of an exact pairing `(X, Y)`
underlies the image of the braiding followed by the evaluation. -/
theorem comp_forget_exactPairingSwapAdjunction_counit [BraidedCategory C] :
    ((T ⋙ Action.forget _ _).exactPairingSwapAdjunction X Y).counit =
      (μ T X Y ≫ T.map ((β_ X Y).hom ≫ ε_ X Y) ≫ η T).hom := by
  let := BraidedCategory.exactPairing_swap X Y
  simpa only [exactPairingSwapAdjunction_counit, exactPairingAdjunction_counit,
    TauCeti.exactPairing_swap_evaluation] using T.comp_forget_exactPairingAdjunction_counit Y X

/-- The unit of the adjunction of an exact pairing `(X, Y)` is invariant under the simultaneous
action of `Γ` on the functors underlying `T.obj X` and `T.obj Y`. -/
@[reassoc]
theorem exactPairingAdjunction_unit_comp_ρ (γ : Γ) :
    ((T ⋙ Action.forget _ _).exactPairingAdjunction X Y).unit ≫
        (((T.obj X).ρ γ).asHom ◫ ((T.obj Y).ρ γ).asHom) =
      ((T ⋙ Action.forget _ _).exactPairingAdjunction X Y).unit := by
  rw [comp_forget_exactPairingAdjunction_unit]
  -- In endofunctors `⊗ₘ` is horizontal composition, so this is the action on `T.obj X ⊗ T.obj Y`.
  exact Action.tensorUnit_hom_comp_ρ (ε T ≫ T.map (η_ X Y) ≫ δ T X Y) γ

/-- The counit of the adjunction of an exact pairing `(X, Y)` is invariant under the simultaneous
action of `Γ` on the functors underlying `T.obj Y` and `T.obj X`. -/
@[reassoc]
theorem ρ_comp_exactPairingAdjunction_counit (γ : Γ) :
    (((T.obj Y).ρ γ).asHom ◫ ((T.obj X).ρ γ).asHom) ≫
        ((T ⋙ Action.forget _ _).exactPairingAdjunction X Y).counit =
      ((T ⋙ Action.forget _ _).exactPairingAdjunction X Y).counit := by
  rw [comp_forget_exactPairingAdjunction_counit]
  -- In endofunctors `⊗ₘ` is horizontal composition, so this is the action on `T.obj Y ⊗ T.obj X`.
  exact Action.ρ_comp_tensorUnit_hom (μ T Y X ≫ T.map (ε_ X Y) ≫ η T) γ

/-- For braided `C`, the unit of the adjunction `T.obj Y ⊣ T.obj X` of an exact pairing `(X, Y)` is
invariant under the simultaneous action of `Γ` on the functors underlying `T.obj Y` and
`T.obj X`. -/
@[reassoc]
theorem exactPairingSwapAdjunction_unit_comp_ρ [BraidedCategory C] (γ : Γ) :
    ((T ⋙ Action.forget _ _).exactPairingSwapAdjunction X Y).unit ≫
        (((T.obj Y).ρ γ).asHom ◫ ((T.obj X).ρ γ).asHom) =
      ((T ⋙ Action.forget _ _).exactPairingSwapAdjunction X Y).unit := by
  let := BraidedCategory.exactPairing_swap X Y
  simpa only [comp_forget_exactPairingSwapAdjunction_unit, comp_forget_exactPairingAdjunction_unit,
    TauCeti.exactPairing_swap_coevaluation] using T.exactPairingAdjunction_unit_comp_ρ Y X γ

/-- For braided `C`, the counit of the adjunction `T.obj Y ⊣ T.obj X` of an exact pairing `(X, Y)`
is invariant under the simultaneous action of `Γ` on the functors underlying `T.obj X` and
`T.obj Y`. -/
@[reassoc]
theorem ρ_comp_exactPairingSwapAdjunction_counit [BraidedCategory C] (γ : Γ) :
    (((T.obj X).ρ γ).asHom ◫ ((T.obj Y).ρ γ).asHom) ≫
        ((T ⋙ Action.forget _ _).exactPairingSwapAdjunction X Y).counit =
      ((T ⋙ Action.forget _ _).exactPairingSwapAdjunction X Y).counit := by
  let := BraidedCategory.exactPairing_swap X Y
  simpa only [comp_forget_exactPairingSwapAdjunction_counit,
    comp_forget_exactPairingAdjunction_counit, TauCeti.exactPairing_swap_evaluation] using
    T.ρ_comp_exactPairingAdjunction_counit Y X γ

/-- For braided `C`, an exact pairing `(X, Y)` gives adjunctions between `T.obj X` and `T.obj Y` in
both directions. The unit of the first, the action of `γ₁` on `T.obj X` and of `γ₂` on `T.obj Y`,
and the counit of the second compose to `twoLegCoefficient`. -/
theorem twoLegCoefficient_exactPairing_eq_unit_comp_ρ_comp_counit [BraidedCategory C]
    (γ₁ γ₂ : Γ) :
    T.twoLegCoefficient (η_ X Y) ((β_ X Y).hom ≫ ε_ X Y) γ₁ γ₂ =
      ((T ⋙ Action.forget _ _).exactPairingAdjunction X Y).unit ≫
        (((T.obj X).ρ γ₁).asHom ◫ ((T.obj Y).ρ γ₂).asHom) ≫
          ((T ⋙ Action.forget _ _).exactPairingSwapAdjunction X Y).counit := by
  rw [comp_forget_exactPairingAdjunction_unit, comp_forget_exactPairingSwapAdjunction_counit,
    twoLegCoefficient_def]
  -- In endofunctors `⊗ₘ` is horizontal composition.
  rfl

end Adjunction

end Functor

end CategoryTheory
