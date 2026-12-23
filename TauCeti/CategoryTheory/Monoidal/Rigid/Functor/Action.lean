/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Limits
public import TauCeti.CategoryTheory.Action.Coefficient
public import TauCeti.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.CategoryTheory.Monoidal.Rigid.Endofunctor

/-!
# Exact pairings under monoidal functors to actions

Let `T : C ⥤ Action V Γ` be a strong monoidal functor, so that `Γ` acts on the values of a monoidal
functor from `C` to `V`. For morphisms `a : 𝟙 ⟶ X ⊗ Y` and `b : X ⊗ Y ⟶ 𝟙` of `C`, let `γ₁` act on
`T.obj X` and `γ₂` on `T.obj Y` between the images of `a` and `b`. This gives an endomorphism of
the unit of `V`, `CategoryTheory.Functor.twoLegCoefficient`. The image of `a` is equivariant for the
simultaneous action of `Γ` on both factors only, and so this endomorphism depends only on
`γ₁ * γ₂⁻¹`, and at `γ₁ = γ₂` it is the image of `a ≫ b`.

The case of interest is an exact pairing `(X, Y)` in a braided category, with `a` the coevaluation
and `b` the braiding followed by the evaluation. Their images are the coevaluation of the pairing
`T.mapExactPairing X Y` and the evaluation of the image of the swapped pairing `(Y, X)`
(`CategoryTheory.Functor.twoLegCoefficient_exactPairing`). The composite `a ≫ b` is the dimension
of `X`. If it is multiplication by a scalar `r` and `T` is linear, then `twoLegCoefficient` at
`γ₁ = γ₂` is multiplication by `r` (`CategoryTheory.Functor.twoLegCoefficient_self_eq_smul`).

If `V` is the category of endofunctors of `D`, then the underlying functors of `T.obj X` and
`T.obj Y` are adjoint, and the unit and the counit of the adjunction are equivariant
(`CategoryTheory.Functor.exactPairingAdjunction_unit_comp_ρ` and
`CategoryTheory.Functor.ρ_comp_exactPairingAdjunction_counit`). For the Hecke action on sheaves on
the stack of `G`-bundles, `Γ` is a Weil group, the unit and the counit are the creation and
annihilation of a pair of legs, and `γ₁` and `γ₂` are the monodromies of the two legs.

## Main declarations

* `CategoryTheory.Functor.twoLegCoefficient`: the endomorphism of the unit given by `a`, `b`, `γ₁`
  and `γ₂`.
* `CategoryTheory.Functor.twoLegCoefficient_eq_mul_inv` and
  `CategoryTheory.Functor.twoLegCoefficient_self`: dependence on `γ₁ * γ₂⁻¹`, and the value on the
  diagonal.
* `CategoryTheory.Functor.twoLegCoefficient_eq_coefficient`: `twoLegCoefficient` as a matrix
  coefficient of an external tensor product.
* `CategoryTheory.Functor.twoLegCoefficient_comp_tensorHom` and
  `CategoryTheory.NatTrans.twoLegCoefficient_eq`: naturality in `X`, `Y` and in `T`.
* `CategoryTheory.Functor.exactPairingAdjunction_unit_comp_ρ` and
  `CategoryTheory.Functor.ρ_comp_exactPairingAdjunction_counit`: equivariance of the adjunction of
  an exact pairing.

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

/-- For a strong monoidal functor `T : C ⥤ Action V Γ` and morphisms `a : 𝟙 ⟶ X ⊗ Y` and
`b : X ⊗ Y ⟶ 𝟙`, the endomorphism of the unit of `V` given by the image of `a`, the action of `γ₁`
on `T.obj X` and of `γ₂` on `T.obj Y`, and the image of `b`. -/
def twoLegCoefficient (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C) (γ₁ γ₂ : Γ) : 𝟙_ V ⟶ 𝟙_ V :=
  (ε T ≫ T.map a ≫ δ T X Y).hom ≫
    (((T.obj X).ρ γ₁).asHom ⊗ₘ ((T.obj Y).ρ γ₂).asHom) ≫ (μ T X Y ≫ T.map b ≫ η T).hom

/-- The defining formula of `CategoryTheory.Functor.twoLegCoefficient`. -/
theorem twoLegCoefficient_def (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C) (γ₁ γ₂ : Γ) :
    T.twoLegCoefficient a b γ₁ γ₂ = (ε T ≫ T.map a ≫ δ T X Y).hom ≫
      (((T.obj X).ρ γ₁).asHom ⊗ₘ ((T.obj Y).ρ γ₂).asHom) ≫ (μ T X Y ≫ T.map b ≫ η T).hom :=
  (rfl)

/-- If the same element acts on both factors, then `twoLegCoefficient` is the image of `a ≫ b`. -/
@[simp]
theorem twoLegCoefficient_self (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C) (γ : Γ) :
    T.twoLegCoefficient a b γ γ = (ε T ≫ T.map (a ≫ b) ≫ η T).hom := by
  rw [twoLegCoefficient_def, ← Action.tensor_ρ, Action.ρ_comp_tensorUnit_hom, ← Action.comp_hom]
  simp

/-- `twoLegCoefficient` does not change when `γ₁` and `γ₂` are multiplied on the right by the same
element, because the image of `a` is invariant. -/
theorem twoLegCoefficient_mul_right (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C) (γ₁ γ₂ δ : Γ) :
    T.twoLegCoefficient a b (γ₁ * δ) (γ₂ * δ) = T.twoLegCoefficient a b γ₁ γ₂ := by
  simp only [twoLegCoefficient_def, map_mul, End.mul_asHom, ← tensorHom_comp_tensorHom_assoc,
    ← Action.tensor_ρ (X := T.obj X) (Y := T.obj Y) (g := δ)]
  rw [Action.tensorUnit_hom_comp_ρ_assoc]

/-- `twoLegCoefficient` does not change when `γ₁` and `γ₂` are multiplied on the left by the same
element, because the image of `b` is invariant. -/
theorem twoLegCoefficient_mul_left (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C) (γ₁ γ₂ δ : Γ) :
    T.twoLegCoefficient a b (δ * γ₁) (δ * γ₂) = T.twoLegCoefficient a b γ₁ γ₂ := by
  simp only [twoLegCoefficient_def, map_mul, End.mul_asHom, ← tensorHom_comp_tensorHom_assoc,
    ← Action.tensor_ρ (X := T.obj X) (Y := T.obj Y) (g := δ)]
  rw [Action.ρ_comp_tensorUnit_hom]

/-- Morphisms `f : X ⟶ X'` and `g : Y ⟶ Y'` can be moved from `a` to `b`. -/
theorem twoLegCoefficient_comp_tensorHom {X' Y' : C} (a : 𝟙_ C ⟶ X ⊗ Y) (f : X ⟶ X') (g : Y ⟶ Y')
    (b : X' ⊗ Y' ⟶ 𝟙_ C) (γ₁ γ₂ : Γ) :
    T.twoLegCoefficient (a ≫ (f ⊗ₘ g)) b γ₁ γ₂ = T.twoLegCoefficient a ((f ⊗ₘ g) ≫ b) γ₁ γ₂ := by
  simp only [twoLegCoefficient_def, map_comp, Category.assoc, ← δ_natural, ← μ_natural_assoc,
    Action.comp_hom, Action.tensorHom_hom, tensorHom_comp_tensorHom_assoc, Action.Hom.comm]

/-- For `X = Y = 𝟙_ C`, both `γ₁` and `γ₂` act trivially, so `twoLegCoefficient` is the image of
`a ≫ b` for all `γ₁` and `γ₂`. -/
theorem twoLegCoefficient_tensorUnit (a : 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) (b : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C) (γ₁ γ₂ : Γ) :
    T.twoLegCoefficient a b γ₁ γ₂ = (ε T ≫ T.map (a ≫ b) ≫ η T).hom := by
  have h (γ : Γ) : ((T.obj (𝟙_ C)).ρ γ).asHom = 𝟙 _ := by
    -- The unit comparison is invariant, and it is an isomorphism.
    have : IsIso (ε T).hom := inferInstanceAs (IsIso ((Action.forget V Γ).map (ε T)))
    rw [← cancel_epi (ε T).hom, Action.tensorUnit_hom_comp_ρ, Category.comp_id]
  rw [← T.twoLegCoefficient_self a b 1, twoLegCoefficient_def, twoLegCoefficient_def]
  simp only [h]

/-- If `a ≫ b` is multiplication by a scalar `r` and `T` is linear, then `twoLegCoefficient` on the
diagonal is multiplication by `r`. For an exact pairing, `r` is the dimension of `X`. -/
theorem twoLegCoefficient_self_eq_smul {R : Type*} [Semiring R] [Preadditive C]
    [CategoryTheory.Linear R C] [Preadditive V] [CategoryTheory.Linear R V] [T.Linear R]
    {a : 𝟙_ C ⟶ X ⊗ Y} {b : X ⊗ Y ⟶ 𝟙_ C} {r : R} (h : a ≫ b = r • 𝟙 (𝟙_ C)) (γ : Γ) :
    T.twoLegCoefficient a b γ γ = r • 𝟙 (𝟙_ V) := by
  rw [twoLegCoefficient_self, h, T.map_smul, Linear.smul_comp, Linear.comp_smul]
  simp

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

section Group

variable {Γ : Type*} [Group Γ] (T : C ⥤ Action V Γ) [T.Monoidal] {X Y : C}
  (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C)

/-- `twoLegCoefficient` depends only on `γ₁ * γ₂⁻¹`: the image of `a` absorbs the simultaneous
action of `γ₂` on both factors. -/
theorem twoLegCoefficient_eq_mul_inv (γ₁ γ₂ : Γ) :
    T.twoLegCoefficient a b γ₁ γ₂ = T.twoLegCoefficient a b (γ₁ * γ₂⁻¹) 1 := by
  simpa using T.twoLegCoefficient_mul_right a b (γ₁ * γ₂⁻¹) 1 γ₂

/-- `twoLegCoefficient` does not change when `γ₁` and `γ₂` are conjugated by the same element. -/
theorem twoLegCoefficient_conj (γ₁ γ₂ δ : Γ) :
    T.twoLegCoefficient a b (δ * γ₁ * δ⁻¹) (δ * γ₂ * δ⁻¹) = T.twoLegCoefficient a b γ₁ γ₂ := by
  rw [twoLegCoefficient_mul_right, twoLegCoefficient_mul_left]

end Group

section External

variable {I G : Type*} [Monoid G] (T : C ⥤ Action V (I → G)) [T.Monoidal] {X Y : C}

/-- For an action of `I → G`, `twoLegCoefficient` is the matrix coefficient, at the element
`Sum.elim γ₁ γ₂` of `I ⊕ I → G`, of the external tensor product of `T.obj X` and `T.obj Y`. -/
theorem twoLegCoefficient_eq_coefficient (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C) (γ₁ γ₂ : I → G) :
    T.twoLegCoefficient a b γ₁ γ₂ =
      (Action.externalProduct (T.obj X) (T.obj Y)).coefficient (ε T ≫ T.map a ≫ δ T X Y).hom
        (μ T X Y ≫ T.map b ≫ η T).hom (Sum.elim γ₁ γ₂) := by
  have h := Action.externalProduct_ρ (T.obj X) (T.obj Y) (Sum.elim γ₁ γ₂)
  rw [Sum.elim_comp_inl, Sum.elim_comp_inr] at h
  rw [twoLegCoefficient_def, ← h]
  -- The external tensor product has the underlying object of `T.obj X ⊗ T.obj Y`.
  exact (Action.coefficient_def (Action.externalProduct (T.obj X) (T.obj Y)) _ _ _).symm

end External

/-! ### Equivariance of the adjunction of an exact pairing -/

section Adjunction

attribute [local instance] endofunctorMonoidalCategory

variable {D : Type*} [Category* D] {Γ : Type*} [Monoid Γ] (T : C ⥤ Action (D ⥤ D) Γ) [T.Monoidal]
  (X Y : C) [ExactPairing X Y]

/-- For a strong monoidal functor `T` to endofunctors with an action of `Γ`, the unit of the
adjunction of an exact pairing underlies the coevaluation of the image pairing. -/
theorem exactPairingAdjunction_comp_forget_unit :
    ((T ⋙ Action.forget _ _).exactPairingAdjunction X Y).unit =
      (ε T ≫ T.map (η_ X Y) ≫ δ T X Y).hom := by
  rw [exactPairingAdjunction_unit]
  simp

/-- For a strong monoidal functor `T` to endofunctors with an action of `Γ`, the counit of the
adjunction of an exact pairing underlies the evaluation of the image pairing. -/
theorem exactPairingAdjunction_comp_forget_counit :
    ((T ⋙ Action.forget _ _).exactPairingAdjunction X Y).counit =
      (μ T Y X ≫ T.map (ε_ X Y) ≫ η T).hom := by
  rw [exactPairingAdjunction_counit]
  simp

/-- The unit of the adjunction of an exact pairing `(X, Y)` is invariant under the simultaneous
action of `Γ` on the functors underlying `T.obj X` and `T.obj Y`. -/
@[reassoc]
theorem exactPairingAdjunction_unit_comp_ρ (γ : Γ) :
    ((T ⋙ Action.forget _ _).exactPairingAdjunction X Y).unit ≫
        (((T.obj X).ρ γ).asHom ◫ ((T.obj Y).ρ γ).asHom) =
      ((T ⋙ Action.forget _ _).exactPairingAdjunction X Y).unit := by
  rw [exactPairingAdjunction_comp_forget_unit]
  -- In endofunctors `⊗ₘ` is horizontal composition, so this is the action on `T.obj X ⊗ T.obj Y`.
  exact Action.tensorUnit_hom_comp_ρ (ε T ≫ T.map (η_ X Y) ≫ δ T X Y) γ

/-- The counit of the adjunction of an exact pairing `(X, Y)` is invariant under the simultaneous
action of `Γ` on the functors underlying `T.obj Y` and `T.obj X`. -/
@[reassoc]
theorem ρ_comp_exactPairingAdjunction_counit (γ : Γ) :
    (((T.obj Y).ρ γ).asHom ◫ ((T.obj X).ρ γ).asHom) ≫
        ((T ⋙ Action.forget _ _).exactPairingAdjunction X Y).counit =
      ((T ⋙ Action.forget _ _).exactPairingAdjunction X Y).counit := by
  rw [exactPairingAdjunction_comp_forget_counit]
  -- In endofunctors `⊗ₘ` is horizontal composition, so this is the action on `T.obj Y ⊗ T.obj X`.
  exact Action.ρ_comp_tensorUnit_hom (μ T Y X ≫ T.map (ε_ X Y) ≫ η T) γ

end Adjunction

end Functor

/-- `twoLegCoefficient` is natural in the functor: it is the same for two strong monoidal functors
related by a monoidal natural transformation. -/
theorem NatTrans.twoLegCoefficient_eq {C : Type*} [Category* C] [MonoidalCategory C] {V : Type*}
    [Category* V] [MonoidalCategory V] {Γ : Type*} [Monoid Γ] {T T' : C ⥤ Action V Γ} [T.Monoidal]
    [T'.Monoidal] (τ : T ⟶ T') [τ.IsMonoidal] {X Y : C} (a : 𝟙_ C ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ C)
    (γ₁ γ₂ : Γ) : T.twoLegCoefficient a b γ₁ γ₂ = T'.twoLegCoefficient a b γ₁ γ₂ := by
  simp only [Functor.twoLegCoefficient_def]
  rw [← NatTrans.tensorHom_app_comp_μ_map_comp_η τ b,
    ← NatTrans.ε_map_comp_δ_comp_tensorHom_app τ a]
  simp only [Action.comp_hom, Action.tensorHom_hom, Category.assoc, tensorHom_comp_tensorHom_assoc,
    Action.Hom.comm]

end CategoryTheory
