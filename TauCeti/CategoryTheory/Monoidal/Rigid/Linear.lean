/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# Additivity and linearity of rigid dual functors

The instance `TauCeti.instAdditiveDoubleRightDualFunctor` makes the double right dual functor of a
preadditive monoidal category additive, and `TauCeti.instLinearDoubleRightDualFunctor` makes it
linear over the ground semiring of a linear monoidal category. Rescaling a double-dual structure map
by `r` therefore rescales its composite with its double dual by `r ^ 2`. This turns normalization
into a square-root problem and allows the two signed lifts to be classified for objects with scalar
endomorphisms over an algebraically closed field of characteristic different from two.
The instances use
`TauCeti.doubleRightDualFunctor_map`, `TauCeti.rightAdjointMate_add` and
`TauCeti.rightAdjointMate_smul`.

For right duals `Aᘁ` and `Bᘁ`, Frobenius reciprocity on both sides gives a linear isomorphism
`(Y ⊗ B ⟶ A) ≃ (Aᘁ ⊗ Y ⟶ Bᘁ)` (`TauCeti.tensorHomMateLinearEquiv`). For `Y = 𝟙_ C` it says that
taking right adjoint mates is a linear isomorphism `(X ⟶ Y) ≃ (Yᘁ ⟶ Xᘁ)`
(`TauCeti.rightAdjointMateLinearEquiv`), so the two spaces have the same dimension.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- The double right dual functor is additive in a preadditive monoidal category. -/
instance instAdditiveDoubleRightDualFunctor [Preadditive C] [MonoidalPreadditive C] :
    (doubleRightDualFunctor C).Additive where
  map_add {X Y f g} := by
    have h : (f + g)ᘁᘁ = fᘁᘁ + gᘁᘁ := by simp only [rightAdjointMate_add]
    -- The functor takes a morphism to its double right adjoint mate by definition
    -- (`TauCeti.doubleRightDualFunctor_map`).
    exact h

/-- The double right dual functor is linear in a linear monoidal category. -/
instance instLinearDoubleRightDualFunctor {R : Type*} [Semiring R] [Preadditive C]
    [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C] :
    (doubleRightDualFunctor C).Linear R where
  map_smul {X Y} f r := by
    have h : (r • f)ᘁᘁ = r • fᘁᘁ := by simp only [rightAdjointMate_smul]
    have hmap : r • (doubleRightDualFunctor C).map f = r • fᘁᘁ :=
      congrArg (fun g : (Xᘁ : C)ᘁ ⟶ (Yᘁ : C)ᘁ ↦ r • g) (doubleRightDualFunctor_map f)
    exact (doubleRightDualFunctor_map (r • f)).trans (h.trans hmap.symm)

section Mate

open ExactPairing

variable {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]
  (R : Type*) [Semiring R] [Linear R D] [MonoidalLinear R D]

/-- The mate `Aᘁ ⊗ Y ⟶ Bᘁ` of a morphism `Y ⊗ B ⟶ A`, as a linear isomorphism. It is the composite
of the Frobenius reciprocities `(Y ⊗ B ⟶ A) ≃ (Y ⟶ A ⊗ Bᘁ) ≃ (Aᘁ ⊗ Y ⟶ Bᘁ)`. -/
noncomputable def tensorHomMateLinearEquiv (Y A B : D) [HasRightDual A] [HasRightDual B] :
    (Y ⊗ B ⟶ A) ≃ₗ[R] ((Aᘁ : D) ⊗ Y ⟶ Bᘁ) :=
  (tensorRightHomLinearEquiv R Y B Bᘁ A).trans (tensorLeftHomLinearEquiv R Y A Aᘁ Bᘁ).symm

/-- The mate of `g : Y ⊗ B ⟶ A` inserts the coevaluation of `B`, applies `g`, and evaluates against
`Aᘁ`. -/
theorem tensorHomMateLinearEquiv_apply {Y A B : D} [HasRightDual A] [HasRightDual B]
    (g : Y ⊗ B ⟶ A) :
    tensorHomMateLinearEquiv R Y A B g =
      𝟙 _ ⊗≫ (Aᘁ : D) ◁ Y ◁ η_ B Bᘁ ⊗≫ Aᘁ ◁ g ▷ Bᘁ ⊗≫ ε_ A Aᘁ ▷ Bᘁ ⊗≫ 𝟙 _ := by
  simp only [tensorHomMateLinearEquiv, LinearEquiv.trans_apply, tensorRightHomLinearEquiv_apply,
    tensorLeftHomLinearEquiv_symm_apply, tensorRightHomEquiv, tensorLeftHomEquiv,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

/-- The morphism `Y ⊗ B ⟶ A` whose mate is `g : Aᘁ ⊗ Y ⟶ Bᘁ` inserts the coevaluation of `A`,
applies `g`, and evaluates against `B`. -/
theorem tensorHomMateLinearEquiv_symm_apply {Y A B : D} [HasRightDual A] [HasRightDual B]
    (g : (Aᘁ : D) ⊗ Y ⟶ Bᘁ) :
    (tensorHomMateLinearEquiv R Y A B).symm g =
      𝟙 _ ⊗≫ η_ A Aᘁ ▷ Y ▷ B ⊗≫ A ◁ g ▷ B ⊗≫ A ◁ ε_ B Bᘁ ⊗≫ 𝟙 _ := by
  simp only [tensorHomMateLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, tensorLeftHomLinearEquiv_apply, tensorRightHomLinearEquiv_symm_apply,
    tensorRightHomEquiv, tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

/-- The mate of `g : Y ⊗ B ⟶ A` is the morphism `Aᘁ ⊗ Y ⟶ Bᘁ` which corresponds to the same morphism
`Y ⟶ A ⊗ Bᘁ` as `g`. -/
theorem tensorLeftHomEquiv_tensorHomMateLinearEquiv {Y A B : D} [HasRightDual A] [HasRightDual B]
    (g : Y ⊗ B ⟶ A) :
    tensorLeftHomEquiv Y A Aᘁ Bᘁ (tensorHomMateLinearEquiv R Y A B g) =
      tensorRightHomEquiv Y B Bᘁ A g := by
  simp only [tensorHomMateLinearEquiv, LinearEquiv.trans_apply, tensorRightHomLinearEquiv_apply,
    tensorLeftHomLinearEquiv_symm_apply, Equiv.apply_symm_apply]

variable (X Y : D) [HasRightDual X] [HasRightDual Y]

/-- Taking right adjoint mates, as a linear isomorphism `(X ⟶ Y) ≃ (Yᘁ ⟶ Xᘁ)`. It is the case of the
tensor unit of `TauCeti.tensorHomMateLinearEquiv`. -/
noncomputable def rightAdjointMateLinearEquiv : (X ⟶ Y) ≃ₗ[R] ((Yᘁ : D) ⟶ Xᘁ) :=
  (Linear.homCongr R (λ_ X).symm (Iso.refl Y)).trans <|
    (tensorHomMateLinearEquiv R (𝟙_ D) Y X).trans <|
      Linear.homCongr R (ρ_ (Yᘁ : D)) (Iso.refl Xᘁ)

variable {X Y}

/-- The linear isomorphism `TauCeti.rightAdjointMateLinearEquiv` takes `f` to its right adjoint
mate. -/
@[simp]
theorem rightAdjointMateLinearEquiv_apply (f : X ⟶ Y) :
    rightAdjointMateLinearEquiv R X Y f = fᘁ := by
  simp only [rightAdjointMateLinearEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply,
    tensorHomMateLinearEquiv_apply, rightAdjointMate, Iso.refl_hom, Iso.symm_inv]
  monoidal

/-- The inverse of `TauCeti.rightAdjointMateLinearEquiv` takes `g` to its left adjoint mate, where
`X` and `Y` are the left duals of `Xᘁ` and `Yᘁ`. -/
@[simp]
theorem rightAdjointMateLinearEquiv_symm_apply (g : (Yᘁ : D) ⟶ Xᘁ) :
    (rightAdjointMateLinearEquiv R X Y).symm g = leftAdjointMate g := by
  rw [LinearEquiv.symm_apply_eq, rightAdjointMateLinearEquiv_apply]
  -- `X` is by definition the left dual of `Xᘁ` (`CategoryTheory.leftDual_rightDual`).
  exact (rightAdjointMate_leftAdjointMate g).symm

end Mate

end TauCeti
