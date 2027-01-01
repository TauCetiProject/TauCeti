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

The linear mate `(U ⊗ B ⟶ A) ≃ (Aᘁ ⊗ U ⟶ Bᘁ)` is related to the right adjoint mate and the
comparison `(U ⊗ B)ᘁ ≅ Bᘁ ⊗ Uᘁ` by `TauCeti.tensorRightHomEquiv_tensorHomMateLinearEquiv`.

The instances use
`TauCeti.doubleRightDualFunctor_map`, `TauCeti.rightAdjointMate_add` and
`TauCeti.rightAdjointMate_smul`.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

section Mate

open ExactPairing

variable {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]

/-- Transposing `tensorHomMateLinearEquiv k U A B g : Aᘁ ⊗ U ⟶ Bᘁ` along `tensorRightHomEquiv`
recovers the right adjoint mate `gᘁ` followed by `(rightDualTensorIso U B).hom`. -/
theorem tensorRightHomEquiv_tensorHomMateLinearEquiv (k : Type*) [Semiring k] [Linear k D]
    [MonoidalLinear k D] {U A B : D} [HasRightDual U] [HasRightDual A] [HasRightDual B]
    [HasRightDual (U ⊗ B)] (g : U ⊗ B ⟶ A) :
    tensorRightHomEquiv Aᘁ U Uᘁ Bᘁ (tensorHomMateLinearEquiv k U A B g) =
      gᘁ ≫ (rightDualTensorIso U B).hom := by
  apply (tensorRightHomEquiv Aᘁ U Uᘁ Bᘁ).symm.injective
  rw [Equiv.symm_apply_apply]
  refine ExactPairing.rightHom_ext (X := B) ?_
  rw [tensorHomMateLinearEquiv_whiskerRight_evaluation]
  symm
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  calc _ = (α_ (Aᘁ : D) U B).hom ≫
            ((gᘁ ≫ (rightDualTensorIso U B).hom) ▷ (U ⊗ B) ≫ ε_ (U ⊗ B) (Bᘁ ⊗ Uᘁ)) := by
          rw [ExactPairing.tensor_evaluation]
          simp only [comp_whiskerRight, Category.assoc]
          monoidal
    _ = (α_ (Aᘁ : D) U B).hom ≫ Aᘁ ◁ g ≫ ε_ A Aᘁ := by
          rw [comp_whiskerRight_assoc, rightDualTensorIso_hom_whiskerRight_evaluation,
            rightAdjointMate_comp_evaluation]

end Mate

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

end TauCeti
