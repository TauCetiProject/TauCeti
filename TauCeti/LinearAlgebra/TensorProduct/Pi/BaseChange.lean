/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar extension and reindexing of finite coordinate modules

`piBaseChangeEquiv` combines `piScalarRight` with reindexing along `e : ι ≃ κ` to compare
coordinate presentations of projective spaces after a change of coefficients in
`Proj.symmetricAlgebraPiBaseChangeMap`.
-/

public section

open scoped TensorProduct

namespace TensorProduct

universe u v w

/-- Extend coefficients of a finite coordinate module and reindex along an equivalence. -/
noncomputable def piBaseChangeEquiv {R₀ : Type u} {R₁ : Type w}
    [CommSemiring R₀] [CommSemiring R₁] [Algebra R₀ R₁] (ι κ : Type v) [Finite ι] (e : ι ≃ κ) :
    R₁ ⊗[R₀] (ι → R₀) ≃ₗ[R₁] (κ → R₁) := by
  classical
  let := Fintype.ofFinite ι
  exact (TensorProduct.piScalarRight R₀ R₁ R₁ ι).trans
    (LinearEquiv.piCongrLeft' R₁ (fun _ ↦ R₁) e)

@[simp]
theorem piBaseChangeEquiv_tmul_apply {R₀ : Type u} {R₁ : Type w}
    [CommSemiring R₀] [CommSemiring R₁] [Algebra R₀ R₁] {ι κ : Type v} [Finite ι] (e : ι ≃ κ)
    (r : R₁) (v : ι → R₀) (k : κ) :
    piBaseChangeEquiv ι κ e (r ⊗ₜ[R₀] v) k = r * algebraMap R₀ R₁ (v (e.symm k)) := by
  simp [piBaseChangeEquiv, LinearEquiv.piCongrLeft', Equiv.piCongrLeft',
    _root_.Algebra.smul_def, mul_comm]

/-- Reindexing by the identity recovers the scalar extension of the coordinate module. -/
@[simp] theorem piBaseChangeEquiv_refl (R₀ R₁ : Type*) [CommSemiring R₀] [CommSemiring R₁]
    [Algebra R₀ R₁] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    piBaseChangeEquiv (R₀ := R₀) (R₁ := R₁) ι ι (Equiv.refl _) =
      piScalarRight R₀ R₁ R₁ ι := by
  ext x i
  induction x using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | tmul r v => simp [piScalarRightHom_tmul, _root_.Algebra.smul_def, mul_comm]

open AlgebraTensorModule in
/-- Extending scalars in two stages and then reading the coordinates gives the same
map as cancelling the intermediate extension before reading the coordinates. -/
theorem piScalarRight_comp_baseChange_piScalarRight (R S T ι : Type*)
    [CommSemiring R] [CommSemiring S] [CommSemiring T] [Algebra R S] [Algebra S T]
    [Algebra R T] [IsScalarTower R S T] [Fintype ι] [DecidableEq ι] :
    (piScalarRight S T T ι).toLinearMap.comp
        ((piScalarRight R S S ι).toLinearMap.baseChange T) =
      (piScalarRight R T T ι).toLinearMap.comp
        (cancelBaseChange R S T T (ι → R)).toLinearMap := by
  apply AlgebraTensorModule.ext
  intro c x
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
    piScalarRight_tmul_eq_smul, cancelBaseChange_tmul_eq_smul_rTensor, map_smul,
    piScalarRight_rTensor S]
  rfl

end TensorProduct
