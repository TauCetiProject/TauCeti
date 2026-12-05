/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange
public import TauCeti.LinearAlgebra.Determinant.SMul.ProdRing

/-!
# The determinant of a scalar action after base change, over a product of rings

Let `V₁` be an `E₁`-module and `V₂` an `E₂`-module, both free of the same finite rank and with a
commuting action of a commutative `F`-algebra `k`, so that `E₁ × E₂` acts on `V₁ × V₂`
componentwise (`TauCeti.prodModule`) and `V₁ × V₂` is free over it. After base change to a
commutative `F`-algebra `R`, the determinant of the scalar action is computed componentwise: for
`a ∈ k ⊗_F R`, under `(E₁ × E₂) ⊗_F R ≃ (E₁ ⊗_F R) × (E₂ ⊗_F R)` (Mathlib's
`TensorProduct.prodLeft`),

`det_{(E₁ × E₂) ⊗ R}(a | V₁ × V₂) = (det_{E₁ ⊗ R}(a | V₁), det_{E₂ ⊗ R}(a | V₂))`

(`TauCeti.prodLeft_smulDetBaseChange_prodModule`). On `R = F` and `a ⊗ 1` this is
`TauCeti.smulDet_prodModule`. In the basis `1 ⊗ (b₁ i, b₂ i)`, the map `fst ⊗ id` sends the
matrix of `a` to its matrix on `V₁` in the basis `1 ⊗ b₁ i`, and likewise for `snd ⊗ id`.

## Main results

* `TauCeti.isScalarTower_prodModule`: the componentwise action of `E₁ × E₂` is compatible with
  the actions of `F`.
* `TauCeti.map_fst_smulDetBaseChange_prodModule`, `TauCeti.map_snd_smulDetBaseChange_prodModule`:
  the components of the determinant after base change on `V₁ × V₂`.
* `TauCeti.prodLeft_smulDetBaseChange_prodModule`: the determinant after base change is computed
  componentwise.
-/

public section

open scoped TensorProduct

attribute [local instance] TauCeti.prodModule TauCeti.smulCommClass_prodModule

namespace TauCeti

variable {F E₁ E₂ V₁ V₂ : Type*} [CommRing F] [CommRing E₁] [CommRing E₂] [Algebra F E₁]
  [Algebra F E₂] [AddCommGroup V₁] [AddCommGroup V₂] [Module E₁ V₁] [Module E₂ V₂] [Module F V₁]
  [Module F V₂] [IsScalarTower F E₁ V₁] [IsScalarTower F E₂ V₂]

/-- The componentwise action of `E₁ × E₂` on `V₁ × V₂` is compatible with the actions of `F`. -/
theorem isScalarTower_prodModule : IsScalarTower F (E₁ × E₂) (V₁ × V₂) :=
  ⟨fun f c v ↦ by ext <;> simp [smul_assoc]⟩

attribute [local instance] isScalarTower_prodModule

variable {k R : Type*} [CommRing k] [Algebra F k] [Module k V₁] [Module k V₂]
  [SMulCommClass E₁ k V₁] [SMulCommClass E₂ k V₂] [IsScalarTower F k V₁] [IsScalarTower F k V₂]
  [CommRing R] [Algebra F R]

variable [Nontrivial E₁] [Nontrivial E₂] [Module.Free E₁ V₁] [Module.Finite E₁ V₁]
  [Module.Free E₂ V₂] [Module.Finite E₂ V₂]

/-- **The first component of the determinant after base change over a product of rings.** If
`V₁` and `V₂` are free of the same finite rank, then for `a ∈ k ⊗_F R`, `fst ⊗ id` sends
`det_{(E₁ × E₂) ⊗ R}(a | V₁ × V₂)` to `det_{E₁ ⊗ R}(a | V₁)`. -/
theorem map_fst_smulDetBaseChange_prodModule
    (h : Module.finrank E₁ V₁ = Module.finrank E₂ V₂) (a : k ⊗[F] R) :
    Algebra.TensorProduct.map (AlgHom.fst F E₁ E₂) (AlgHom.id F R)
        (smulDetBaseChange F (E₁ × E₂) k (V₁ × V₂) R a) =
      smulDetBaseChange F E₁ k V₁ R a := by
  classical
  let b₁ := Module.finBasisOfFinrankEq E₁ V₁ rfl
  let b := b₁.prodModule (Module.finBasisOfFinrankEq E₂ V₂ h.symm)
  let bR := Algebra.TensorProduct.basis ((E₁ × E₂) ⊗[F] R) b
  let b₁R := Algebra.TensorProduct.basis (E₁ ⊗[F] R) b₁
  let ψ := Algebra.TensorProduct.map (AlgHom.fst F E₁ E₂) (AlgHom.id F R)
  have hM : ψ.mapMatrix (LinearMap.toMatrix bR bR
      (baseChangeSMulAlgHom F (E₁ × E₂) k (V₁ × V₂) R a)) =
      LinearMap.toMatrix b₁R b₁R (baseChangeSMulAlgHom F E₁ k V₁ R a) := by
    induction a with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x r =>
      rw [toMatrix_baseChangeSMulAlgHom_tmul, toMatrix_baseChangeSMulAlgHom_tmul]
      ext i j
      simp [ψ, b, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        LinearMap.toMatrix_apply, Algebra.TensorProduct.algebraMap_apply]
  rw [smulDetBaseChange_apply, smulDetBaseChange_apply, ← LinearMap.det_toMatrix bR,
    ← LinearMap.det_toMatrix b₁R, AlgHom.map_det, hM]

/-- **The second component of the determinant after base change over a product of rings.** If
`V₁` and `V₂` are free of the same finite rank, then for `a ∈ k ⊗_F R`, `snd ⊗ id` sends
`det_{(E₁ × E₂) ⊗ R}(a | V₁ × V₂)` to `det_{E₂ ⊗ R}(a | V₂)`. -/
theorem map_snd_smulDetBaseChange_prodModule
    (h : Module.finrank E₁ V₁ = Module.finrank E₂ V₂) (a : k ⊗[F] R) :
    Algebra.TensorProduct.map (AlgHom.snd F E₁ E₂) (AlgHom.id F R)
        (smulDetBaseChange F (E₁ × E₂) k (V₁ × V₂) R a) =
      smulDetBaseChange F E₂ k V₂ R a := by
  classical
  let b₂ := Module.finBasisOfFinrankEq E₂ V₂ h.symm
  let b := (Module.finBasisOfFinrankEq E₁ V₁ rfl).prodModule b₂
  let bR := Algebra.TensorProduct.basis ((E₁ × E₂) ⊗[F] R) b
  let b₂R := Algebra.TensorProduct.basis (E₂ ⊗[F] R) b₂
  let ψ := Algebra.TensorProduct.map (AlgHom.snd F E₁ E₂) (AlgHom.id F R)
  have hM : ψ.mapMatrix (LinearMap.toMatrix bR bR
      (baseChangeSMulAlgHom F (E₁ × E₂) k (V₁ × V₂) R a)) =
      LinearMap.toMatrix b₂R b₂R (baseChangeSMulAlgHom F E₂ k V₂ R a) := by
    induction a with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x r =>
      rw [toMatrix_baseChangeSMulAlgHom_tmul, toMatrix_baseChangeSMulAlgHom_tmul]
      ext i j
      simp [ψ, b, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        LinearMap.toMatrix_apply, Algebra.TensorProduct.algebraMap_apply]
  rw [smulDetBaseChange_apply, smulDetBaseChange_apply, ← LinearMap.det_toMatrix bR,
    ← LinearMap.det_toMatrix b₂R, AlgHom.map_det, hM]

/-- **The determinant after base change over a product of rings.** If `V₁` and `V₂` are free of
the same finite rank, then for `a ∈ k ⊗_F R`, under `(E₁ × E₂) ⊗ R ≃ (E₁ ⊗ R) × (E₂ ⊗ R)`,
`det_{(E₁ × E₂) ⊗ R}(a | V₁ × V₂) = (det_{E₁ ⊗ R}(a | V₁), det_{E₂ ⊗ R}(a | V₂))`. -/
theorem prodLeft_smulDetBaseChange_prodModule
    (h : Module.finrank E₁ V₁ = Module.finrank E₂ V₂) (a : k ⊗[F] R) :
    TensorProduct.prodLeft F F E₁ E₂ R (smulDetBaseChange F (E₁ × E₂) k (V₁ × V₂) R a) =
      (smulDetBaseChange F E₁ k V₁ R a, smulDetBaseChange F E₂ k V₂ R a) := by
  rw [← map_fst_smulDetBaseChange_prodModule h, ← map_snd_smulDetBaseChange_prodModule h]
  -- `prodLeft` is `(fst ⊗ id, snd ⊗ id)`.
  induction smulDetBaseChange F (E₁ × E₂) k (V₁ × V₂) R a with
  | tmul c r =>
    obtain ⟨c₁, c₂⟩ := c
    simp
  | add x y hx hy => simp only [map_add, hx, hy, Prod.mk_add_mk]

end TauCeti
