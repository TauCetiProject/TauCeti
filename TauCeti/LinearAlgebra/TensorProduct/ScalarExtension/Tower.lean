/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Extending an equivalence of scalar extensions along an algebra

Let `K` and `L` be commutative semirings, `Ω` a commutative semiring which is an algebra over both,
and `B` an `Ω`-algebra. An `Ω`-linear equivalence `ε : Ω ⊗[K] D ≃ Ω ⊗[L] M` between the scalar
extensions of a `K`-module `D` and of an `L`-module `M` extends to a `B`-linear equivalence
`B ⊗[K] D ≃ B ⊗[L] M`: extend the scalars of `ε` along `Ω → B`, and identify
`B ⊗[Ω] (Ω ⊗[K] D)` with `B ⊗[K] D` (`TensorProduct.AlgebraTensorModule.cancelBaseChange`).

The extension restricts to `ε` along the maps `Ω ⊗ D → B ⊗ D` and `Ω ⊗ M → B ⊗ M` induced by
`Ω → B`, and it is natural: linear maps `f : D → D'` and `g : M → M'` whose scalar extensions
commute with `ε` and `ε'` over `Ω` also commute with the extensions over `B`.

Such equivalences arise from semilinear Galois descent. For a `(φ, N, G_K)`-module `M` over the
maximal unramified extension `L` of `ℚ_p`, a `p`-adic field `K` and `Ω` an algebraic closure of
`K`, the space `D = (Ω ⊗[L] M)^{G_K}` comes with the descent isomorphism `Ω ⊗[K] D ≃ Ω ⊗[L] M`.
Its extension to `B = B_dR` is the period comparison along which the de Rham lattice
`Fil⁰ (B_dR ⊗[K] D)` of a filtration of `D` lies in `B_dR ⊗[L] M`.

## Main definitions

* `LinearEquiv.baseChangeOfTower B ε`: the `B`-linear equivalence `B ⊗[K] D ≃ B ⊗[L] M`.

## Main results

* `LinearEquiv.baseChangeOfTower_rTensor`: on the image of `Ω ⊗[K] D`, it is `ε`.
* `LinearEquiv.baseChangeOfTower_tmul`: its value on a pure tensor `b ⊗ d`.
* `LinearEquiv.baseChangeOfTower_symm`: its inverse is the extension of `ε.symm`.
* `LinearEquiv.baseChange_baseChangeOfTower_apply`: naturality in `D` and `M`.
-/

public section

open TensorProduct

namespace LinearEquiv

variable {K L Ω : Type*} (B : Type*) [CommSemiring K] [CommSemiring L] [CommSemiring Ω]
  [Semiring B] [Algebra K Ω] [Algebra L Ω] [Algebra Ω B] [Algebra K B] [Algebra L B]
  [IsScalarTower K Ω B] [IsScalarTower L Ω B]
  {D M : Type*} [AddCommMonoid D] [Module K D] [AddCommMonoid M] [Module L M]

/-- Extend an `Ω`-linear equivalence `Ω ⊗[K] D ≃ Ω ⊗[L] M` to the `B`-linear equivalence
`B ⊗[K] D ≃ B ⊗[L] M`, for an `Ω`-algebra `B`: extend scalars along `Ω → B` and cancel `Ω` on both
sides. -/
noncomputable def baseChangeOfTower (ε : Ω ⊗[K] D ≃ₗ[Ω] Ω ⊗[L] M) :
    B ⊗[K] D ≃ₗ[B] B ⊗[L] M :=
  (AlgebraTensorModule.cancelBaseChange K Ω B B D).symm ≪≫ₗ ε.baseChange Ω B _ _ ≪≫ₗ
    AlgebraTensorModule.cancelBaseChange L Ω B B M

variable {B}

/-- On the image of `Ω ⊗[K] D` in `B ⊗[K] D`, the extension of `ε` is `ε` followed by the map
`Ω ⊗[L] M → B ⊗[L] M`. -/
@[simp]
theorem baseChangeOfTower_rTensor (ε : Ω ⊗[K] D ≃ₗ[Ω] Ω ⊗[L] M) (z : Ω ⊗[K] D) :
    ε.baseChangeOfTower B ((IsScalarTower.toAlgHom K Ω B).toLinearMap.rTensor D z) =
      (IsScalarTower.toAlgHom L Ω B).toLinearMap.rTensor M (ε z) := by
  -- Both sides are `K`-linear in `z`; on `ω ⊗ d`, move `ω` across `B ⊗[Ω] (Ω ⊗[L] M)`.
  have hcancel (y : Ω ⊗[L] M) : AlgebraTensorModule.cancelBaseChange L Ω B B M (1 ⊗ₜ y) =
      (IsScalarTower.toAlgHom L Ω B).toLinearMap.rTensor M y := by
    induction y with
    | add y y' hy hy' => rw [tmul_add, map_add, map_add, hy, hy']
    | tmul ω m => simp [Algebra.algebraMap_eq_smul_one]
  induction z with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]
  | tmul ω d =>
    have h : ε (ω ⊗ₜ[K] d) = ω • ε (1 ⊗ₜ[K] d) := by
      rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]
    simp only [baseChangeOfTower, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      IsScalarTower.coe_toAlgHom', trans_apply, AlgebraTensorModule.cancelBaseChange_symm_tmul,
      baseChange_tmul]
    rw [Algebra.algebraMap_eq_smul_one, smul_tmul, ← h, hcancel]

/-- The extension of `ε` on a pure tensor `b ⊗ d`: the image of `ε (1 ⊗ d)` in `B ⊗[L] M`, scaled
by `b`. -/
@[simp]
theorem baseChangeOfTower_tmul (ε : Ω ⊗[K] D ≃ₗ[Ω] Ω ⊗[L] M) (b : B) (d : D) :
    ε.baseChangeOfTower B (b ⊗ₜ d) =
      b • (IsScalarTower.toAlgHom L Ω B).toLinearMap.rTensor M (ε (1 ⊗ₜ d)) := by
  rw [← baseChangeOfTower_rTensor, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one,
    ← map_smul, smul_tmul', smul_eq_mul, mul_one]

/-- The inverse of the extension of `ε` is the extension of `ε.symm`. -/
@[simp]
theorem baseChangeOfTower_symm (ε : Ω ⊗[K] D ≃ₗ[Ω] Ω ⊗[L] M) :
    (ε.baseChangeOfTower B).symm = ε.symm.baseChangeOfTower B := by
  rw [baseChangeOfTower, baseChangeOfTower, trans_symm, trans_symm, symm_symm, baseChange_symm,
    trans_assoc]

variable {D' M' : Type*} [AddCommMonoid D'] [Module K D'] [AddCommMonoid M'] [Module L M']

/-- **Naturality.** If the scalar extensions of `f : D → D'` and `g : M → M'` to `Ω` commute with
`ε` and `ε'`, then their scalar extensions to `B` commute with the extensions of `ε` and `ε'`. -/
theorem baseChange_baseChangeOfTower_apply {ε : Ω ⊗[K] D ≃ₗ[Ω] Ω ⊗[L] M}
    {ε' : Ω ⊗[K] D' ≃ₗ[Ω] Ω ⊗[L] M'} {f : D →ₗ[K] D'} {g : M →ₗ[L] M'}
    (h : ∀ z, g.baseChange Ω (ε z) = ε' (f.baseChange Ω z)) (y : B ⊗[K] D) :
    g.baseChange B (ε.baseChangeOfTower B y) =
      ε'.baseChangeOfTower B (f.baseChange B y) := by
  have hg (w : Ω ⊗[L] M) : g.baseChange B ((IsScalarTower.toAlgHom L Ω B).toLinearMap.rTensor M w) =
      (IsScalarTower.toAlgHom L Ω B).toLinearMap.rTensor M' (g.baseChange Ω w) := by
    induction w with
    | add w w' hw hw' => rw [map_add, map_add, hw, hw', map_add, map_add]
    | tmul ω m => simp
  induction y with
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add]
  | tmul b d =>
    simp only [baseChangeOfTower_tmul, LinearMap.map_smul, hg, h, LinearMap.baseChange_tmul]

end LinearEquiv
