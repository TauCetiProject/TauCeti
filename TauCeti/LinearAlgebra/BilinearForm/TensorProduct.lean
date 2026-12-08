/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Tensor products of bilinear forms

Tensoring a symmetric bilinear form over a commutative `R`-algebra `A` with an alternating
form over `R` gives an alternating form over `A` (`LinearMap.BilinForm.IsSymm.tmul_isAlt`), and
tensoring two alternating forms gives a symmetric form (`LinearMap.BilinForm.IsAlt.tmul_isSymm`).
For an alternating form `ω`, the symmetric form `ω ⊗ ω` pairs `x ⊗ y - y ⊗ x` with itself to
`2 ω(x, y)²` (`LinearMap.BilinForm.tmul_apply_tmul_sub_tmul_self`), so it is not alternating as
soon as `2 ω(x, y)² ≠ 0`, for instance over a domain with `2 ≠ 0` and `ω(x, y) ≠ 0`.

The Gram matrix of a tensor product of two forms in a product basis is the Kronecker product of
their Gram matrices (`LinearMap.BilinForm.toMatrix_tmul`). Taking determinants, the tensor product
of two nondegenerate forms on free finite modules over a domain is nondegenerate
(`LinearMap.BilinForm.Nondegenerate.tmul`).
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N]

/-- The tensor product of a symmetric form and an alternating form is alternating. -/
theorem IsSymm.tmul_isAlt {B : BilinForm A M} {C : BilinForm R N}
    (hB : B.IsSymm) (hC : C.IsAlt) : (B.tmul C).IsAlt := by
  have hskew : B.tmul C + (B.tmul C).flip = 0 := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro x₁ x₂
    apply TensorProduct.AlgebraTensorModule.ext
    intro y₁ y₂
    have halt := congr($(hC.add_flip_eq_zero) x₂ y₂)
    simp only [LinearMap.add_apply, BilinForm.flip_apply, LinearMap.zero_apply] at halt
    simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.zero_apply,
      BilinForm.tensorDistrib_tmul]
    rw [hB.eq y₁ x₁, ← add_smul, halt, zero_smul]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul m n => simp [hC n]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy, zero_add, add_zero]
    simpa using congr($hskew y x)

section Pure

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The tensor product form on pure tensors. -/
theorem tmul_apply_tmul (B : BilinForm R M) (C : BilinForm R N) (m m' : M) (n n' : N) :
    B.tmul C (m ⊗ₜ n) (m' ⊗ₜ n') = B m m' * C n n' := by
  rw [BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]

open scoped Kronecker in
/-- The Gram matrix of a tensor product of bilinear forms in a product basis is the Kronecker
product of the Gram matrices. -/
theorem toMatrix_tmul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b₁ : Module.Basis ι R M) (b₂ : Module.Basis κ R N) (B : BilinForm R M)
    (C : BilinForm R N) :
    BilinForm.toMatrix (b₁.tensorProduct b₂) (B.tmul C) =
      BilinForm.toMatrix b₁ B ⊗ₖ BilinForm.toMatrix b₂ C := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [BilinForm.toMatrix_apply, Module.Basis.tensorProduct_apply, mul_comm]

end Pure

section Ring

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The tensor product of two alternating forms is symmetric. -/
theorem IsAlt.tmul_isSymm {A : Type*} [CommRing A] [Algebra R A] [Module A M]
    [IsScalarTower R A M] {B : BilinForm A M} {C : BilinForm R N}
    (hB : B.IsAlt) (hC : C.IsAlt) : (B.tmul C).IsSymm := by
  rw [LinearMap.isSymm_iff_eq_flip]
  refine TensorProduct.AlgebraTensorModule.ext fun m n ↦
    TensorProduct.AlgebraTensorModule.ext fun m' n' ↦ ?_
  rw [LinearMap.flip_apply, BilinForm.tensorDistrib_tmul, BilinForm.tensorDistrib_tmul,
    ← LinearMap.IsAlt.neg hB, ← LinearMap.IsAlt.neg hC, neg_smul_neg]

/-- For an alternating form `ω`, the tensor square `ω ⊗ ω` pairs `x ⊗ y - y ⊗ x` with itself
to `2 ω(x, y)²`. -/
theorem tmul_apply_tmul_sub_tmul_self {ω : BilinForm R N} (hω : ω.IsAlt) (x y : N) :
    ω.tmul ω (x ⊗ₜ y - y ⊗ₜ x) (x ⊗ₜ y - y ⊗ₜ x) = 2 * ω x y ^ 2 := by
  have hyx : ω y x = -ω x y := (LinearMap.IsAlt.neg hω x y).symm
  simp only [map_sub, LinearMap.sub_apply, tmul_apply_tmul, hω.self_eq_zero, hyx]
  ring

/-- The tensor product of nondegenerate bilinear forms on free finite modules over a domain is
nondegenerate. -/
theorem Nondegenerate.tmul [IsDomain R] [Module.Free R M] [Module.Finite R M]
    [Module.Free R N] [Module.Finite R N]
    {B : BilinForm R M} {C : BilinForm R N} (hB : B.Nondegenerate) (hC : C.Nondegenerate) :
    (B.tmul C).Nondegenerate := by
  classical
  let b₁ := Module.Free.chooseBasis R M
  let b₂ := Module.Free.chooseBasis R N
  refine (nondegenerate_iff_det_ne_zero (b₁.tensorProduct b₂)).mpr ?_
  rw [toMatrix_tmul, Matrix.det_kronecker]
  replace hB := (nondegenerate_iff_det_ne_zero b₁).mp hB
  replace hC := (nondegenerate_iff_det_ne_zero b₂).mp hC
  exact mul_ne_zero (pow_ne_zero _ hB) (pow_ne_zero _ hC)

end Ring

end LinearMap.BilinForm
