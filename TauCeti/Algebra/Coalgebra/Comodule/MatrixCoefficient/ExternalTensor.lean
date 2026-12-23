/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
import TauCeti.LinearAlgebra.TensorProduct.Dual

/-!
# Matrix coefficients of external tensor products

The matrix coefficient of the external tensor product `M ⊠ N` at `φ ⊗ ψ` and `m ⊗ n` is
`c(φ, m) ⊗ c(ψ, n)`. So if `M` is finite and projective over `R`, and `M` and `N` have their matrix
coefficients in submodules `E ≤ B` and `F ≤ C`, then `M ⊠ N` has its matrix coefficients in the
image of `E ⊗ F`.

## Main results

* `TauCeti.Comodule.matrixCoefficient_externalTensor`: the formula on pure tensors.
* `TauCeti.Comodule.matrixCoefficient_externalTensor_mem_range_mapIncl`: the bound by `E ⊗ F`.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R B C M N : Type*} [CommSemiring R]
  [AddCommMonoid B] [Module R B] [Coalgebra R B] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R B M] [AddCommMonoid N] [Module R N] [Comodule R C N]

attribute [local instance] externalTensor

/-- The matrix coefficient of an external tensor product at pure tensors is the tensor product of
the matrix coefficients. -/
@[simp]
theorem matrixCoefficient_externalTensor (φ : Module.Dual R M) (ψ : Module.Dual R N) (m : M)
    (n : N) :
    matrixCoefficient (C := B ⊗[R] C) (TensorProduct.dualDistrib R M N (φ ⊗ₜ[R] ψ)) (m ⊗ₜ[R] n) =
      matrixCoefficient φ m ⊗ₜ[R] matrixCoefficient ψ n := by
  simp only [matrixCoefficient_def, externalTensor_coact, externalCoact_tmul]
  induction coact (R := R) (C := B) m using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul m b =>
    induction coact (R := R) (C := C) n using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul n c => simp [← TensorProduct.smul_tmul', smul_smul, mul_comm]

/-- If comodules `M` and `N`, with `M` finite and projective over `R`, have their matrix
coefficients in `E` and `F`, then their external tensor product has its matrix coefficients in the
image of `E ⊗ F`. -/
theorem matrixCoefficient_externalTensor_mem_range_mapIncl [Module.Finite R M]
    [Module.Projective R M] {E : Submodule R B} {F : Submodule R C}
    (hM : ∀ (φ : Module.Dual R M) (m : M), matrixCoefficient φ m ∈ E)
    (hN : ∀ (ψ : Module.Dual R N) (n : N), matrixCoefficient ψ n ∈ F)
    (χ : Module.Dual R (M ⊗[R] N)) (x : M ⊗[R] N) :
    matrixCoefficient (C := B ⊗[R] C) χ x ∈ LinearMap.range (TensorProduct.mapIncl E F) := by
  obtain ⟨t, rfl⟩ := TensorProduct.dualDistrib_bijective_of_finite_projective_left.surjective χ
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simpa using add_mem hs ht
  | tmul φ ψ =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simpa using add_mem hx hy
    | tmul m n =>
      exact ⟨⟨_, hM φ m⟩ ⊗ₜ ⟨_, hN ψ n⟩, (matrixCoefficient_externalTensor φ ψ m n).symm⟩

end TauCeti.Comodule
