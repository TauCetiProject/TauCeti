/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Adjoin
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Matrix coefficients of external tensor products

The matrix coefficient of the external tensor product `M ⊠ N` at `φ ⊗ ψ` and `m ⊗ n` is
`c(φ, m) ⊗ c(ψ, n)`. If `M` is projective over `R`, and `M` and `N` have their matrix coefficients
in submodules `E ≤ B` and `F ≤ C`, then `M ⊠ N` has its matrix coefficients in the image of `E ⊗ F`.
So the span of the matrix coefficients of `M ⊠ N` is the image of the tensor product of the spans
for `M` and `N`.

## Main results

* `TauCeti.Comodule.matrixCoefficient_externalTensor`: the formula on pure tensors.
* `TauCeti.Comodule.matrixCoefficient_externalTensor_mem_range_mapIncl`: the bound by `E ⊗ F`.
* `TauCeti.Comodule.map₂_matrixCoefficientSubmodule_le_externalTensor` and
  `TauCeti.Comodule.matrixCoefficientSubmodule_externalTensor`: the span of the coefficients.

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

/-- If comodules `M` and `N`, with `M` projective over `R`, have their matrix coefficients in `E`
and `F`, then their external tensor product has its matrix coefficients in the image of `E ⊗ F`. -/
theorem matrixCoefficient_externalTensor_mem_range_mapIncl [Module.Projective R M]
    {E : Submodule R B} {F : Submodule R C}
    (hM : ∀ (φ : Module.Dual R M) (m : M), matrixCoefficient φ m ∈ E)
    (hN : ∀ (ψ : Module.Dual R N) (n : N), matrixCoefficient ψ n ∈ F)
    (χ : Module.Dual R (M ⊗[R] N)) (x : M ⊗[R] N) :
    matrixCoefficient (C := B ⊗[R] C) χ x ∈ LinearMap.range (TensorProduct.mapIncl E F) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simpa using add_mem hx hy
  | tmul m n =>
    -- As `M` is projective, the coaction of `m` lies in `M ⊗ E`.
    obtain ⟨t, ht⟩ := (Submodule.tensor_mem_range_iff_forall_tensorComponent_mem E
      (TensorProduct.comm R M B (coact m))).mpr fun φ ↦ by
        have h : LinearMap.tensorComponent φ (TensorProduct.comm R M B (coact m)) =
            matrixCoefficient φ m := by
          rw [matrixCoefficient_def, LinearMap.tensorComponent_def, LinearMap.comp_apply,
            LinearMap.lTensor_comm, LinearEquiv.coe_toLinearMap, TensorProduct.rid_comm,
            LinearMap.rTensor_def]
        exact h ▸ hM φ m
    replace ht := (LinearEquiv.eq_symm_apply _).mpr ht.symm
    rw [matrixCoefficient_def, externalTensor_coact, externalCoact_tmul, ht]
    clear ht
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simpa [TensorProduct.add_tmul] using add_mem hx hy
    | tmul e m' =>
      refine ⟨e ⊗ₜ ⟨_, hN (χ ∘ₗ TensorProduct.mk R M N m') n⟩, ?_⟩
      simp only [TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.subtype_apply,
        matrixCoefficient_def, LinearMap.id_apply, TensorProduct.comm_symm_tmul]
      induction coact (R := R) (C := C) n using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul n c => simp

/-- If `b` is in the span of the matrix coefficients of `M` and `c` in that of `N`, then `b ⊗ c` is
in the span of the matrix coefficients of `M ⊠ N`. -/
theorem map₂_matrixCoefficientSubmodule_le_externalTensor :
    Submodule.map₂ (TensorProduct.mk R B C) (matrixCoefficientSubmodule (M := M))
        (matrixCoefficientSubmodule (M := N)) ≤
      matrixCoefficientSubmodule (R := R) (C := B ⊗[R] C) (M := M ⊗[R] N) := by
  rw [matrixCoefficientSubmodule_def, matrixCoefficientSubmodule_def, Submodule.map₂_span_span,
    Submodule.span_le, Set.image2_subset_iff]
  intro b hb c hc
  obtain ⟨φ, m, rfl⟩ := (mem_matrixCoefficientSet_iff b).mp hb
  obtain ⟨ψ, n, rfl⟩ := (mem_matrixCoefficientSet_iff c).mp hc
  rw [TensorProduct.mk_apply, ← matrixCoefficient_externalTensor]
  exact matrixCoefficient_mem_submodule _ _

/-- **The matrix coefficients of an external tensor product.** If `M` is projective over `R`, the
span of the matrix coefficients of `M ⊠ N` consists of the sums of `b ⊗ c`, for `b` in the span of
the matrix coefficients of `M` and `c` in that of `N`. -/
@[simp]
theorem matrixCoefficientSubmodule_externalTensor [Module.Projective R M] :
    matrixCoefficientSubmodule (R := R) (C := B ⊗[R] C) (M := M ⊗[R] N) =
      Submodule.map₂ (TensorProduct.mk R B C) (matrixCoefficientSubmodule (M := M))
        (matrixCoefficientSubmodule (M := N)) := by
  refine le_antisymm (matrixCoefficientSubmodule_le fun χ x ↦ ?_)
    map₂_matrixCoefficientSubmodule_le_externalTensor
  have h := matrixCoefficient_externalTensor_mem_range_mapIncl (B := B) (C := C) (M := M) (N := N)
    matrixCoefficient_mem_submodule matrixCoefficient_mem_submodule χ x
  rwa [TensorProduct.range_mapIncl] at h

end TauCeti.Comodule
