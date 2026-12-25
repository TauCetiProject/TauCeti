/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Hom.Basic
public import TauCeti.RingTheory.GradedAlgebra.DecomposeTensor

/-!
# Tensoring a DG right module with a module over the ground ring

Let `(𝒜, d)` be a differential graded algebra over a commutative ring `R`, let `(ℳ, dM)` be a DG
right module over it, and let `N` be an `R`-module. The tensor product `M ⊗[R] N`, with the
elements of `N` in degree zero, the differential `dM ⊗ id` and the action of `𝒜` on the first
factor, is again a DG right module over `(𝒜, d)` (`TauCeti.IsDGRightModule.rTensor`). When `M` is
the module of chains on a space, `M ⊗[R] N` is the module of chains with coefficients in `N`.

The piece of degree `n` of `M ⊗[R] N` is Mathlib's `DirectSum.decomposeTensor ℳ N n`, the image of
`ℳ n ⊗[R] N`. The map `ℳ n ⊗[R] N → M ⊗[R] N` is injective, since `ℳ n` is a direct summand of `M`
(`DirectSum.subtype_rTensor_injective`); no flatness is needed.

The construction is functorial in both variables: a morphism `f` of DG right modules and an
`R`-linear map `ψ : N → N'` induce the morphism `f ⊗ ψ`
(`TauCeti.DGRightModuleHom.rTensorMap`), compatibly with identities and compositions.

## Main definitions

* `TauCeti.DGRightModuleHom.rTensorMap f ψ`: the morphism `f ⊗ ψ` of DG right modules.

## Main results

* `TauCeti.isHomogeneous_map_decomposeTensor`: the tensor product of a homogeneous linear map with
  a linear map of coefficient modules is homogeneous.
* `TauCeti.IsDGRightModule.rTensor`: `(M ⊗[R] N, dM ⊗ id)` is a DG right module.
* `TauCeti.DGRightModuleHom.rTensorMap_id`, `TauCeti.DGRightModuleHom.rTensorMap_comp`: the
  construction `f ⊗ ψ` is functorial.

## References

* B. Keller, *Deriving DG categories*, Section 3.1.
-/

public section

open MulOpposite
open scoped TensorProduct

namespace TauCeti

universe uR uA uM uN

/-- If `g` is homogeneous of degree `n`, so is `g ⊗ ψ` for the gradings by the degree of the first
factor. -/
theorem isHomogeneous_map_decomposeTensor {R M M' N N' : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module R N'] {ℳ : ℤ → Submodule R M} {ℳ' : ℤ → Submodule R M'} {g : M →ₗ[R] M'} {n : ℤ}
    (hg : LinearMap.IsHomogeneous g ℳ ℳ' n) (ψ : N →ₗ[R] N') :
    LinearMap.IsHomogeneous (TensorProduct.map g ψ) (DirectSum.decomposeTensor ℳ N)
      (DirectSum.decomposeTensor ℳ' N') n :=
  LinearMap.isHomogeneous_def.mpr fun q _ hz ↦
    DirectSum.decomposeTensor_le
      (C := (DirectSum.decomposeTensor ℳ' N' (q + n)).comap (TensorProduct.map g ψ))
      (fun _ hx _ ↦ DirectSum.tmul_mem_decomposeTensor (hg.map_mem hx) _) hz

section DGModule

variable {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[R] M} (N : Type uN) [AddCommGroup N] [Module R N]

/-- **The tensor product of a DG right module with a module over the ground ring.** If `(ℳ, dM)` is
a DG right module over `(𝒜, d)` and `N` is an `R`-module, then `M ⊗[R] N`, graded by the degree of
the first factor, with the differential `dM ⊗ id`, is a DG right module over `(𝒜, d)`. -/
theorem IsDGRightModule.rTensor (hM : IsDGRightModule h ℳ dM) :
    IsDGRightModule h (DirectSum.decomposeTensor ℳ N) (dM.rTensor N) where
  isHomogeneous :=
    isHomogeneous_map_decomposeTensor hM.isHomogeneous (LinearMap.id : N →ₗ[R] N)
  sq_zero z := by
    have hd : dM ∘ₗ dM = 0 := LinearMap.ext hM.sq_zero
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hd, LinearMap.rTensor_zero,
      LinearMap.zero_apply]
  leibniz {q z} hz a := by
    refine DirectSum.decomposeTensor_le (C := LinearMap.eqLocus
      (dM.rTensor N ∘ₗ Module.toModuleEnd R (S := Aᵐᵒᵖ) (M ⊗[R] N) (op a))
      (Module.toModuleEnd R (S := Aᵐᵒᵖ) (M ⊗[R] N) (op a) ∘ₗ dM.rTensor N +
        q.negOnePow • Module.toModuleEnd R (S := Aᵐᵒᵖ) (M ⊗[R] N) (op (d a)))) (fun x hx y ↦ ?_) hz
    simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Module.toModuleEnd_apply, DistribSMul.toLinearMap_apply,
      TensorProduct.smul_tmul', LinearMap.rTensor_tmul, hM.leibniz hx a, TensorProduct.add_tmul,
      Units.smul_def]

namespace DGRightModuleHom

variable {M' : Type uM} [AddCommGroup M'] [Module R M'] [Module Aᵐᵒᵖ M'] [IsScalarTower R Aᵐᵒᵖ M']
  {ℳ' : ℤ → Submodule R M'} [DirectSum.Decomposition ℳ']
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ']
  {dM' : M' →ₗ[R] M'} {hM : IsDGRightModule h ℳ dM} {hM' : IsDGRightModule h ℳ' dM'}
  {N} {N' : Type uN} [AddCommGroup N'] [Module R N']

/-- **Functoriality of `M ⊗[R] N`**: a morphism `f` of DG right modules and a linear map `ψ` of
modules over the ground ring induce the morphism `f ⊗ ψ` of DG right modules. -/
noncomputable def rTensorMap (f : DGRightModuleHom hM hM') (ψ : N →ₗ[R] N') :
    DGRightModuleHom (hM.rTensor N) (hM'.rTensor N') where
  toLinearMap := TensorProduct.AlgebraTensorModule.map f.toLinearMap ψ
  map_mem' {q z} hz := by
    have hz' := (isHomogeneous_map_decomposeTensor f.isHomogeneous ψ).map_mem hz
    rw [add_zero] at hz'
    exact hz'
  map_d' z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp
    | add z w hz hw => simp only [map_add, hz, hw]

@[simp]
theorem rTensorMap_toLinearMap (f : DGRightModuleHom hM hM') (ψ : N →ₗ[R] N') :
    (f.rTensorMap ψ).toLinearMap = TensorProduct.AlgebraTensorModule.map f.toLinearMap ψ :=
  (rfl)

@[simp]
theorem rTensorMap_tmul (f : DGRightModuleHom hM hM') (ψ : N →ₗ[R] N') (x : M) (y : N) :
    f.rTensorMap ψ (x ⊗ₜ y) = f x ⊗ₜ ψ y :=
  (rfl)

/-- As an `R`-linear map, `f ⊗ ψ` is the tensor product of the `R`-linear maps `f` and `ψ`. -/
theorem restrictScalars_rTensorMap (f : DGRightModuleHom hM hM') (ψ : N →ₗ[R] N') :
    (f.rTensorMap ψ).toLinearMap.restrictScalars R =
      TensorProduct.map (f.toLinearMap.restrictScalars R) ψ :=
  (rfl)

/-- The tensor product of two identity morphisms is the identity. -/
@[simp]
theorem rTensorMap_id : (DGRightModuleHom.id hM).rTensorMap (LinearMap.id : N →ₗ[R] N) =
    DGRightModuleHom.id (hM.rTensor N) := by
  apply DGRightModuleHom.toLinearMap_injective
  rw [rTensorMap_toLinearMap, id_toLinearMap, id_toLinearMap,
    TensorProduct.AlgebraTensorModule.map_id]

/-- The morphism `f ⊗ ψ` is compatible with composition in both variables. -/
theorem rTensorMap_comp {M'' : Type uM} [AddCommGroup M''] [Module R M''] [Module Aᵐᵒᵖ M'']
    [IsScalarTower R Aᵐᵒᵖ M''] {ℳ'' : ℤ → Submodule R M''} [DirectSum.Decomposition ℳ'']
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ'']
    {dM'' : M'' →ₗ[R] M''} {hM'' : IsDGRightModule h ℳ'' dM''} {N'' : Type uN} [AddCommGroup N'']
    [Module R N''] (g : DGRightModuleHom hM' hM'') (f : DGRightModuleHom hM hM')
    (ψ' : N' →ₗ[R] N'') (ψ : N →ₗ[R] N') :
    (g.comp f).rTensorMap (ψ' ∘ₗ ψ) = (g.rTensorMap ψ').comp (f.rTensorMap ψ) := by
  apply DGRightModuleHom.toLinearMap_injective
  simp only [rTensorMap_toLinearMap, comp_toLinearMap, TensorProduct.AlgebraTensorModule.map_comp]

end DGRightModuleHom

end DGModule

end TauCeti
