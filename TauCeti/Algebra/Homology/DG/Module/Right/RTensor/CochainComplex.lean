/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.CochainComplexHomology
public import TauCeti.Algebra.Homology.DG.Module.Right.RTensor.Basic
public import TauCeti.Algebra.Homology.GradedCochainComplex.Tensor

/-!
# The cochain complex of the tensor product of a DG right module with a module

Let `(ℳ, dM)` be a DG right module over a DG algebra over a commutative ring `R`, and `N` an
`R`-module. The cochain complex of the DG right module `M ⊗[R] N`
(`TauCeti.IsDGRightModule.rTensor`) is the cochain complex of `ℳ`, tensored termwise with `N`
(`TauCeti.IsDGRightModule.toCochainComplexRTensorIso`): the elements of degree `k` of `M ⊗[R] N` are
`ℳ k ⊗[R] N`. The identification is natural in the module `N` and in linear maps of degree zero
commuting with the differentials, whether or not they are linear over the DG algebra
(`TauCeti.IsDGRightModule.toCochainComplexRTensorIso_hom_naturality`).

## Main definitions

* `TauCeti.IsDGRightModule.toCochainComplexRTensorIso`: the cochain complex of `M ⊗[R] N`.

## Main results

* `TauCeti.isHomogeneous_map_decomposeTensor`: the tensor product of a homogeneous linear map with
  a linear map of coefficient modules is homogeneous.
* `TauCeti.rTensor_map_apply_of_mem_decomposeTensor`: it commutes with the differentials when the
  first factor does.
* `TauCeti.IsDGRightModule.toCochainComplexRTensorIso_hom_naturality`: the identification is
  natural.

## References

* B. Keller, *Deriving DG categories*, Section 3.1.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti

universe u v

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

/-- If `g` commutes with the differentials `dM` and `dM'` on the homogeneous elements, then `g ⊗ ψ`
commutes with the differentials `dM ⊗ id` and `dM' ⊗ id` on the homogeneous elements. -/
theorem rTensor_map_apply_of_mem_decomposeTensor {R M M' N N' : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] {ℳ : ℤ → Submodule R M}
    {dM : M →ₗ[R] M} {dM' : M' →ₗ[R] M'} {g : M →ₗ[R] M'}
    (hcomm : ∀ p (x : ℳ p), dM' (g x) = g (dM x)) (ψ : N →ₗ[R] N') (p : ℤ)
    (z : DirectSum.decomposeTensor ℳ N p) :
    dM'.rTensor N' (TensorProduct.map g ψ z) = TensorProduct.map g ψ (dM.rTensor N z) :=
  DirectSum.decomposeTensor_le (C := LinearMap.eqLocus (dM'.rTensor N' ∘ₗ TensorProduct.map g ψ)
    (TensorProduct.map g ψ ∘ₗ dM.rTensor N))
    (fun x hx y ↦ by simp [LinearMap.mem_eqLocus, hcomm p ⟨x, hx⟩]) z.property

namespace IsDGRightModule

variable {R M M' : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule h ℳ dM)
  [AddCommGroup M'] [Module R M'] [Module Aᵐᵒᵖ M'] [IsScalarTower R Aᵐᵒᵖ M']
  {ℳ' : ℤ → Submodule R M'} [DirectSum.Decomposition ℳ']
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ'] {dM' : M' →ₗ[R] M'}
  (hM' : IsDGRightModule h ℳ' dM')
  (N : ModuleCat.{u} R) {N' : ModuleCat.{u} R}

/-- The cochain map from the termwise tensor product with `N` of the cochain complex of `ℳ` to the
cochain complex of `M ⊗[R] N`. -/
private def toCochainComplexRTensorHom :
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).obj hM.toCochainComplex ⟶
      (hM.rTensor N).toCochainComplex :=
  gradedCochainComplexTensorHom LinearMap.id
    (fun _ _ hx y ↦ DirectSum.tmul_mem_decomposeTensor hx y)
    fun _ _ _ _ ↦ (LinearMap.rTensor_tmul _ _ _ _).symm

private instance : IsIso (toCochainComplexRTensorHom hM N) :=
  isIso_gradedCochainComplexTensorHom (fun n ↦ DirectSum.subtype_rTensor_injective ℳ N n)
    fun n ↦ by simp [DirectSum.decomposeTensor_apply]

/-- **The cochain complex of `M ⊗[R] N`** is the cochain complex of the DG right module `ℳ`,
tensored termwise with `N`. -/
def toCochainComplexRTensorIso :
    ((tensorRight N).mapHomologicalComplex (.up ℤ)).obj hM.toCochainComplex ≅
      (hM.rTensor N).toCochainComplex :=
  asIso (toCochainComplexRTensorHom hM N)

/-- On a pure tensor `x ⊗ y`, `TauCeti.IsDGRightModule.toCochainComplexRTensorIso` is `x ⊗ y`. -/
theorem gradedCochainComplexXEquiv_toCochainComplexRTensorIso_hom_f_tmul (k : ℤ)
    (x : hM.toCochainComplex.X k) (y : N) :
    (gradedCochainComplexXEquiv k
        (((hM.toCochainComplexRTensorIso N).hom.f k).hom (x ⊗ₜ[R] y)) : M ⊗[R] N) =
      (gradedCochainComplexXEquiv k x : M) ⊗ₜ y :=
  gradedCochainComplexXEquiv_gradedCochainComplexTensorHom_f_tmul
    (hφ := fun _ _ hx y ↦ DirectSum.tmul_mem_decomposeTensor hx y)
    (hd := fun _ _ _ _ ↦ (LinearMap.rTensor_tmul _ _ _ _).symm) k x y

variable {N}

/-- **Naturality of the cochain complex of `M ⊗[R] N`**, in a linear map `g : M → M'` of degree zero
commuting with the differentials and in a linear map `ψ : N ⟶ N'`. -/
@[reassoc]
theorem toCochainComplexRTensorIso_hom_naturality (g : M →ₗ[R] M')
    (hg : LinearMap.IsHomogeneous g ℳ ℳ' 0) (hcomm : ∀ p (x : ℳ p), dM' (g x) = g (dM x))
    (ψ : N ⟶ N') :
    (hM.toCochainComplexRTensorIso N).hom ≫
        gradedCochainComplexHom (TensorProduct.map g ψ.hom)
          (isHomogeneous_map_decomposeTensor hg ψ.hom)
          (rTensor_map_apply_of_mem_decomposeTensor hcomm ψ.hom) =
      ((tensorRight N).mapHomologicalComplex (.up ℤ)).map (gradedCochainComplexHom g hg hcomm) ≫
        (NatTrans.mapHomologicalComplex ((curriedTensor _).flip.map ψ) (.up ℤ)).app _ ≫
          (hM'.toCochainComplexRTensorIso N').hom := by
  refine tensorRight_gradedCochainComplex_hom_ext fun k x y ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ k _).trans ?_
  rw [gradedCochainComplexXEquiv_toCochainComplexRTensorIso_hom_f_tmul, TensorProduct.map_tmul]
  refine Eq.trans ?_ (gradedCochainComplexXEquiv_toCochainComplexRTensorIso_hom_f_tmul hM' N' k
    ((gradedCochainComplexHom g hg hcomm).f k x) (ψ.hom y)).symm
  rw [← gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply]

end IsDGRightModule

end TauCeti
