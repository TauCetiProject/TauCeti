/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Dual
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars
public import TauCeti.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Matrix rules for operations on linearized Frobenius modules

In a finite basis a linearized Frobenius module has a system matrix `A`, for which the Frobenius
acts on coordinates by `v ↦ A⁻¹ σ(v)`. This file computes the system matrices of the modules
built by the operations on linearized Frobenius modules, in the bases built from given bases:

* the direct sum `M ⊞ N` has the block diagonal matrix `fromBlocks A 0 0 B`;
* the tensor product `M ⊗ N` has the Kronecker product `A ⊗ₖ B`, and the unit has matrix `1`;
* the dual `M.dual` has the inverse transpose `(A⁻¹)ᵀ` in the dual basis;
* the base change along `f` with `f ∘ σ = σ' ∘ f` has the matrix `f(A)`.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ÉNS 36 (2003), §1.1.2.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits Module Matrix TensorProduct

open scoped Kronecker

universe u

namespace TauCeti.FrobeniusModuleCat

variable {R : Type u} [CommRing R] {σ : R →+* R} {ι κ : Type*}
  {M N : FrobeniusModuleCat σ} (b : Basis ι R M.carrier) (c : Basis κ R N.carrier)

section Biprod

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

/-- The basis of the direct sum `M ⊞ N` indexed by `ι ⊕ κ`, made of the images of the bases
`b` and `c` under the two inclusions (`biprodBasis_inl`, `biprodBasis_inr`). -/
def biprodBasis : Basis (ι ⊕ κ) R (M ⊞ N).carrier :=
  (b.prod c).map ((forget σ).mapBiprod M N ≪≫
    ModuleCat.biprodIsoProd ((forget σ).obj M) ((forget σ).obj N)).toLinearEquiv.symm

/-- Under the identifications `forget (M ⊞ N) ≅ M ⊞ N ≅ M × N` used by `biprodBasis`, the pair
`(x, y)` is the sum of the inclusions of `x` and `y`. -/
private theorem forget_mapBiprod_biprodIsoProd_inv_apply (x : (forget σ).obj M)
    (y : (forget σ).obj N) :
    ((forget σ).mapBiprod M N).inv
      ((ModuleCat.biprodIsoProd ((forget σ).obj M) ((forget σ).obj N)).inv (x, y)) =
        (forget σ).map (biprod.inl : M ⟶ M ⊞ N) x + (forget σ).map (biprod.inr : N ⟶ M ⊞ N) y := by
  have hxy : (ModuleCat.biprodIsoProd ((forget σ).obj M) ((forget σ).obj N)).hom
      ((biprod.inl : (forget σ).obj M ⟶ _) x + (biprod.inr : (forget σ).obj N ⟶ _) y) =
        (x, y) := by
    rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ModuleCat.inl_comp_biprodIsoProd_hom, ModuleCat.inr_comp_biprodIsoProd_hom]
    simp
  rw [← hxy, Iso.hom_inv_id_apply, map_add, Functor.mapBiprod_inv, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, biprod.inl_desc, biprod.inr_desc]

-- The carrier of `(forget σ).obj M` is `M.carrier` only after unfolding `forget`, so the two
-- computations below go through the forgetful functor and are glued with `Eq.trans`. After
-- `forget_map` turns the image of each inclusion under `forget` into its underlying linear map,
-- the final `rfl` only identifies the element of `(forget σ).obj M` with one of `M.carrier`.
@[simp]
theorem biprodBasis_inl (i : ι) :
    biprodBasis b c (Sum.inl i) = (biprod.inl : M ⟶ M ⊞ N).hom.f (b i) := by
  have hb : b.prod c (Sum.inl i) = (b i, 0) := by simp
  exact (Basis.map_apply _ _ _).trans ((congrArg _ (congrArg _ hb)).trans
    ((forget_mapBiprod_biprodIsoProd_inv_apply (b i) 0).trans
      (by rw [map_zero, add_zero, forget_map]; rfl)))

@[simp]
theorem biprodBasis_inr (k : κ) :
    biprodBasis b c (Sum.inr k) = (biprod.inr : N ⟶ M ⊞ N).hom.f (c k) := by
  have hc : b.prod c (Sum.inr k) = (0, c k) := by simp
  exact (Basis.map_apply _ _ _).trans ((congrArg _ (congrArg _ hc)).trans
    ((forget_mapBiprod_biprodIsoProd_inv_apply 0 (c k)).trans
      (by rw [map_zero, zero_add, forget_map]; rfl)))

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The system matrix of a direct sum, in the basis `biprodBasis b c`, is the block diagonal
matrix of the system matrices. -/
@[simp]
theorem coe_systemMatrix_biprod :
    ((M ⊞ N).systemMatrix (biprodBasis b c) : Matrix (ι ⊕ κ) (ι ⊕ κ) R) =
      fromBlocks (M.systemMatrix b : Matrix ι ι R) 0 0 (N.systemMatrix c : Matrix κ κ R) := by
  let A := M.systemMatrix b
  let B := N.systemMatrix c
  let U := TauCeti.fromBlocksGL (A, B)
  have hU : (U⁻¹).val = fromBlocks (A⁻¹).val 0 0 (B⁻¹).val := by
    rw [← map_inv, Prod.inv_mk, TauCeti.coe_fromBlocksGL]
  suffices h : (M ⊞ N).systemMatrix (biprodBasis b c) = U from
    (congrArg Units.val h).trans (TauCeti.coe_fromBlocksGL (A, B))
  refine ((M ⊞ N).systemMatrix_eq_iff (biprodBasis b c) U).mpr fun x ↦ ?_
  rcases x with i | k
  · rw [biprodBasis_inl, ← map_frobenius, frobenius_basis M b, map_sum, Fintype.sum_sum_type]
    simp [hU, A]
  · rw [biprodBasis_inr, ← map_frobenius, frobenius_basis N c, map_sum, Fintype.sum_sum_type]
    simp [hU, B]

end Biprod

section Tensor

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The system matrix of a tensor product, in the tensor product basis, is the Kronecker product
of the system matrices. -/
@[simp]
theorem coe_systemMatrix_tensorObj :
    ((M ⊗ N).systemMatrix (b.tensorProduct c) : Matrix (ι × κ) (ι × κ) R) =
      (M.systemMatrix b : Matrix ι ι R) ⊗ₖ (N.systemMatrix c : Matrix κ κ R) := by
  let A := M.systemMatrix b
  let B := N.systemMatrix c
  let U := GeneralLinearGroup.kronecker A B
  suffices h : (M ⊗ N).systemMatrix (b.tensorProduct c) = U from congrArg Units.val h
  refine ((M ⊗ N).systemMatrix_eq_iff (b.tensorProduct c) U).mpr fun ⟨i, j⟩ ↦ ?_
  -- The carrier of `M ⊗ N` is `M.carrier ⊗[R] N.carrier` only after unfolding the monoidal
  -- structure, so the Frobenius is computed as `TensorProduct.map` on the plain tensor product.
  have key : TensorProduct.map M.frobenius N.frobenius (b.tensorProduct c (i, j)) =
      ∑ p, (U⁻¹).val p (i, j) • b.tensorProduct c p := by
    rw [Basis.tensorProduct_apply, map_tmul, frobenius_basis M b, frobenius_basis N c, sum_tmul,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tmul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Basis.tensorProduct_apply, smul_tmul_smul]
    simp only [U, GeneralLinearGroup.kronecker, Units.inv_mk, kroneckerMap_apply, A, B]
  exact (DFunLike.congr_fun (tensor_frobenius M N) _).trans key

/-- The unit linearized Frobenius module has system matrix `1` in its standard basis. -/
@[simp]
theorem systemMatrix_tensorUnit :
    (𝟙_ (FrobeniusModuleCat σ)).systemMatrix (Basis.singleton Unit R) = 1 := by
  refine ((𝟙_ (FrobeniusModuleCat σ)).systemMatrix_eq_iff _ 1).mpr fun i ↦ ?_
  -- The carrier of the unit is `R` only after unfolding, so the computation is done in `R`.
  have key : σ (Basis.singleton Unit R i) =
      ∑ j, ((1 : GL Unit R)⁻¹).val j i • Basis.singleton Unit R j := by
    simp
  exact (tensorUnit_frobenius_apply _).trans key

end Tensor

section Dual

variable [Fintype ι] [DecidableEq ι]

/-- The system matrix of the dual, in the dual basis, is the inverse transpose `(A⁻¹)ᵀ` of the
system matrix. -/
@[simp]
theorem coe_systemMatrix_dual [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    (M.dual.systemMatrix b.dualBasis : Matrix ι ι R) = ((M.systemMatrix b)⁻¹).valᵀ := by
  let A := M.systemMatrix b
  let U := GeneralLinearGroup.inverseTranspose A
  suffices h : M.dual.systemMatrix b.dualBasis = U from
    (congrArg Units.val h).trans (GeneralLinearGroup.coe_inverseTranspose A)
  have hU : (U⁻¹).val = A.valᵀ := by
    rw [← map_inv, GeneralLinearGroup.coe_inverseTranspose, inv_inv]
  refine (M.dual.systemMatrix_eq_iff b.dualBasis U).mpr fun i ↦ ?_
  rw [frobenius_dual]
  refine (M.eq_dualFrobenius_iff.mpr fun m ↦ ?_).symm
  -- In coordinates the Frobenius is `v ↦ A⁻¹ σ(v)`, and the left side applies row `i` of `A`.
  have hrow : (∑ j, (U⁻¹).val j i • b.dualBasis j) (M.frobenius m) =
      (A.val *ᵥ (b.repr (M.frobenius m) : ι → R)) i := by
    simp [mulVec, dotProduct, hU]
  refine hrow.trans ?_
  rw [repr_frobenius, mulVec_mulVec, Units.mul_inv, one_mulVec, Function.comp_apply]
  exact congrArg σ (b.dualBasis_apply i m).symm

end Dual

section ExtendScalars

variable [Fintype ι] [DecidableEq ι]
  {S : Type u} [CommRing S] {σ' : S →+* S} (f : R →+* S) (h : f.comp σ = σ'.comp f)

/-- The base change along `f` of a linearized Frobenius module has, in the base-changed basis,
the system matrix `f(A)`. -/
theorem systemMatrix_extendScalars :
    letI := f.toAlgebra
    ((extendScalars f h).obj M).systemMatrix (b.baseChange S) =
      GeneralLinearGroup.map f (M.systemMatrix b) := by
  let := f.toAlgebra
  refine (((extendScalars f h).obj M).systemMatrix_eq_iff (b.baseChange S) _).mpr fun i ↦ ?_
  -- The carrier of the base change is `S ⊗[R] M.carrier` only after unfolding, so the
  -- computation is done in the plain tensor product and glued to the Frobenius with `Eq.trans`.
  have key : (σ' 1 ⊗ₜ[R] M.frobenius (b i) : S ⊗[R] M.carrier) =
      ∑ j, ((GeneralLinearGroup.map f (M.systemMatrix b))⁻¹).val j i • b.baseChange S j := by
    rw [map_one, frobenius_basis M b, tmul_sum, ← map_inv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [GeneralLinearGroup.map_apply, Basis.baseChange_apply, tmul_smul,
      algebra_compatible_smul S, RingHom.algebraMap_toAlgebra]
  exact (congrArg ((extendScalars f h).obj M).frobenius (b.baseChange_apply S i)).trans
    ((extendScalars_frobenius_tmul f h M 1 (b i)).trans key)

end ExtendScalars

end TauCeti.FrobeniusModuleCat
