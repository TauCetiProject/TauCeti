/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Dual
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Matrix rules for operations on linearized Frobenius modules

In a finite basis a linearized Frobenius module has a system matrix `A`, for which the Frobenius
acts on coordinates by `v ↦ A⁻¹ σ(v)`. This file computes the system matrices of the modules
built by the operations on linearized Frobenius modules, in the bases built from given bases:

* the direct sum `M ⊞ N` has the block diagonal matrix `fromBlocks A 0 0 B`;
* the tensor product `M ⊗ N` has the Kronecker product `A ⊗ₖ B`, and the unit has matrix `1`;
* the dual `M.dual` has the inverse transpose `(A⁻¹)ᵀ` in the dual basis;
* the base change along `f` with `f ∘ σ = σ' ∘ f` has the matrix `f(A)`, and the base change of a
  horizontal map with matrix `H` has the matrix `f(H)`.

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
  (b.prod c).map ((forget σ).mapBiprodLinearEquiv M N).symm

-- In both formulas the final equality identifies the action of the forgetful functor
-- on the inclusion with its underlying linear map.
@[simp]
theorem biprodBasis_inl (i : ι) :
    biprodBasis b c (Sum.inl i) = (biprod.inl : M ⟶ M ⊞ N).hom.f (b i) := by
  have hp : b.prod c (Sum.inl i) = (b i, 0) := by simp
  refine (Basis.map_apply _ _ _).trans ((congrArg _ hp).trans ?_)
  refine ((forget σ).mapBiprodLinearEquiv_symm_apply M N (b i, 0)).trans ?_
  simp only [map_zero, add_zero]
  rfl

@[simp]
theorem biprodBasis_inr (k : κ) :
    biprodBasis b c (Sum.inr k) = (biprod.inr : N ⟶ M ⊞ N).hom.f (c k) := by
  have hp : b.prod c (Sum.inr k) = (0, c k) := by simp
  refine (Basis.map_apply _ _ _).trans ((congrArg _ hp).trans ?_)
  refine ((forget σ).mapBiprodLinearEquiv_symm_apply M N (0, c k)).trans ?_
  simp only [map_zero, zero_add]
  rfl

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

/-- The basis `1 ⊗ bᵢ` of the base change along `f` of a linearized Frobenius module with basis
`(bᵢ)`. -/
def extendScalarsBasis {ι : Type*} (b : Basis ι R M.carrier) :
    Basis ι S ((extendScalars f h).obj M).carrier :=
  ModuleCat.ExtendScalars.basis f b

@[simp]
theorem extendScalarsBasis_apply {ι : Type*} (b : Basis ι R M.carrier) (i : ι) :
    extendScalarsBasis f h b i = ModuleCat.ExtendScalars.oneTmul f M.carrier (b i) :=
  ModuleCat.ExtendScalars.basis_apply f b i

/-- With `S` an `R`-algebra through `f`, the basis `1 ⊗ bᵢ` is the base change of `b`. -/
theorem extendScalarsBasis_eq_baseChange {ι : Type*} (b : Basis ι R M.carrier) :
    letI := f.toAlgebra
    extendScalarsBasis f h b = b.baseChange S := by
  let := f.toAlgebra
  exact Basis.eq_of_apply_eq fun i ↦ (extendScalarsBasis_apply f h b i).trans
    ((ModuleCat.ExtendScalars.oneTmul_apply f _ _).trans (b.baseChange_apply S i).symm)

/-- Changes of basis are compatible with base change. -/
@[simp]
theorem extendScalarsBasis_toMatrix_extendScalarsBasis {ι κ : Type*} (b : Basis ι R M.carrier)
    (b' : Basis κ R M.carrier) :
    (extendScalarsBasis f h b).toMatrix (extendScalarsBasis f h b') = (b.toMatrix b').map f := by
  let := f.toAlgebra
  rw [extendScalarsBasis_eq_baseChange, extendScalarsBasis_eq_baseChange]
  exact b.baseChange_toMatrix_baseChange b'

/-- In the basis `1 ⊗ bᵢ` the base change along `f` has system matrix `f(A)`. -/
@[simp]
theorem systemMatrix_extendScalarsBasis :
    ((extendScalars f h).obj M).systemMatrix (extendScalarsBasis f h b) =
      GeneralLinearGroup.map f (M.systemMatrix b) :=
  (congrArg _ (extendScalarsBasis_eq_baseChange f h b)).trans (M.systemMatrix_extendScalars b f h)

/-- A module over `S` whose system matrix in a basis `b'` is `f(A)`, for `A` the system matrix of
`M` in the basis `b`, is the base change of `M` by the isomorphism `1 ⊗ bᵢ ↦ b'ᵢ`. -/
def extendScalarsIsoOfSystemMatrixEq {N' : FrobeniusModuleCat σ'} (b' : Basis ι S N'.carrier)
    (hb' : GeneralLinearGroup.map f (M.systemMatrix b) = N'.systemMatrix b') :
    (extendScalars f h).obj M ≅ N' :=
  isoOfSystemMatrixEq (extendScalarsBasis f h b) b'
    (congrArg Units.val ((systemMatrix_extendScalarsBasis b f h).trans hb'))

/-- The isomorphism of `extendScalarsIsoOfSystemMatrixEq` sends `1 ⊗ bᵢ` to `b'ᵢ`. -/
@[simp]
theorem extendScalarsIsoOfSystemMatrixEq_hom_hom_f_oneTmul {N' : FrobeniusModuleCat σ'}
    (b' : Basis ι S N'.carrier)
    (hb' : GeneralLinearGroup.map f (M.systemMatrix b) = N'.systemMatrix b') (i : ι) :
    (extendScalarsIsoOfSystemMatrixEq b f h b' hb').hom.hom.f.hom
        (ModuleCat.ExtendScalars.oneTmul f M.carrier (b i)) = b' i := by
  rw [extendScalarsIsoOfSystemMatrixEq, isoOfSystemMatrixEq_hom_hom_f,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom]
  exact (congrArg _ (extendScalarsBasis_apply f h b i).symm).trans
    ((extendScalarsBasis f h b).equiv_apply i b' (Equiv.refl _))

/-- The inverse of the isomorphism of `extendScalarsIsoOfSystemMatrixEq` sends `b'ᵢ` to `1 ⊗ bᵢ`. -/
@[simp]
theorem extendScalarsIsoOfSystemMatrixEq_inv_hom_f_apply {N' : FrobeniusModuleCat σ'}
    (b' : Basis ι S N'.carrier)
    (hb' : GeneralLinearGroup.map f (M.systemMatrix b) = N'.systemMatrix b') (i : ι) :
    (extendScalarsIsoOfSystemMatrixEq b f h b' hb').inv.hom.f.hom (b' i) =
      ModuleCat.ExtendScalars.oneTmul f M.carrier (b i) := by
  rw [extendScalarsIsoOfSystemMatrixEq, isoOfSystemMatrixEq_inv_hom_f,
    LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom]
  exact ((LinearEquiv.symm_apply_eq _).mpr
    ((extendScalarsBasis f h b).equiv_apply i b' (Equiv.refl _)).symm).trans
      (extendScalarsBasis_apply f h b i)

-- `simp↓`: `extendScalars_map_hom_f` would otherwise rewrite the underlying map first.
/-- The base change along `f` of a horizontal map with matrix `H` has matrix `f(H)` in the bases
`1 ⊗ bᵢ` and `1 ⊗ cₖ`. -/
@[simp↓]
theorem toMatrix_extendScalarsBasis_extendScalars_map [Finite κ] (φ : M ⟶ N) :
    LinearMap.toMatrix (extendScalarsBasis f h b) (extendScalarsBasis f h c)
        ((extendScalars f h).map φ).hom.f.hom =
      (LinearMap.toMatrix b c φ.hom.f.hom).map f := by
  let := f.toAlgebra
  rw [extendScalarsBasis_eq_baseChange, extendScalarsBasis_eq_baseChange, extendScalars_map_hom_f]
  exact b.toMatrix_baseChange_baseChange c φ.hom.f.hom

/-- Let `M` and `N` have finite bases and system matrices `A` and `B`, and let `f` be injective. If
every horizontal matrix over `S` from `f(A)` to `f(B)` has entries in the image of `f`, then base
change along `f` is a bijection from the maps `M ⟶ N` to the maps between the base changes. -/
theorem bijective_extendScalars_map_of_basis [Fintype κ] [DecidableEq κ]
    (hf : Function.Injective f)
    (hlift : ∀ H₀ : Matrix κ ι S,
      H₀.map σ' * (M.systemMatrix b).val.map f = (N.systemMatrix c).val.map f * H₀ →
        ∃ H : Matrix κ ι R, H.map f = H₀) :
    Function.Bijective ((extendScalars f h).map : (M ⟶ N) → _) := by
  have hmap (φ : M ⟶ N) := toMatrix_extendScalarsBasis_extendScalars_map b c f h φ
  refine ⟨fun φ ψ hφψ ↦ (homEquivMatrix b c).injective (Subtype.ext ?_), fun w ↦ ?_⟩
  · rw [homEquivMatrix_apply, homEquivMatrix_apply]
    exact Matrix.map_injective hf ((hmap φ).symm.trans
      ((congrArg (fun w ↦ LinearMap.toMatrix _ _ w.hom.f.hom) hφψ).trans (hmap ψ)))
  · have hw := (map_comp_linearization_hom_iff_toMatrix (extendScalarsBasis f h b)
      (extendScalarsBasis f h c) w.hom.f).mp w.hom.h
    rw [systemMatrix_extendScalarsBasis, systemMatrix_extendScalarsBasis,
      GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_map_apply] at hw
    obtain ⟨H, hH⟩ := hlift _ hw
    have hhor : H.map σ * (M.systemMatrix b).val = (N.systemMatrix c).val * H := by
      have hσ : (H.map σ).map f = (H.map f).map σ' := Matrix.ext fun k l ↦ congr($h (H k l))
      refine Matrix.map_injective hf
        ((Matrix.map_mul ..).trans (Eq.trans ?_ (Matrix.map_mul ..).symm))
      rw [hσ, hH]
      exact hw
    refine ⟨(homEquivMatrix b c).symm ⟨H, hhor⟩, (homEquivMatrix (extendScalarsBasis f h b)
      (extendScalarsBasis f h c)).injective (Subtype.ext ?_)⟩
    rw [homEquivMatrix_apply, homEquivMatrix_apply, hmap, homEquivMatrix_symm_apply_hom_f_hom,
      LinearMap.toMatrix_toLin, hH]

variable (M)

/-- A family is fixed after scalar extension exactly when its matrix of columns `X` in
the extended basis solves `f(A⁻¹) * σ'(X) = X`, where `A` is the original system matrix. -/
theorem forall_extendScalars_frobenius_eq_self_iff :
    letI := f.toAlgebra
    ∀ v : κ → ((extendScalars f h).obj M).carrier,
      (∀ i, ((extendScalars f h).obj M).frobenius (v i) = v i) ↔
        f.mapMatrix ((M.systemMatrix b)⁻¹).val *
          ((b.baseChange S).toMatrix v).map σ' = (b.baseChange S).toMatrix v := by
  let := f.toAlgebra
  intro v
  -- The carrier unfolds to S ⊗[R] M.carrier. Rewriting that dependent type would
  -- also transport the module structure, so supply the extended basis directly.
  have hfixed := ((extendScalars f h).obj M).forall_frobenius_eq_self_iff (b.baseChange S) v
  rw [M.systemMatrix_extendScalars b f h, ← map_inv] at hfixed
  simp only [Matrix.GeneralLinearGroup.map, Units.coe_map, RingHom.coe_toMonoidHom] at hfixed
  exact hfixed

end ExtendScalars

end TauCeti.FrobeniusModuleCat
