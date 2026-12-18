/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Alternating coordinate matrices of exterior two-forms

A basis of a module gives a coordinate matrix for a bivector by evaluating its induced
bilinear form on pairs of dual coordinates. The entries above the diagonal give the coefficients
of the wedge-basis expansion. The matrices transform by congruence under linear maps and
entrywise under scalar extension.
-/

public section

open scoped Matrix TensorProduct

namespace Module.Basis

variable {R M N ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The alternating matrix of an exterior two-form `ω : ⋀[R]^2 M` relative to a basis `b`. -/
noncomputable def toAlternatingMatrix (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) :
    Matrix ι ι R :=
  LinearMap.BilinForm.toMatrixAux b.coord (exteriorPower.toDualBilin ω)

/-- Entry `(i, j)` of `b.toAlternatingMatrix ω`. -/
@[simp] theorem toAlternatingMatrix_apply (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) (i j : ι) :
    b.toAlternatingMatrix ω i j = exteriorPower.toDualBilin ω (b.coord i) (b.coord j) := by
  exact LinearMap.BilinForm.toMatrixAux_apply _ _ _ _

/-- Alternating matrix of a pure bivector `u ∧ v`. -/
theorem toAlternatingMatrix_ιMulti_two (b : Module.Basis ι R M) (u v : M) (i j : ι) :
    b.toAlternatingMatrix (exteriorPower.ιMulti R 2 ![u, v]) i j =
      b.coord i u * b.coord j v - b.coord j u * b.coord i v :=
  exteriorPower.toDualBilin_ιMulti_two u v _ _

/-- `b.toAlternatingMatrix ω` has zero diagonal. -/
theorem toAlternatingMatrix_diag (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) (i : ι) :
    b.toAlternatingMatrix ω i i = 0 := exteriorPower.toDualBilin_self ω _

/-- `b.toAlternatingMatrix ω` is skew-symmetric. -/
@[simp] theorem toAlternatingMatrix_transpose (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) :
    (b.toAlternatingMatrix ω)ᵀ = -b.toAlternatingMatrix ω := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, toAlternatingMatrix_apply,
    toAlternatingMatrix_apply, exteriorPower.toDualBilin_swap]

/-- The zero exterior two-form has zero coordinate matrix. -/
@[simp] theorem toAlternatingMatrix_zero (b : Module.Basis ι R M) :
    b.toAlternatingMatrix 0 = 0 := by
  rw [toAlternatingMatrix, exteriorPower.toDualBilin_zero, map_zero]

/-- `toAlternatingMatrix` is additive in the two-form. -/
@[simp] theorem toAlternatingMatrix_add (b : Module.Basis ι R M) (ω₁ ω₂ : ⋀[R]^2 M) :
    b.toAlternatingMatrix (ω₁ + ω₂) = b.toAlternatingMatrix ω₁ + b.toAlternatingMatrix ω₂ := by
  simp only [toAlternatingMatrix, exteriorPower.toDualBilin_add, map_add]

/-- `toAlternatingMatrix` is `R`-homogeneous in the two-form. -/
@[simp] theorem toAlternatingMatrix_smul (b : Module.Basis ι R M) (c : R) (ω : ⋀[R]^2 M) :
    b.toAlternatingMatrix (c • ω) = c • b.toAlternatingMatrix ω := by
  simp only [toAlternatingMatrix, exteriorPower.toDualBilin_smul, map_smul]

/-- The matrix of `exteriorPower.toDualBilin ω` in `b.dualBasis` is `b.toAlternatingMatrix ω`. -/
theorem toMatrix_dualBasis_toDualBilin [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M)
    (ω : ⋀[R]^2 M) :
    LinearMap.BilinForm.toMatrix b.dualBasis (exteriorPower.toDualBilin ω) =
      b.toAlternatingMatrix ω := by
  rw [← LinearMap.BilinForm.toMatrixAux_eq, Module.Basis.coe_dualBasis, toAlternatingMatrix]

/-- Expanding an exterior two-form `ω` in the basis `b i ∧ b j` (`i < j`). -/
theorem sum_toAlternatingMatrix_smul_ιMulti [LinearOrder ι] [Fintype ι]
    (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) :
    ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2),
        b.toAlternatingMatrix ω p.1 p.2 • exteriorPower.ιMulti R 2 ![b p.1, b p.2] = ω := by
  classical
  let e (s : Set.powersetCard ι 2) := Set.powersetCard.ofFinEmbEquiv.symm s
  refine Eq.trans ?_ ((b.exteriorPower 2).sum_repr ω)
  symm
  refine Finset.sum_bij (fun s _ ↦ (e s 0, e s 1)) (fun s _ ↦ by simp) ?_ ?_ ?_
  · intro s _ t _ h
    apply Set.powersetCard.ofFinEmbEquiv.symm.injective
    apply DFunLike.ext
    exact Fin.forall_fin_two (p := fun k ↦ e s k = e t k) |>.2
      ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨i, j⟩ hij
    have hlt : i < j := by simpa using hij
    let f : Fin 2 ↪o ι := OrderEmbedding.ofStrictMono ![i, j] (by
      refine Fin.strictMono_iff_lt_succ.2 fun k ↦ ?_
      fin_cases k
      exact hlt)
    refine ⟨Set.powersetCard.ofFinEmbEquiv f, Finset.mem_univ _, ?_⟩
    simp [e, f]
  · intro s _
    have hvec : b ∘ e s = ![b (e s 0), b (e s 1)] := (FinVec.etaExpand_eq _).symm
    have hcoord : b.coord ∘ e s = ![b.coord (e s 0), b.coord (e s 1)] :=
      (FinVec.etaExpand_eq _).symm
    rw [exteriorPower.basis_repr_apply, exteriorPower.basis_apply, exteriorPower.ιMultiDual,
      exteriorPower.ιMulti_family, exteriorPower.ιMulti_family]
    rw [hvec, hcoord, toAlternatingMatrix_apply, exteriorPower.toDualBilin_apply]

/-- Transformation of `toAlternatingMatrix` under a linear map `f`. -/
theorem toAlternatingMatrix_map [Fintype ι]
    (b : Module.Basis ι R M) (c : Module.Basis κ R N) (f : M →ₗ[R] N) (ω : ⋀[R]^2 M) :
    c.toAlternatingMatrix (exteriorPower.map 2 f ω) =
      c.toMatrix (f ∘ b) * b.toAlternatingMatrix ω * (c.toMatrix (f ∘ b))ᵀ := by
  classical
  ext i j
  rw [toAlternatingMatrix_apply, exteriorPower.toDualBilin_map, LinearMap.BilinForm.comp_apply,
    LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b.dualBasis,
    toMatrix_dualBasis_toDualBilin, Matrix.mul_mul_apply]
  simp only [Module.Basis.dualBasis_repr, LinearMap.dualMap_apply, Module.Basis.toMatrix_apply,
    Function.comp_apply, Module.Basis.coord_apply, Matrix.transpose_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]

open exteriorPower in
/-- Alternating coordinate matrices commute with base change in the extended basis. -/
theorem toAlternatingMatrix_baseChange (b : Module.Basis ι R M)
    (A : Type*) [CommRing A] [Algebra R A] (ω : ⋀[R]^2 M) :
    (b.baseChange A).toAlternatingMatrix
        (exteriorPower.baseChangeEquiv R M A 2 (1 ⊗ₜ[R] ω)) =
      (b.toAlternatingMatrix ω).map (algebraMap R A) := by
  let bA := b.baseChange A
  ext i j
  let lhs : ⋀[R]^2 M →ₗ[R] A :=
    { toFun := fun x ↦ bA.toAlternatingMatrix (baseChangeEquiv R M A 2 (1 ⊗ₜ[R] x)) i j
      map_add' := fun x y ↦ by simp [TensorProduct.tmul_add]
      map_smul' := fun r x ↦ by simp [TensorProduct.tmul_smul, ← algebraMap_smul A] }
  let rhs : ⋀[R]^2 M →ₗ[R] A :=
    (Algebra.linearMap R A).comp (pairingDual R M 2 (ιMulti R 2 ![b.coord i, b.coord j]))
  have hL : lhs = rhs := exteriorPower.linearMap_ext_ιMulti_two fun u v ↦ by
    have hbc : baseChangeEquiv R M A 2 (1 ⊗ₜ[R] ιMulti R 2 ![u, v]) =
        ιMulti A 2 ![1 ⊗ₜ[R] u, 1 ⊗ₜ[R] v] := by
      rw [baseChangeEquiv_tmul_ιMulti, one_smul]
      exact congrArg _ (FinVec.map_eq (fun x : M ↦ (1 : A) ⊗ₜ[R] x) ![u, v]).symm
    simp [lhs, rhs, hbc, bA, Module.Basis.coord_apply, toDualBilin_apply, pairingDual_ιMulti_ιMulti,
      Matrix.det_fin_two, Algebra.smul_def, mul_comm]
  simpa [lhs, rhs, bA, toDualBilin_apply] using LinearMap.congr_fun hL ω

end Module.Basis
