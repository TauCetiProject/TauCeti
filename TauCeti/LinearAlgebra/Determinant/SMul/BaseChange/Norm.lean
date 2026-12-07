/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Transitivity
public import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange
public import TauCeti.RingTheory.TensorProduct.BaseChange.Algebra
import TauCeti.RingTheory.TensorProduct.BaseChange.Norm

/-!
# The determinant of a scalar action after base change, through a relative norm

Let `F` be a commutative ring, `C → k` a map of commutative `F`-algebras with `k` free of finite
rank over `C`, and `V` an `E`-module with a commuting action of `C`, free of finite rank over `E`.
Then `E` acts on `k ⊗_C V` through `V` (`TauCeti.baseChangeModule`), commuting with `k`. This
file proves, after base change to a commutative `F`-algebra `R`, on `R`-points:

`det_{E ⊗_F R}(a | (E ⊗_F R) ⊗_E (k ⊗_C V)) = det_{E ⊗_F R}(Nm_{k ⊗_F R / C ⊗_F R}(a) | V_R)`

for `a ∈ k ⊗_F R`, with `V_R = (E ⊗_F R) ⊗_E V` (`TauCeti.smulDetBaseChange_baseChange`). Here
`k ⊗_F R` is a `C ⊗_F R`-algebra through `algebraMap C k ⊗ id`
(`TauCeti.baseChangeTensorAlgebra`). For the reflex norm of a CM type this is the `R`-points form
of Milne, *Complex Multiplication*, Proposition 1.23. In the basis `1 ⊗ (κ_i ⊗ β_j)` over
`E ⊗_F R`, built from the basis `κ_i ⊗ β_j` of `k ⊗_C V` over `E` (`TauCeti.baseChangeBasis`), the
matrix of `a` is the block matrix whose blocks are the matrices of the entries of the matrix of
multiplication by `a` on `k ⊗_F R`; these commute, so Sylvester's theorem (Mathlib's
`Matrix.det_det`) computes its determinant.

On `R = F = ℤ` and `a ⊗ 1` it gives the identity before base change,
`det_E(a | k ⊗_C V) = det_E(Nm_{k/C}(a) | V)` for `a ∈ k`, `k` free over `C` and `V` free over `E`
(`TauCeti.smulDet_baseChange`). If `k` has infinite rank over `C` or `V` has infinite rank over
`E`, both sides of it are the junk value `1`.

## Main results

* `TauCeti.smulDetBaseChange_baseChange`: the determinant after base change on `k ⊗_C V` is the
  determinant after base change on `V` of the relative norm `Nm_{k ⊗_F R / C ⊗_F R}`.
* `TauCeti.smulDet_baseChange`: `det_E(a | k ⊗_C V) = det_E(Nm_{k/C}(a) | V)`.

## References

* J. S. Milne, *Complex Multiplication*, §1, Proposition 1.23, p.16.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {F C k R : Type*} [CommRing F] [CommRing C] [CommRing k] [CommRing R] [Algebra F C]
  [Algebra F k] [Algebra C k] [IsScalarTower F C k] [Algebra F R]

attribute [local instance] baseChangeTensorAlgebra isScalarTower_baseChangeTensorAlgebra

variable (E V : Type*) [CommRing E] [Algebra F E] [AddCommGroup V] [Module E V] [Module C V]
  [SMulCommClass E C V] [Module F V] [IsScalarTower F E V] [IsScalarTower F C V]

-- `TauCeti.baseChangeModule` would also give a second `F`-module structure on `k ⊗_C V`, through
-- `V`; at low priority, `F` acts through `k` (`TensorProduct.leftModule`).
attribute [local instance 100] baseChangeModule
attribute [local instance] smulCommClass_baseChangeModule isScalarTower_baseChangeModule

/-- **The determinant after base change through a relative norm.** For `k` free of finite rank
over `C`, `V` free of finite rank over `E` and `a ∈ k ⊗_F R`, the determinant over `E ⊗_F R` of
`a` acting on `(E ⊗_F R) ⊗_E (k ⊗_C V)` is that of `Nm_{k ⊗_F R / C ⊗_F R}(a)` acting on
`(E ⊗_F R) ⊗_E V`. On `R = F = ℤ` at `a ⊗ 1`, together with
`TauCeti.norm_baseChangeTensorAlgebra_tmul_one`, this gives the finite-rank case of
`TauCeti.smulDet_baseChange`. -/
theorem smulDetBaseChange_baseChange [Module.Free C k] [Module.Finite C k] [Module.Free E V]
    [Module.Finite E V] (a : k ⊗[F] R) :
    smulDetBaseChange F E k (k ⊗[C] V) R a =
      smulDetBaseChange F E C V R (Algebra.norm (C ⊗[F] R) a) := by
  classical
  have : SMulCommClass C E V := .symm E C V
  have : SMulCommClass k E (k ⊗[C] V) := .symm E k _
  let κ := Module.Free.chooseBasis C k
  let β := Module.Free.chooseBasis E V
  let γ := baseChangeBasis κ β
  let bW := Algebra.TensorProduct.basis (E ⊗[F] R) γ
  let bV := Algebra.TensorProduct.basis (E ⊗[F] R) β
  -- The matrix in `1 ⊗ β` of the action of `C ⊗_F R` on `(E ⊗_F R) ⊗_E V`, as a ring hom.
  let f : C ⊗[F] R →+* Matrix (Module.Free.ChooseBasisIndex E V)
      (Module.Free.ChooseBasisIndex E V) (E ⊗[F] R) :=
    (LinearMap.toMatrixAlgEquiv bV).toRingHom.comp (baseChangeSMulAlgHom F E C V R).toRingHom
  have hf (t : C ⊗[F] R) :
      LinearMap.toMatrix bV bV (baseChangeSMulAlgHom F E C V R t) = f t := by
    ext
    simp [f, LinearMap.toMatrix_apply, LinearMap.toMatrixAlgEquiv_apply]
  rw [smulDetBaseChange_apply, smulDetBaseChange_apply, ← LinearMap.det_toMatrix bW,
    ← LinearMap.det_toMatrix bV,
    Algebra.norm_eq_matrix_det (isPushout_baseChangeTensorAlgebra.out.basis κ), hf, Matrix.det_det]
  congr 1
  -- Both matrices are additive in `a`; on `x ⊗ r` the entry at `((i, j), (i', j'))` is the
  -- `(j, j')` entry of the matrix of `κ.repr (x * κ i') i ∈ C` acting on `V`, times `1 ⊗ r`.
  ext ⟨i, j⟩ ⟨i', j'⟩
  induction a with
  | add x y hx hy =>
    simp only [map_add, Matrix.add_apply, Matrix.comp_apply, Matrix.map_apply] at hx hy ⊢
    rw [hx, hy]
  | tmul x r =>
    -- The `(i, i')` entry of the norm matrix of `x ⊗ r` is `κ.repr (x * κ i') i ⊗ r`.
    rw [Matrix.comp_apply, Matrix.map_apply, leftMulMatrix_baseChangeTensorAlgebra_basis_tmul,
      Algebra.leftMulMatrix_eq_repr_mul]
    simp [f, bW, bV, γ, LinearMap.toMatrix_apply, LinearMap.toMatrixAlgEquiv_apply,
      Algebra.TensorProduct.basis_repr_tmul, Algebra.TensorProduct.algebraMap_apply,
      TensorProduct.smul_tmul']

section NoBaseChange

variable {C k E V : Type*} [CommRing C] [CommRing k] [Algebra C k] [CommRing E] [AddCommGroup V]
  [Module E V] [Module C V] [SMulCommClass E C V]

/-- On `R = F = ℤ`, `TauCeti.smulDetBaseChange_baseChange` at `a ⊗ 1` is the identity
`det_E(a | k ⊗_C V) ⊗ 1 = det_E(Nm_{k/C}(a) | V) ⊗ 1`. -/
private theorem smulDet_baseChange_of_finite [Module.Free C k] [Module.Finite C k]
    [Module.Free E V] [Module.Finite E V] (a : k) :
    smulDet E k (k ⊗[C] V) a = smulDet E C V (Algebra.norm C a) := by
  classical
  have h := smulDetBaseChange_baseChange (F := ℤ) (C := C) (k := k) (R := ℤ) E V (a ⊗ₜ 1)
  let γ := baseChangeBasis (Module.Free.chooseBasis C k) (Module.Free.chooseBasis E V)
  have : Module.Free E (k ⊗[C] V) := .of_basis γ
  have : Module.Finite E (k ⊗[C] V) := .of_basis γ
  rw [norm_baseChangeTensorAlgebra_tmul_one, smulDetBaseChange_tmul_one,
    smulDetBaseChange_tmul_one] at h
  -- `E ⊗_ℤ ℤ ≃ E` sends `x ⊗ 1` to `x`.
  simpa using congrArg (Algebra.TensorProduct.rid ℤ ℤ E) h

/-- **Base change of the determinant of a scalar action.** For `a ∈ k`,
`det_E(a | k ⊗_C V) = det_E(Nm_{k/C}(a) | V)` for `k` free over `C` and `V` free over `E`. If `k`
has infinite rank over `C` or `V` has infinite rank over `E`, both sides are the junk value `1`. -/
theorem smulDet_baseChange [Module.Free C k] [Module.Free E V] (a : k) :
    smulDet E k (k ⊗[C] V) a = smulDet E C V (Algebra.norm C a) := by
  by_cases h : Module.Finite C k ∧ Module.Finite E V
  · obtain ⟨_, _⟩ := h
    exact smulDet_baseChange_of_finite a
  nontriviality E
  rcases subsingleton_or_nontrivial k with _ | _
  · -- If `k = 0`, then `a = 1`.
    rw [Subsingleton.elim a 1, map_one, map_one, map_one]
  have : SMulCommClass k E (k ⊗[C] V) := .symm E k _
  have : SMulCommClass C E V := .symm E C V
  let κ := Module.Free.chooseBasis C k
  let β := Module.Free.chooseBasis E V
  have : Nonempty (Module.Free.ChooseBasisIndex C k) := κ.index_nonempty
  cases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex E V) with
  | inl _ =>
    -- `V = 0`, so `k ⊗_C V = 0`.
    have : Subsingleton V := β.repr.toEquiv.subsingleton
    have : Subsingleton (k ⊗[C] V) := (baseChangeBasis κ β).repr.toEquiv.subsingleton
    rw [smulDet_apply, smulDet_apply, LinearMap.det_eq_one_of_subsingleton,
      LinearMap.det_eq_one_of_subsingleton]
  | inr _ =>
    -- One of the bases `κ` and `β`, hence `κ ⊗ β`, is infinite.
    rcases not_and_or.1 h with hk | hV
    · have : Infinite (Module.Free.ChooseBasisIndex C k) :=
        not_finite_iff_infinite.1 fun _ ↦ hk (Module.Finite.of_basis κ)
      rw [Algebra.norm_eq_one_of_not_module_finite hk, map_one, smulDet_apply,
        LinearMap.det_eq_one_of_not_module_finite
          (Module.not_finite_of_infinite_basis (baseChangeBasis κ β))]
    · have : Infinite (Module.Free.ChooseBasisIndex E V) :=
        not_finite_iff_infinite.1 fun _ ↦ hV (Module.Finite.of_basis β)
      rw [smulDet_apply, smulDet_apply, LinearMap.det_eq_one_of_not_module_finite hV,
        LinearMap.det_eq_one_of_not_module_finite
          (Module.not_finite_of_infinite_basis (baseChangeBasis κ β))]

end NoBaseChange

end TauCeti
