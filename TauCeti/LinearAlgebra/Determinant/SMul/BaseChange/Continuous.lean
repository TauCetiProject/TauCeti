/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange

/-!
# Continuity of the determinant of a commuting scalar action after base change

Let `F` be a commutative ring, `E` and `k` commutative `F`-algebras, `E` finite over `F`, and `V`
a free `E`-module of finite rank with a commuting action of `k`. For a topological commutative
`F`-algebra `R`, give `R ⊗_F k` and `R ⊗_F E` their module topologies over `R`. Then the
determinant `TauCeti.smulDetBaseChange F E k V R : k ⊗_F R → E ⊗_F R`, read on `R ⊗_F k` and
`R ⊗_F E` by swapping the tensor factors, is continuous: in a basis of `V` it is the determinant
of a matrix whose entries are `R`-linear in the argument.

## Main results

* `TauCeti.comm_smulDetBaseChange_comm_eq_det`: the swapped determinant is the determinant of the
  matrix of base changes `R ⊗_F k → R ⊗_F E` of the entries of `a ↦ (a | V)` in a basis of `V`.
* `TauCeti.continuous_comm_smulDetBaseChange_comm`: it is continuous.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (F : Type*) [CommRing F] (E : Type*) [CommRing E] [Algebra F E]
  (k : Type*) [CommRing k] [Algebra F k]
  (V : Type*) [AddCommGroup V] [Module E V] [Module k V] [SMulCommClass E k V]
  [Module F V] [IsScalarTower F E V] [IsScalarTower F k V]
  (R : Type*) [CommRing R] [Algebra F R]

/-- The `(i, j)` entry of the matrix of `a | V` in a basis `b` of `V` over `E`, as an `F`-linear
map `k → E`. -/
noncomputable def smulMatrixEntry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι E V) (i j : ι) : k →ₗ[F] E :=
  haveI : SMulCommClass k E V := .symm E k V
  { toFun a := LinearMap.toMatrix b b (Algebra.lsmul F E V a) i j
    map_add' a a' := by simp
    map_smul' c a := by
      rw [Algebra.smul_def, map_mul, AlgHom.commutes,
        IsScalarTower.algebraMap_apply F E (Module.End E V), LinearMap.toMatrix_mul,
        LinearMap.toMatrix_algebraMap]
      simp [Algebra.smul_def] }

variable {F E k V} in
/-- `smulMatrixEntry b i j a` is the `(i, j)` entry of the matrix of `a | V` in the basis `b`. -/
theorem smulMatrixEntry_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι E V) (i j : ι) (a : k) :
    haveI : SMulCommClass k E V := .symm E k V
    smulMatrixEntry F E k V b i j a = LinearMap.toMatrix b b (Algebra.lsmul F E V a) i j :=
  (rfl)

/-- **The swapped determinant in a basis.** For a basis `b` of `V` over `E` and `x ∈ R ⊗_F k`,
the determinant `smulDetBaseChange` at the swapped argument, swapped back to `R ⊗_F E`, is the
determinant of the matrix with entries `(smulMatrixEntry b i j).baseChange R x`. -/
theorem comm_smulDetBaseChange_comm_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι E V) (x : R ⊗[F] k) :
    Algebra.TensorProduct.comm F E R
        (smulDetBaseChange F E k V R (Algebra.TensorProduct.comm F R k x)) =
      (Matrix.of fun i j ↦ (smulMatrixEntry F E k V b i j).baseChange R x).det := by
  have : SMulCommClass k E V := .symm E k V
  rw [smulDetBaseChange_apply,
    ← LinearMap.det_toMatrix (Algebra.TensorProduct.basis (E ⊗[F] R) b)]
  refine (RingHom.map_det (Algebra.TensorProduct.comm F E R : E ⊗[F] R →+* R ⊗[F] E) _).trans ?_
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    simp [toMatrix_baseChangeSMulAlgHom_tmul, smulMatrixEntry_apply]
  | add x y hx hy => simp only [map_add, Matrix.add_apply, hx, hy]

/-- **Continuity of the determinant after base change.** For `E` finite over `F`, `V` free of
finite rank over `E` and a topological `F`-algebra `R`, the determinant
`TauCeti.smulDetBaseChange F E k V R`, read on `R ⊗_F k → R ⊗_F E` by swapping the tensor factors,
is continuous for the module topologies over `R`. -/
theorem continuous_comm_smulDetBaseChange_comm [Module.Finite F E] [Module.Free E V]
    [Module.Finite E V] [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace (R ⊗[F] k)] [IsModuleTopology R (R ⊗[F] k)]
    [TopologicalSpace (R ⊗[F] E)] [IsModuleTopology R (R ⊗[F] E)] :
    Continuous fun x : R ⊗[F] k ↦ Algebra.TensorProduct.comm F E R
      (smulDetBaseChange F E k V R (Algebra.TensorProduct.comm F R k x)) := by
  classical
  have := IsModuleTopology.isTopologicalRing R (R ⊗[F] E)
  let b := Module.Free.chooseBasis E V
  simp_rw [comm_smulDetBaseChange_comm_eq_det F E k V R b]
  exact (continuous_matrix fun i j ↦
    IsModuleTopology.continuous_of_linearMap (R := R)
      ((smulMatrixEntry F E k V b i j).baseChange R)).matrix_det

end TauCeti
