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

* `TauCeti.continuous_comm_smulDetBaseChange_comm`: the swapped determinant is continuous, through
  its matrix description `TauCeti.comm_smulDetBaseChange_comm_eq_det`.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (F : Type*) [CommRing F] (E : Type*) [CommRing E] [Algebra F E]
  (k : Type*) [CommRing k] [Algebra F k]
  (V : Type*) [AddCommGroup V] [Module E V] [Module k V] [SMulCommClass E k V]
  [Module F V] [IsScalarTower F E V] [IsScalarTower F k V]
  (R : Type*) [CommRing R] [Algebra F R]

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
