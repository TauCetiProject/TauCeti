/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import TauCeti.LinearAlgebra.TensorProduct.Kernel
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-!
# Invariant submodules under scalar extension

Scalar extension preserves invariant submodules over semirings. Over rings this also identifies
invariant kernels of scalar-extended quotient maps, without a flatness assumption on the
coefficient algebra.

On the scalar extension of an `O`-algebra `D`, invariance under the action of `x : O` is invariance
under left multiplication by the image of `x` in `D`
(`Submodule.mem_invtSubmodule_baseChange_lsmul_iff`).
-/

public section

/-- Scalar extension preserves invariant submodules over semirings. -/
theorem Submodule.baseChange_mem_invtSubmodule {A B P : Type*} [CommSemiring A] [Semiring B]
    [Algebra A B] [AddCommMonoid P] [Module A P] (N : Submodule A P)
    {s : Module.End A P} (hN : N ∈ Module.End.invtSubmodule s) :
    N.baseChange B ∈ Module.End.invtSubmodule (s.baseChange B) :=
  (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mpr fun _ hx ↦
    Submodule.baseChange_apply_mem_baseChange
      ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hN) hx

/-- Scalar extension preserves invariance of the kernel of a quotient map. -/
theorem Submodule.ker_baseChange_mkQ_mem_invtSubmodule {A B P : Type*} [CommRing A] [Ring B]
    [Algebra A B] [AddCommGroup P] [Module A P] (N : Submodule A P)
    {s : Module.End A P} (hN : N ∈ Module.End.invtSubmodule s) :
    (N.mkQ.baseChange B).ker ∈ Module.End.invtSubmodule (s.baseChange B) := by
  rw [LinearMap.ker_baseChange_of_surjective B _ N.mkQ_surjective, Submodule.ker_mkQ]
  exact N.baseChange_mem_invtSubmodule hN

/-- For an algebra `D` over an `R`-algebra `O`, a submodule of `A ⊗[R] D` is stable under the scalar
action of `x : O` on `D` if and only if it is stable under left multiplication by the image of `x`
in `D`. -/
theorem Submodule.mem_invtSubmodule_baseChange_lsmul_iff {R O A D : Type*} [CommSemiring R]
    [CommSemiring O] [Algebra R O] [Semiring A] [Algebra R A] [Semiring D] [Algebra R D]
    [Algebra O D] [IsScalarTower R O D] (N : Submodule A (TensorProduct R A D)) (x : O) :
    N ∈ Module.End.invtSubmodule ((Algebra.lsmul R R D x).baseChange A) ↔
      N ∈ Module.End.invtSubmodule ((LinearMap.mulLeft R (algebraMap O D x)).baseChange A) := by
  have h : Algebra.lsmul R R D x = LinearMap.mulLeft R (algebraMap O D x) :=
    LinearMap.ext fun d ↦ Algebra.smul_def x d
  rw [h]
