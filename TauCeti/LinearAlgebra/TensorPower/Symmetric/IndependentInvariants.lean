/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Flat
public import TauCeti.LinearAlgebra.TensorPower.Symmetric.Basic
import Mathlib.Data.Fintype.Perm
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Independent permutation invariance in tensor powers

Under flatness hypotheses, the tensor product of the symmetric submodules embeds in
the tensor product of ordinary powers. Its image is the submodule fixed by permutations
in each block independently. This gives a criterion for lifting constructions, such as
the determinant insertion, from ordinary tensors to pairs of symmetric tensors.
-/

public section

open scoped TensorProduct
open PiTensorProduct LinearMap

namespace TensorPower

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The degree-zero symmetric tensors are flat over the scalar ring. -/
instance flat_symmetricTensors_zero : Module.Flat R (symmetricTensors R M 0) :=
  Module.Flat.of_linearEquiv (symmetricTensorsZeroEquiv R M)

/-- The first symmetric power of a flat module is flat. -/
instance flat_symmetricTensors_one [Module.Flat R M] :
    Module.Flat R (symmetricTensors R M 1) :=
  Module.Flat.of_linearEquiv (symmetricTensorsOneEquiv R M)

end

end TensorPower

namespace TensorProduct

open TensorPower (symmetricTensors mem_symmetricTensors)

variable {R A M N : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- If the left factor is flat, fixedness under permutations in the right block is
equivalent to belonging to the tensor product with the right symmetric submodule. -/
theorem mem_range_lTensor_symmetricTensors_subtype_iff [Module.Flat R A]
    {n : ℕ} (x : A ⊗[R] (⨂[R]^n M)) :
    x ∈ range ((symmetricTensors R M n).subtype.lTensor A) ↔
      ∀ σ : Equiv.Perm (Fin n),
        (reindex R (fun _ ↦ M) σ).toLinearMap.lTensor A x = x := by
  let f : Equiv.Perm (Fin n) → (⨂[R]^n M) →ₗ[R] (⨂[R]^n M) :=
    fun σ ↦ (reindex R (fun _ ↦ M) σ).toLinearMap - LinearMap.id
  have heq : symmetricTensors R M n = ker (LinearMap.pi f) := by
    ext y
    simp only [mem_symmetricTensors, LinearMap.ker_pi, Submodule.mem_iInf, f,
      ← LinearMap.fixedSubmodule_eq_ker, LinearMap.mem_fixedSubmodule_iff,
      LinearEquiv.coe_toLinearMap]
  have hex := Module.Flat.lTensor_exact A (LinearMap.exact_subtype_ker_map (LinearMap.pi f))
  rw [heq, ← LinearMap.exact_iff.mp hex, mem_ker]
  simpa [f, sub_eq_zero] using TensorProduct.lTensor_pi_eq_tmul_iff f x (0 : A) 0

/-- A tensor is in the image of the tensor product of the symmetric submodules if and only if
it is fixed by independent permutations of the two blocks. -/
theorem mem_range_map_symmetricTensors_subtype_iff {m n : ℕ}
    [Module.Flat R (⨂[R]^m M)] [Module.Flat R (symmetricTensors R N n)]
    (x : (⨂[R]^m M) ⊗[R] (⨂[R]^n N)) :
    x ∈ range (TensorProduct.map
      (symmetricTensors R M m).subtype (symmetricTensors R N n).subtype) ↔
      (∀ σ : Equiv.Perm (Fin m),
        (reindex R (fun _ ↦ M) σ).toLinearMap.rTensor _ x = x) ∧
      (∀ τ : Equiv.Perm (Fin n),
        (reindex R (fun _ ↦ N) τ).toLinearMap.lTensor _ x = x) := by
  let j := (symmetricTensors R N n).subtype
  constructor
  · rintro ⟨z, rfl⟩
    constructor
    · intro σ
      have hσ : (reindex R (fun _ ↦ M) σ).toLinearMap ∘ₗ
          (symmetricTensors R M m).subtype = (symmetricTensors R M m).subtype :=
        LinearMap.ext fun y ↦ mem_symmetricTensors.mp y.property σ
      rw [LinearMap.rTensor_map, hσ]
    · intro τ
      have hτ : (reindex R (fun _ ↦ N) τ).toLinearMap ∘ₗ
          (symmetricTensors R N n).subtype = (symmetricTensors R N n).subtype :=
        LinearMap.ext fun y ↦ mem_symmetricTensors.mp y.property τ
      rw [LinearMap.lTensor_map, hτ]
  · rintro ⟨hl, hr⟩
    obtain ⟨y, rfl⟩ := (mem_range_lTensor_symmetricTensors_subtype_iff x).2 hr
    let c := TensorProduct.comm R (⨂[R]^m M) (symmetricTensors R N n)
    have hy : ∀ σ : Equiv.Perm (Fin m),
        (reindex R (fun _ ↦ M) σ).toLinearMap.lTensor _ (c y) = c y := by
      intro σ
      rw [LinearMap.lTensor_comm]
      apply congrArg c
      apply Module.Flat.lTensor_preserves_injective_linearMap j (Submodule.subtype_injective _)
      rw [LinearMap.lTensor_rTensor_comm, hl σ]
    obtain ⟨z, hz⟩ := (mem_range_lTensor_symmetricTensors_subtype_iff (c y)).2 hy
    refine ⟨TensorProduct.comm R _ _ z, ?_⟩
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
    congr 1
    apply c.injective
    rw [← hz]
    simp [c, ← LinearMap.lTensor_comm]

end TensorProduct
