/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.TensorProduct.Intersection
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# Pulling back tensor products of subspaces

Let `K` be a field and `L` a commutative `K`-algebra. Subspaces of `L ⊗[K] M` and
`L ⊗[K] N` pull back to subspaces of `M` and `N`. If a tensor defined over `K` belongs to
the tensor product of the larger subspaces after scalar extension, it belongs to the tensor
product of their pullbacks. Contractions by linear functionals extended from `K` to `L` detect
this membership. This permits descent of comultiplication stability without requiring either
larger subspace itself to descend. Scalar extension of a tensor is expressed by Mathlib's
`TensorProduct.AlgebraTensorModule.distribBaseChange`.
-/

public section

open TensorProduct
open scoped TensorProduct

namespace Submodule

section ContractionMembership

variable {K L M N : Type*} [CommRing K] [CommSemiring L] [Algebra K L]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [Module.Projective K N]

/-- If every contraction of a scalar-extended tensor by an extended ground-field functional
lies in `P`, the original tensor lies in the tensor product with the pullback of `P`. -/
theorem tensor_mem_range_comap_rTensor_of_forall_tensorComponent_mem
    (P : Submodule L (L ⊗[K] M)) (z : M ⊗[K] N)
    (hz : ∀ φ : Module.Dual K N,
      LinearMap.tensorComponent (Module.Dual.baseChange L φ)
        (AlgebraTensorModule.distribBaseChange K L M N ((1 : L) ⊗ₜ[K] z)) ∈ P) :
    z ∈ LinearMap.range
      (((P.restrictScalars K).comap (TensorProduct.mk K L M 1)).subtype.rTensor N) := by
  rw [LinearMap.rTensor_def, tensor_mem_range_iff_forall_tensorComponent_mem]
  intro φ
  rw [mem_comap, restrictScalars_mem, TensorProduct.mk_apply]
  simpa only [LinearMap.tensorComponent_distribBaseChange] using hz φ

end ContractionMembership

section TensorMembership

variable {K L M N : Type*} [Field K] [CommRing L] [Algebra K L]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- If a tensor over `K` lies in `P ⊗ Q` after extending scalars to a commutative `K`-algebra `L`,
it lies in the tensor product of the pullbacks of `P` and `Q`. Neither subspace is assumed to
descend. -/
theorem tensor_mem_range_comap_of_baseChange
    (P : Submodule L (L ⊗[K] M)) (Q : Submodule L (L ⊗[K] N)) (z : M ⊗[K] N)
    (hz : AlgebraTensorModule.distribBaseChange K L M N ((1 : L) ⊗ₜ[K] z) ∈
        LinearMap.range (TensorProduct.map P.subtype Q.subtype)) :
    z ∈ LinearMap.range (TensorProduct.map
      ((P.restrictScalars K).comap (TensorProduct.mk K L M 1)).subtype
      ((Q.restrictScalars K).comap (TensorProduct.mk K L N 1)).subtype) := by
  let P₀ := (P.restrictScalars K).comap (TensorProduct.mk K L M 1)
  let Q₀ := (Q.restrictScalars K).comap (TensorProduct.mk K L N 1)
  rw [range_map_subtype_subtype _ _
    (Module.Flat.lTensor_preserves_injective_linearMap _ Q₀.injective_subtype)]
  obtain ⟨t, ht⟩ := hz
  have hright : z ∈ LinearMap.range (P₀.subtype.rTensor N) := by
    apply tensor_mem_range_comap_rTensor_of_forall_tensorComponent_mem P
    intro φ
    rw [← ht, LinearMap.tensorComponent_map]
    exact (LinearMap.tensorComponent ((Module.Dual.baseChange L φ).comp Q.subtype) t).property
  have hleft : TensorProduct.comm K M N z ∈ LinearMap.range (Q₀.subtype.rTensor M) := by
    apply tensor_mem_range_comap_rTensor_of_forall_tensorComponent_mem Q
    intro φ
    have hcomm :
        AlgebraTensorModule.distribBaseChange K L N M ((1 : L) ⊗ₜ[K] TensorProduct.comm K M N z) =
          TensorProduct.comm L (L ⊗[K] M) (L ⊗[K] N)
            (AlgebraTensorModule.distribBaseChange K L M N ((1 : L) ⊗ₜ[K] z)) := by
      simpa using (AlgebraTensorModule.comm_distribBaseChange ((1 : L) ⊗ₜ[K] z)).symm
    rw [hcomm, ← ht, ← TensorProduct.map_comm,
      LinearMap.tensorComponent_map]
    exact (LinearMap.tensorComponent ((Module.Dual.baseChange L φ).comp P.subtype)
      (TensorProduct.comm L P Q t)).property
  refine ⟨?_, hright⟩
  obtain ⟨s, hs⟩ := hleft
  refine ⟨TensorProduct.comm K Q₀ M s, ?_⟩
  simpa only [LinearMap.rTensor_def, LinearMap.lTensor_def, ← TensorProduct.map_comm,
    TensorProduct.comm_comm] using
    congrArg (TensorProduct.comm K N M) hs

end TensorMembership

end Submodule
