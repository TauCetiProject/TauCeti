/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Int

/-!
# Properness of a lattice translated by a closed-range operator

Let `D : X → Y` be a bounded operator of real Banach spaces which is injective with closed range on
a closed subspace `K`, and let `w₁, …, w_b` be vectors of `Y` which are linearly independent modulo
`D K`. This file proves that the map

`ℤᵇ × K → Y`,   `(n, x) ↦ ∑ⱼ nⱼ wⱼ + D x`,

is proper (`ContinuousLinearMap.isProperMap_sum_zsmul_add`). It is the restriction to the closed
subset `ℤᵇ × K` of the linear map `ℝᵇ × K → Y`, which is injective with closed range, being the sum
of the closed subspace `D K` and a space of finite dimension, and so a closed embedding.

The statement allows an extra compact factor `P`, on which the map does not depend.
-/

public section

open Set

namespace ContinuousLinearMap

/-- **A lattice translated by a closed-range operator is proper.** Let `D : X → Y` be a bounded
operator of Banach spaces which is injective with closed range on a closed subspace `K`, and `w` a
finite family in `Y` which is linearly independent modulo `D K`. Then `(n, x) ↦ ∑ⱼ nⱼ wⱼ + D x` is
proper on `ℤ^b × K`, and so is its composition with the projection from `P × ℤ^b × K`, for a compact
space `P`. -/
theorem isProperMap_sum_zsmul_add {b P X Y : Type*} [Fintype b] [TopologicalSpace P]
    [CompactSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (D : X →L[ℝ] Y)
    {K : Submodule ℝ X} (hK : IsClosed (K : Set X)) (hD : IsClosed (range (D ∘L K.subtypeL)))
    (w : b → Y) (hw : ∀ (c : b → ℝ), ∀ x ∈ K, ∑ j, c j • w j + D x = 0 → c = 0 ∧ x = 0) :
    IsProperMap fun q : P × (b → ℤ) × K ↦ ∑ j, q.2.1 j • w j + D q.2.2 := by
  have : CompleteSpace K := hK.completeSpace_coe
  let T : (b → ℝ) →L[ℝ] Y := (Fintype.linearCombination ℝ w).toContinuousLinearMap
  let L : (b → ℝ) × K →L[ℝ] Y := T.coprod (D ∘L K.subtypeL)
  have hL (q : (b → ℝ) × K) : L q = ∑ j, q.1 j • w j + D q.2 := by
    simp [L, T, Fintype.linearCombination_apply]
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun q hq ↦ by
    have h := hw q.1 q.2 q.2.property ((hL q).symm.trans hq)
    exact Prod.ext h.1 (Subtype.ext h.2)
  have hcl : IsClosed (range L) := by
    have h : (LinearMap.range L.toLinearMap : Set Y) =
        ((LinearMap.range (D ∘L K.subtypeL).toLinearMap ⊔ LinearMap.range T.toLinearMap :
          Submodule ℝ Y) : Set Y) := by
      rw [sup_comm]
      exact congrArg _ (LinearMap.range_coprod T.toLinearMap (D ∘L K.subtypeL).toLinearMap)
    refine (congrArg IsClosed h).mpr ?_
    exact Submodule.isClosed_sup_finiteDimensional _ _ hD
  obtain ⟨c, hc⟩ := L.antilipschitz_of_injective_of_isClosed_range hinj hcl
  have hZ : IsProperMap fun m : b → ℤ ↦ fun j ↦ (m j : ℝ) :=
    IsProperMap.pi_map fun _ ↦ Int.isClosedEmbedding_coe_real.isProperMap
  convert (hc.isClosedEmbedding L.uniformContinuous).isProperMap.comp
    ((hZ.prodMap isProperMap_id).comp (isProperMap_snd_of_compactSpace (X := P))) using 2 with q
  simp [hL, Int.cast_smul_eq_zsmul]

end ContinuousLinearMap
