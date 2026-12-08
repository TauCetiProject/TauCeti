/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Product
import TauCeti.Analysis.Normed.Ring.ApproximateUnit

/-!
# Approximate units of the minimal tensor product

Along approximate units `d` of `A` and `f` of `B`, the elementary tensors `d ⊗ f` form a right
approximate unit of `MinTensorProduct A B`: `y (d ⊗ f) → y` for every `y`
(`TauCeti.MinTensorProduct.tendsto_mul_of_tmul_approximateUnit`). On an elementary tensor
`a ⊗ b` this is `(a d) ⊗ (b f) → a ⊗ b`; it extends to the dense image of `A ⊗[ℂ] B` by
additivity, and to all of `MinTensorProduct A B` because `‖d ⊗ f‖ = ‖d‖ ‖f‖` is eventually at
most `1` (`TauCeti.tendsto_mul_of_mem_closure`).
-/

public section

open Filter TensorProduct Topology

namespace TauCeti.MinTensorProduct

open CStarTensorProduct
open _root_.CStarAlgebra (approximateUnit increasingApproximateUnit)

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Along approximate units `d` of `A` and `f` of `B`, `y (d ⊗ f) → y` for every
`y ∈ MinTensorProduct A B`. -/
theorem tendsto_mul_of_tmul_approximateUnit [PartialOrder A] [StarOrderedRing A] [PartialOrder B]
    [StarOrderedRing B] (y : MinTensorProduct A B) :
    Tendsto (fun p : A × B ↦ y * of (minCStarTensorNorm A B) (p.1 ⊗ₜ p.2))
      (approximateUnit A ×ˢ approximateUnit B) (𝓝 y) := by
  have hbd : ∀ᶠ p : A × B in approximateUnit A ×ˢ approximateUnit B,
      ‖of (minCStarTensorNorm A B) (p.1 ⊗ₜ p.2)‖ ≤ 1 := by
    filter_upwards [(increasingApproximateUnit A).eventually_norm.prod_mk
      (increasingApproximateUnit B).eventually_norm] with p hp
    rw [norm_of_tmul]
    nlinarith [norm_nonneg p.1, norm_nonneg p.2, hp.1, hp.2]
  refine tendsto_mul_of_mem_closure (L := id) hbd continuous_id ?_ (denseRange_of y)
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    have h : Tendsto (fun p : A × B ↦ (a * p.1, b * p.2))
        (approximateUnit A ×ˢ approximateUnit B) (𝓝 (a, b)) := by
      rw [nhds_prod_eq]
      exact ((increasingApproximateUnit A).tendsto_mul_left a).prodMap
        ((increasingApproximateUnit B).tendsto_mul_left b)
    refine ((continuous_of_tmul.tendsto (a, b)).comp h).congr fun p ↦ ?_
    simp only [Function.comp_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
  | add t t' ht ht' => simpa [add_mul] using ht.add ht'

end TauCeti.MinTensorProduct
