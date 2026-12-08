/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry

/-!
# Postcomposition of `Lᵖ` fields with continuous linear maps

Elementary facts about the postcomposition `ContinuousLinearMap.compLp` of `Lᵖ` classes.

* A finite sum `∑ᵢ Mᵢ ∘ W` of postcompositions with continuous semilinear maps is represented by
  the pointwise sum `x ↦ ∑ᵢ Mᵢ (W x)` (`TauCeti.coeFn_sum_compLp`).
* The column `x ↦ D x e` of an `Lᵖ` field `D` of continuous linear maps, along a vector `e` of norm
  at most one, has `Lᵖ` norm at most that of `D` (`TauCeti.enorm_compLp_apply_le`).
* Postcomposition with a linear isometry `L`, regarded as a continuous linear map, is the
  isometry `L.compLpₗᵢ p μ` (`LinearIsometry.toContinuousLinearMap_compLp`).
-/

public section

namespace TauCeti

open MeasureTheory ContinuousLinearMap

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ENNReal}

/-- A finite sum of postcompositions is the pointwise sum. -/
theorem coeFn_sum_compLp {ι 𝕜 𝕜' G H : Type*} [Fintype ι] [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜'] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜' H] (M : ι → G →SL[σ] H)
    (W : Lp G p μ) :
    ⇑(∑ i, (M i).compLp W : Lp H p μ) =ᵐ[μ] fun x ↦ ∑ i, M i (W x) := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i ↦ (M i).compLp W,
    ae_all_iff.2 fun i ↦ (M i).coeFn_compLp W] with x h₁ h₂
  rw [h₁, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ h₂ i

/-- The column `x ↦ D x e` of an `Lᵖ` field of continuous linear maps along a vector of norm at
most one has at most the norm of the field. -/
theorem enorm_compLp_apply_le {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [Fact (1 ≤ p)] {e : V} (he : ‖e‖ ≤ 1) (D : Lp (V →L[𝕜] W) p μ) :
    ‖(apply 𝕜 W e).compLp D‖ₑ ≤ ‖D‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((norm_compLp_le _ D).trans
    (mul_le_of_le_one_left (norm_nonneg _) (opNorm_le_bound _ zero_le_one fun T ↦ ?_)))
  rw [apply_apply, one_mul]
  exact (T.le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)

end TauCeti

namespace LinearIsometry

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ENNReal}

/-- Postcomposition with a linear isometry `L`, regarded as a continuous linear map, is the
isometry `L.compLpₗᵢ p μ`. -/
@[simp]
theorem toContinuousLinearMap_compLp {𝕜 𝕜' G H : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜'] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜' H] [Fact (1 ≤ p)]
    (L : G →ₛₗᵢ[σ] H) (f : Lp G p μ) :
    L.toContinuousLinearMap.compLp f = L.compLpₗᵢ p μ f :=
  Lp.ext (Filter.EventuallyEq.trans (L.toContinuousLinearMap.coeFn_compLp f)
    (L.coeFn_compLpₗᵢ f).symm)

end LinearIsometry
