/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# The wedge with a functional as a contraction

For a functional `a` and an alternating `k`-form `η` on a normed space `E`, the value of `a ∧ η` on
`k + 1` vectors `τ₀, …, τₖ` depends linearly on `a`. It is the value of `a` at the vector

`∑ᵢ (-1)ⁱ η(τ without τᵢ) τᵢ`,

the **frame contraction** of `η` along `τ` (`ContinuousAlternatingMap.frameContraction`). Here
`a ∧ η` is the alternatization of `v ↦ a(v) η`.

## Main declarations

* `ContinuousAlternatingMap.frameContraction`: the contraction.
* `ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply_eq_apply_frameContraction`:
  `(a ∧ η)(τ₀, …, τₖ)` is the value of `a` at the contraction.
* `ContinuousAlternatingMap.frameContraction_mem_span`: it lies in the span of the frame.
* `ContinuousAlternatingMap.norm_frameContraction_le`: its norm is at most `(k + 1) ‖η‖` for
  vectors `τᵢ` in the unit ball.
* `MeasureTheory.StronglyMeasurable.frameContraction`: it is strongly measurable in the form and the
  frame.
-/

public section

open MeasureTheory Set

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {k : ℕ}

namespace ContinuousAlternatingMap

/-- The **frame contraction** `∑ᵢ (-1)ⁱ η(τ without τᵢ) τᵢ` of an alternating `k`-form `η` along
`k + 1` vectors `τ₀, …, τₖ`. A functional `a` takes the value `(a ∧ η)(τ₀, …, τₖ)` on it
(`ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply_eq_apply_frameContraction`). -/
def frameContraction (η : E [⋀^Fin k]→L[𝕜] 𝕜) (τ : Fin (k + 1) → E) : E :=
  ∑ i : Fin (k + 1), ((-1 : 𝕜) ^ (i : ℕ) * η (i.removeNth τ)) • τ i

theorem frameContraction_def (η : E [⋀^Fin k]→L[𝕜] 𝕜) (τ : Fin (k + 1) → E) :
    frameContraction η τ = ∑ i : Fin (k + 1), ((-1 : 𝕜) ^ (i : ℕ) * η (i.removeNth τ)) • τ i :=
  (rfl)

/-- The value of `a ∧ η` on a frame is the value of `a` at the frame contraction of `η`. -/
theorem alternatizeUncurryFin_smulRight_apply_eq_apply_frameContraction (a : E →L[𝕜] 𝕜)
    (η : E [⋀^Fin k]→L[𝕜] 𝕜) (τ : Fin (k + 1) → E) :
    alternatizeUncurryFin (a.smulRight η) τ = a (frameContraction η τ) := by
  simp only [frameContraction, alternatizeUncurryFin_apply, _root_.map_sum, _root_.map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm, mul_left_comm]

/-- The frame contraction lies in the span of the frame. -/
theorem frameContraction_mem_span (η : E [⋀^Fin k]→L[𝕜] 𝕜) (τ : Fin (k + 1) → E) :
    frameContraction η τ ∈ Submodule.span 𝕜 (range τ) :=
  sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

/-- The frame contraction along `k + 1` vectors of the unit ball has norm at most `(k + 1) ‖η‖`. -/
theorem norm_frameContraction_le (η : E [⋀^Fin k]→L[𝕜] 𝕜) {τ : Fin (k + 1) → E}
    (hτ : ∀ i, ‖τ i‖ ≤ 1) : ‖frameContraction η τ‖ ≤ (k + 1) * ‖η‖ := by
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul Finset.univ _ ‖η‖ fun i _ ↦ ?_).trans_eq (by simp))
  rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hτ i)).trans ?_
  exact (η.le_opNorm_mul_prod_of_le (b := fun _ ↦ 1) fun j ↦ hτ (i.succAbove j)).trans_eq (by simp)

end ContinuousAlternatingMap

/-- The frame contraction is strongly measurable in the form and the frame. -/
theorem MeasureTheory.StronglyMeasurable.frameContraction {X : Type*} {_ : MeasurableSpace X}
    {η : X → E [⋀^Fin k]→L[𝕜] 𝕜} {τ : X → Fin (k + 1) → E} (hη : StronglyMeasurable η)
    (hτ : StronglyMeasurable τ) : StronglyMeasurable fun x ↦ (η x).frameContraction (τ x) := by
  simp only [ContinuousAlternatingMap.frameContraction_def]
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ StronglyMeasurable.smul ?_
    ((continuous_apply i).comp_stronglyMeasurable hτ)
  have hi : Continuous fun σ : Fin (k + 1) → E ↦ i.removeNth σ :=
    continuous_pi fun j ↦ continuous_apply (i.succAbove j)
  exact (continuous_eval.comp_stronglyMeasurable
    (hη.prodMk (hi.comp_stronglyMeasurable hτ))).const_mul _
