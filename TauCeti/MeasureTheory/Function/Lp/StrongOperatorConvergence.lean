/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic

/-!
# Strongly convergent operators acting on `L²` functions

If continuous linear maps `T m` on a Banach space converge pointwise to `T₀`, then applying them
pointwise to a square-integrable function `u` gives `∫ ‖T₀ u - T m u‖² → 0`. The Banach–Steinhaus
theorem (`ContinuousLinearMap.exists_norm_le_of_tendsto_pointwise`) bounds the `T m` uniformly, so
dominated convergence applies. For instance, Galerkin projections converging pointwise to the
identity approximate every `u ∈ L²(μ; V)` in mean square.

## Main declarations

* `MeasureTheory.MemLp.tendsto_integral_norm_sub_sq_of_tendsto_pointwise`: the convergence
  `∫ ‖T₀ u - T m u‖² → 0`.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory

/-- **Strongly convergent operators and mean-square integrals.** If continuous linear maps
`T m : E →L[𝕜] F` on a Banach space `E` converge pointwise to `T₀`, then
`∫ ‖T₀ (u x) - T m (u x)‖² → 0` for every `u ∈ L²(μ; E)`. -/
theorem MemLp.tendsto_integral_norm_sub_sq_of_tendsto_pointwise {α 𝕜 E F : Type*}
    [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {u : α → E}
    (hu : MemLp u 2 μ) {T : ℕ → E →L[𝕜] F} {T₀ : E →L[𝕜] F}
    (hT : ∀ v, Tendsto (fun m ↦ T m v) atTop (𝓝 (T₀ v))) :
    Tendsto (fun m ↦ ∫ x, ‖T₀ (u x) - T m (u x)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  -- By the Banach–Steinhaus theorem, the maps `T m` are bounded uniformly.
  obtain ⟨C, hC⟩ := ContinuousLinearMap.exists_norm_le_of_tendsto_pointwise hT
  have hu2 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  -- `‖T₀ u - T m u‖ ≤ (‖T₀‖ + C) ‖u‖`.
  have hbound (m : ℕ) :
      ∀ᵐ x ∂μ, ‖‖T₀ (u x) - T m (u x)‖ ^ 2‖ ≤ (‖T₀‖ + C) ^ 2 * ‖u x‖ ^ 2 := by
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), ← mul_pow, add_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (T₀.le_opNorm _) ((T m).le_of_opNorm_le (hC m) _))) 2
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun m ↦ ‖T₀ (u x) - T m (u x)‖ ^ 2) atTop (𝓝 0) :=
    Eventually.of_forall fun x ↦ by
      simpa using ((tendsto_const_nhds (x := T₀ (u x))).sub (hT (u x))).norm.pow 2
  simpa using tendsto_integral_of_dominated_convergence _
    (fun m ↦ ((T₀.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).sub
      ((T m).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)).norm.pow 2)
    (hu2.const_mul ((‖T₀‖ + C) ^ 2)) hbound hlim

end MeasureTheory
