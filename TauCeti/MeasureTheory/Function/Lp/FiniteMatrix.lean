/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Matrix operators between Lᵖ spaces on finite spaces

Let `μ` and `ρ` be finite measures on finite types `K` and `L`, and let `a : L → K → ℝ` be a
real matrix. The operator `TauCeti.finiteMatrixLp` sends `f ∈ Lᵖ(μ; E)` to the class of
`z ↦ ∑ y, a z y • ⨍_{{y}} f dμ` in `Lᵖ(ρ; E)`. It is assembled from singleton averages and
singleton indicators, so it is independent of the choice of representative, allows null atoms,
and has the same matrix for every Banach fibre and exponent.
-/

public noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {K L E : Type*} [MeasurableSpace K] [Fintype K]
  [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure K) [IsFiniteMeasure μ]
  (ρ : Measure L) [IsFiniteMeasure ρ] (a : L → K → ℝ)

/-- The operator `Lᵖ(μ; E) → Lᵖ(ρ; E)` with matrix `a` with respect to the singleton averages of
the input and the singleton indicators of the output. -/
def finiteMatrixLp : Lp E p μ →L[𝕜] Lp E p ρ :=
  ∑ z : L, (indicatorConstLpL 𝕜 p (measurableSet_singleton z) (measure_ne_top _ _)).comp
    (∑ y : K, a z y • Set.setAverageLp {y} (measure_lt_top μ {y}))

/-- The singleton-average formula for a matrix operator between finite Lᵖ spaces. -/
theorem finiteMatrixLp_apply (f : Lp E p μ) :
    finiteMatrixLp 𝕜 p μ ρ a f = ∑ z : L,
      indicatorConstLp p (measurableSet_singleton z) (measure_ne_top _ _)
        (∑ y : K, a z y • ⨍ x in ({y} : Set K), f x ∂μ) := by
  simp only [finiteMatrixLp, sum_apply,
    ContinuousLinearMap.comp_apply, smul_apply,
    Set.setAverageLp_apply, indicatorConstLpL_apply]

end TauCeti
