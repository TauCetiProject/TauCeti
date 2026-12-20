/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Convergence by interpolation of Lp seminorms

A family uniformly bounded in one endpoint space and converging to zero in the other
converges to zero at each interior interpolation exponent. This applies on infinite
measure spaces, including when one endpoint is infinity, and does not require the
functions to converge pointwise.
-/

public section

open Filter
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α ε : Type*} [MeasurableSpace α] {μ : Measure α}
  [TopologicalSpace ε] [ContinuousENorm ε]

/-- A uniformly bounded family in one endpoint space which tends to zero in the other
endpoint space tends to zero at every interpolation parameter strictly above zero.
No finiteness assumption on the measure or the endpoint exponents is needed. -/
theorem tendsto_eLpNorm_of_eventually_le_of_tendsto_eLpNorm {ι : Type*} {l : Filter ι}
    {f : ι → α → ε} {p₀ p₁ p : ℝ≥0∞} {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hb : ∀ᶠ i in l, eLpNorm (f i) p₀ μ ≤ C)
    (ht : Filter.Tendsto (fun i ↦ eLpNorm (f i) p₁ μ) l (nhds 0)) :
    Filter.Tendsto (fun i ↦ eLpNorm (f i) p μ) l (nhds 0) := by
  have hlim := ht.ennrpow_const θ
  rw [ENNReal.zero_rpow_of_pos hθ.1] at hlim
  have hfin : C ^ (1 - θ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith [hθ.2]) hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hlim (.inr hfin)) (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hb] with i hi
  exact (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hθ.1.le, hθ.2⟩ hp).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hi (by linarith [hθ.2])) le_rfl)

end MeasureTheory
