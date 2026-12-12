/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Fintype

/-!
# The expected unit vector at a uniformly distributed index

If `U` takes each value in `Fin N` with mass `N⁻¹`, then the integral of
the unit vector `e_U` of `ℓ¹` is the uniform distribution `N⁻¹ ∑_{i < N} eᵢ` on the first `N`
coordinates (`Measurable.integral_lp_single_of_measure_preimage_singleton`), a special case of
`MeasureTheory.integral_comp_eq_sum_measureReal_preimage_singleton`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Measurable

/-- The expectation of the unit vector at a uniformly distributed label is the uniform
distribution on the first `N` coordinates. The law of `U` makes the measure finite, so this is
not a hypothesis. -/
theorem integral_lp_single_of_measure_preimage_singleton {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {N : ℕ} {U : Ω → Fin N} (hU : Measurable U)
    (hlaw : ∀ k, μ (U ⁻¹' {k}) = (N : ℝ≥0∞)⁻¹) :
    ∫ ω, (lp.single 1 (U ω : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1) ∂μ =
      (N : ℝ)⁻¹ • ∑ i ∈ range N, lp.single 1 i (1 : ℝ) := by
  -- The whole space is the union of the `N` fibres of `U`, each of mass `N⁻¹ < ∞`.
  have : IsFiniteMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := U), ← coe_univ,
      ← sum_measure_preimage_singleton _ fun k _ => hU (measurableSet_singleton k)]
    exact ENNReal.sum_lt_top.2 fun k _ => by
      rw [hlaw, ENNReal.inv_lt_top, Nat.cast_pos]
      exact k.pos⟩
  rw [integral_comp_eq_sum_measureReal_preimage_singleton hU.aemeasurable
    (fun k : Fin N => (lp.single 1 (k : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1))]
  simp_rw [measureReal_def, hlaw, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← smul_sum, Fin.sum_univ_eq_sum_range (fun i => lp.single 1 i (1 : ℝ))]

end Measurable
