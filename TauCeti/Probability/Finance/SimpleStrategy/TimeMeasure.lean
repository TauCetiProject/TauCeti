/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.SimpleStrategy.Basic
public import TauCeti.Probability.Process.TimeMeasure

/-!
# Elementary gains against a time integral in nonnegative time

For a price path `∫₀ᵗ β s ds` in nonnegative time, the gains of a simple strategy on a nondecreasing
grid are the time integral of its holding times the rate `β`
(`TauCeti.Finance.simpleGains_integral_timeMeasure`). This is the form of
`TauCeti.Finance.simpleGains_eq_integral` for the time measure
`TauCeti.Probability.timeMeasure` on `[0, ∞)`.
-/

public section

open MeasureTheory Set TauCeti.Probability
open scoped NNReal

namespace TauCeti.Finance

/-- The elementary integral of a simple holding on a nondecreasing grid against the process
`∫₀ᵗ β s ds` is the time integral of the holding times `β`. The identity concerns a single path `ω`,
on which `β` is integrable up to time `t`. -/
theorem simpleGains_integral_timeMeasure {Ω : Type*} {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    {β : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω} (hτ : MonotoneOn τ (Iic n))
    (hβ : Integrable (β · ω) (timeMeasure t)) :
    simpleGains τ n a (fun t ω ↦ ∫ s, β s ω ∂timeMeasure t) t ω =
      ∫ s, simpleHolding τ n a s ω * β s ω ∂timeMeasure t := by
  let e : ℝ≥0 ↪o ℝ := Nonneg.valOrderEmbedding
  have hcoe (s : ℝ≥0) : e s = (s : ℝ) := Nonneg.valOrderEmbedding_apply s
  have hβ' : IntegrableOn (fun r : ℝ ↦ β r.toNNReal ω) (Icc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).1 (integrable_timeMeasure_iff.1 hβ)
  have h := simpleGains_eq_integral (τ := fun j ↦ e (τ j))
    (X := fun r ω ↦ ∫ s, β s ω ∂timeMeasure r.toNNReal)
    (e.monotone.comp_monotoneOn hτ) (by rw [hcoe]; exact (τ 0).coe_nonneg) ω hβ'
    (fun r hr ↦ by
      simp only [integral_timeMeasure, Real.coe_toNNReal r hr.1, Real.toNNReal_zero,
        NNReal.coe_zero, intervalIntegral.integral_same, zero_add]) a
  rw [← integral_coe_timeMeasure t fun r ↦
    simpleHolding (fun j ↦ e (τ j)) n a r ω * β r.toNNReal ω] at h
  have hg := simpleGains_map τ n a (fun r ω ↦ ∫ s, β s ω ∂timeMeasure r.toNNReal) e e.monotone t ω
  simp only [hcoe, Real.toNNReal_coe] at h hg
  rw [← hg, h]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  have hs := simpleHolding_map τ n a e s ω
  simp only [hcoe] at hs
  simp only [hs]

end TauCeti.Finance
