/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Condensation.ConvolutionPower

/-!
# Convolution powers of subexponential mass functions: power laws and the case `ε = 0`

Examples for `TauCeti.Condensation.SubexponentialMass.tendsto_sumMass_div` and
`TauCeti.Condensation.SubexponentialMass.exists_eventually_forall_sumMass_le`.

* If `k ^ α * μ.real {k} → c`, then the same holds for the masses of the sum of `r` letters, with
  the limit `r * c`.
* *Kesten's bound fails for `ε = 0`*: no constant bounds the ratios of the masses for all `r`.
-/

public section

open Filter MeasureTheory TauCeti TauCeti.Condensation
open scoped Topology

/-- If the masses of a subexponential probability law satisfy `k ^ α * μ.real {k} → c`, then the
mass at `k` of the sum of `r` independent letters, multiplied by `k ^ α`, tends to `r * c`. For the
law with masses `1 / ((k + 1) (k + 2))` this applies with `α = 2` and `c = 1`. -/
example {μ : Measure ℕ} [IsProbabilityMeasure μ] (h : SubexponentialMass μ) {α c : ℝ}
    (hc : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ α * μ.real {k}) atTop (𝓝 c)) (r : ℕ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ α * sumMass μ r k) atTop (𝓝 (r * c)) := by
  have hprod : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ α * μ.real {k}) *
      (sumMass μ r k / μ.real {k})) atTop (𝓝 (r * c)) := by
    simpa only [mul_comm c r] using hc.mul (SubexponentialMass.tendsto_sumMass_div h r)
  refine hprod.congr' ?_
  filter_upwards [h.eventually_pos] with k hk
  rw [mul_assoc, mul_div_cancel₀ _ hk.ne']

/-- Kesten's bound fails for `ε = 0`: for a subexponential probability law there is no constant `C`
such that, for all large `k` and all `r` simultaneously, the mass at `k` of the sum of `r` letters
is at most `C * μ.real {k}`. -/
example {μ : Measure ℕ} [IsProbabilityMeasure μ] (h : SubexponentialMass μ) :
    ¬ ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, sumMass μ r k ≤ C * μ.real {k} := by
  rintro ⟨C, hC⟩
  have hle : ∀ r : ℕ, (r : ℝ) ≤ C := by
    intro r
    have hlim := SubexponentialMass.tendsto_sumMass_div h r
    refine le_of_tendsto hlim ?_
    filter_upwards [hC, h.eventually_pos] with k hk hpk
    exact (div_le_iff₀ hpk).2 (hk r)
  obtain ⟨r, hr⟩ := exists_nat_gt C
  linarith [hle r]
