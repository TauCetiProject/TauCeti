/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Martingale.Basic

/-!
# Norm bounds for bounded optional sampling

For a Banach-valued martingale on a σ-finite filtration indexed by a first-countable linear
order, optional sampling at a countable-range stopping time between two constants contracts
every `Lᵖ` seminorm, `1 ≤ p ≤ ∞`. The deterministic lower bound makes the stopping σ-algebra
σ-finite, so the stopped value is a conditional expectation of the terminal value.

For `ℕ`-indexed time, stopping a Banach-valued martingale at any stopping time capped at `n`
does not increase its `L¹` norm at time `n`
(`MeasureTheory.Martingale.integral_norm_stoppedValue_min_le`); here the stopping time need not
have countable range or a lower bound, and the filtration need only be σ-finite.

On a countable time order no lower bound is needed: sampling a martingale on a cover at any
stopping time bounded above contracts `Lᵖ`, and stopping or starting costs at most a factor two
(`TauCeti.MartingaleOnCover.eLpNorm_stoppedValue_le` and the lemmas after it).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*,
  Volume I, §3.1, in particular Proposition 3.1.14.
-/

public section

noncomputable section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section BoundedBelow

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [FirstCountableTopology ι] [Nonempty ι] {ℱ : Filtration ι m}
  [SigmaFiniteFiltration μ ℱ] {f : ι → Ω → E} {τ : Ω → WithTop ι}

/-- For a stopping time with countable range between constants `a ≤ τ ≤ b` on a linearly ordered
time set, the stopped value has `Lᵖ` seminorm at most that of `f b`, for `1 ≤ p ≤ ∞`.
The deterministic lower bound ensures σ-finiteness of the stopping σ-algebra. -/
theorem Martingale.eLpNorm_stoppedValue_le_of_bounds (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {a b : ι}
    (ha : ∀ ω, (a : WithTop ι) ≤ τ ω) (hb : ∀ ω, τ ω ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (stoppedValue f τ) p μ ≤ eLpNorm (f b) p μ := by
  have : SigmaFinite (μ.trim (hτ.measurableSpace_le_of_le hb)) :=
    sigmaFiniteTrim_mono (hτ.measurableSpace_le_of_le hb)
      (hτ.le_measurableSpace_of_const_le ha)
  rw [eLpNorm_congr_ae
    (hf.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hb hc)]
  exact eLpNorm_condExp_le_eLpNorm _ hp

end BoundedBelow

section Nat

variable {ℱ : Filtration ℕ m} [SigmaFiniteFiltration μ ℱ] {f : ℕ → Ω → E} {τ : Ω → WithTop ℕ}

/-- For a σ-finite filtration, stopping a Banach-valued martingale `f` at a stopping time `τ`
capped at `n` does not increase the `L¹` norm at time `n`:
`∫ ‖f_{τ ∧ n}‖ ≤ ∫ ‖f_n‖`. -/
theorem Martingale.integral_norm_stoppedValue_min_le (hf : Martingale f ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    ∫ ω, ‖stoppedValue f (fun ω ↦ min (τ ω) n) ω‖ ∂μ ≤ ∫ ω, ‖f n ω‖ ∂μ := by
  have key := hf.norm.expected_stoppedValue_mono (hτ.min_const n) (isStoppingTime_const ℱ n)
    (fun ω ↦ min_le_right _ _) (N := n) fun _ ↦ le_rfl
  rwa [stoppedValue_const, stoppedValue_norm] at key

end Nat

end MeasureTheory
