/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.SimpleStrategy.Basic
public import TauCeti.Probability.Process.SimpleProcess.Basic

/-!
# Simple strategies as simple processes

A simple strategy with bounded positions `a j`, chosen at the trading dates `τ j`, is the real
simple process `TauCeti.SimpleProcess.ofGridSeq τ n a`: its holding process
`TauCeti.Finance.simpleHolding τ n a` is the process of that simple process
(`TauCeti.SimpleProcess.coe_ofGridSeq_eq_simpleHolding`), and its gains
`TauCeti.Finance.simpleGains τ n a X` are the elementary integral against the price process
(`TauCeti.SimpleProcess.integral_ofGridSeq_eq_simpleGains`). Statements about the elementary
integral of simple processes therefore apply to the gains of simple strategies.
-/

public section

open MeasureTheory

namespace TauCeti.SimpleProcess

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} {τ : ℕ → ι} {n : ℕ} {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
  (ha : ∀ j < n, StronglyMeasurable[𝓕 (τ j)] (a j)) (hb : ∀ j < n, ∃ C, ∀ ω, ‖a j ω‖ ≤ C)

/-- The process of the real simple process `ofGridSeq τ n a` is the holding process of the simple
strategy with positions `a` at the dates `τ`. -/
theorem coe_ofGridSeq_eq_simpleHolding :
    ⇑(ofGridSeq τ n a hτ ha hb) = Finance.simpleHolding τ n a := by
  ext t ω
  rw [ofGridSeq_apply, Finance.simpleHolding_def]

/-- The elementary integral of the real simple process `ofGridSeq τ n a` against `X` is the gains
process of the simple strategy with positions `a` at the dates `τ`. -/
theorem integral_ofGridSeq_eq_simpleGains (X : ι → Ω → ℝ) :
    (ofGridSeq τ n a hτ ha hb ● X) = Finance.simpleGains τ n a X := by
  ext t ω
  simp only [integral_ofGridSeq_apply, Finance.simpleGains_def, ContinuousLinearMap.mul_apply']

end TauCeti.SimpleProcess
