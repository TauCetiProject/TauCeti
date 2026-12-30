/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow.Bowen
public import TauCeti.Dynamics.Expansive.Flow.Entropy
public import TauCeti.Dynamics.Flow.BowenProperty
import TauCeti.Dynamics.Entropy.Pressure.Flow.BowenProperty
import TauCeti.Dynamics.Expansive.Pressure.EntropyExpansive

/-!
# Exponential lower bounds for flow pressure sums

Let `g` be a continuous real flow on a nonempty compact pseudometric space whose time-one map is
entropy-expansive at a positive scale `ε₁ > 0` for the dynamical pseudometric
`Flow.dynamicalPseudoMetricSpace g 1`, and let `F` be a continuous potential with the flow Bowen
property and pressure `P = flowTopologicalPressure g F`. Then there exist `ε₀ > 0` and `C > 0` such
that for every `0 < ε ≤ ε₀` and every `t ≥ 0`,
`exp (t * P) ≤ C * g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t`, with `C` independent of `t` and
`ε` (`Flow.exists_le_flowPressureNetSum_of_isEntropyExpansive`).

In particular, this holds for every Bowen–Walters expansive flow
(`TauCeti.IsExpansiveFlow.exists_le_flowPressureNetSum`), since its time-one map is
entropy-expansive for `Flow.dynamicalPseudoMetricSpace g 1`.

## Main results

* `Flow.exists_le_flowPressureNetSum_of_isEntropyExpansive`: uniform lower bound assuming only
  entropy-expansiveness of the time-one map at a positive scale.
* `TauCeti.IsExpansiveFlow.exists_le_flowPressureNetSum`: uniform lower bound for Bowen–Walters
  expansive flows.

## References

* R. Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. 164 (1972), 323–331.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), arXiv:1505.03803, §4.2.
-/

public section

open Dynamics Set TauCeti
open scoped ENNReal

section

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]

/-- **Lower bound for flow pressure sums from entropy-expansiveness of the time-one map.** Let `g`
be a continuous flow on a nonempty compact pseudometric space whose time-one map is
entropy-expansive at scale `ε₁ > 0` for the dynamical pseudometric
`Flow.dynamicalPseudoMetricSpace g 1`, and `F` a continuous potential with the flow Bowen property
and pressure `P`. At every small scale `ε`, the continuous-orbit pressure sums satisfy
`exp (t * P) ≤ C * g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t` for all `t ≥ 0`, with `C`
independent of `t` and `ε`. -/
theorem Flow.exists_le_flowPressureNetSum_of_isEntropyExpansive (g : Flow ℝ X) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) (hexp : @IsEntropyExpansive X (g.dynamicalPseudoMetricSpace 1) (g 1) ε₁)
    (F : C(X, ℝ)) (hF : HasFlowBowenProperty g F) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal (Real.exp (t * (flowTopologicalPressure g F).toReal)) ≤
        ENNReal.ofReal C * g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t := by
  let F₁ : C(X, ℝ) := ⟨flowTimeOnePotential g F, continuous_flowTimeOnePotential g F⟩
  have hF₁ : (F₁ : X → ℝ) = flowTimeOnePotential g F := by simp only [F₁, ContinuousMap.coe_mk]
  obtain ⟨ε₀, hε₀, C, hC, hlow⟩ :
      ∃ ε₀ > 0, ∃ C > 0, ∀ δ, 0 < δ → δ ≤ ε₀ → ∀ n : ℕ,
        ENNReal.ofReal (Real.exp (n * (topologicalPressure (g 1) F₁).toReal)) ≤
          ENNReal.ofReal C *
            pressureNetSum (g 1) F₁ {p | g.dynamicalDistance 1 p.1 p.2 ≤ δ} n := by
    have hlow' := @IsEntropyExpansive.exists_le_pressureNetSum X (g.dynamicalPseudoMetricSpace 1)
      _ (g 1) _ ε₁ hexp hε₁ (g.continuous_toFun 1) F₁ hF.hasBowenProperty_flowTimeOnePotential
    simpa only [g.dist_dynamicalPseudoMetricSpace 1, abs_one] using hlow'
  set P := (flowTopologicalPressure g F).toReal
  have hPeq : (topologicalPressure (g 1) F₁).toReal = P := by
    simp only [P, flowTopologicalPressure_def, hF₁]
  refine ⟨ε₀, hε₀, C * Real.exp (|P| + ‖F‖), by positivity, fun ε hε hle t ht ↦ ?_⟩
  have hstep : ENNReal.ofReal (Real.exp (⌊t⌋₊ * P)) ≤
      ENNReal.ofReal C * g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} ⌊t⌋₊ := by
    refine (hPeq ▸ hlow ε hε hle ⌊t⌋₊).trans (mul_le_mul_right ?_ _)
    rw [hF₁, ← g.flowBowenEntourage_dist_le_eq zero_le_one ε]
    exact g.pressureNetSum_timeOne_flowBowenEntourage_le F _ ⌊t⌋₊
  have hlift := g.flowPressureNetSum_le_mul_of_le F {p | dist p.1 p.2 ≤ ε} (Nat.floor_le ht)
  have hsub : t - ⌊t⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one t]
  calc ENNReal.ofReal (Real.exp (t * P))
      = ENNReal.ofReal (Real.exp ((t - ⌊t⌋₊) * P)) * ENNReal.ofReal (Real.exp (⌊t⌋₊ * P)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    _ ≤ ENNReal.ofReal (Real.exp |P|) *
          (ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (‖F‖ * (t - ⌊t⌋₊))) *
            g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t)) := by
        refine mul_le_mul (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
          (hstep.trans (by gcongr)) zero_le zero_le
        exact (mul_le_mul_of_nonneg_left (le_abs_self P) (sub_nonneg.2 (Nat.floor_le ht))).trans
          (mul_le_of_le_one_left (abs_nonneg P) hsub)
    _ ≤ ENNReal.ofReal (C * Real.exp (|P| + ‖F‖)) *
          g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have hFbound := Real.exp_le_exp.2 (mul_le_of_le_one_right (norm_nonneg F) hsub)
        calc Real.exp |P| * C * Real.exp (‖F‖ * (t - ⌊t⌋₊))
            ≤ Real.exp |P| * C * Real.exp ‖F‖ := by gcongr
          _ = C * Real.exp (|P| + ‖F‖) := by rw [Real.exp_add]; ring

/-- **Lower bound for flow pressure sums of expansive flows.** Let `g` be a Bowen–Walters expansive
continuous flow on a nonempty compact pseudometric space, and `F` a continuous potential with the
flow Bowen property and pressure `P`. At every small scale `ε`, the continuous-orbit pressure sums
satisfy `exp (t * P) ≤ C * g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t` for all `t ≥ 0`, with
`C` independent of `t` and `ε`. -/
theorem TauCeti.IsExpansiveFlow.exists_le_flowPressureNetSum {g : Flow ℝ X}
    (h : IsExpansiveFlow g) (F : C(X, ℝ)) (hF : HasFlowBowenProperty g F) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal (Real.exp (t * (flowTopologicalPressure g F).toReal)) ≤
        ENNReal.ofReal C * g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t := by
  obtain ⟨ε₁, hε₁, hexp⟩ := h.exists_isEntropyExpansive
  exact g.exists_le_flowPressureNetSum_of_isEntropyExpansive hε₁ (hexp 1) F hF

end
