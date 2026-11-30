/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow.Bowen
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import TauCeti.Data.EReal.Operations

/-!
# Pressure of time changes and of time-`t` maps of a flow

Let `ϕ` be a continuous real flow on a compact uniform space and `F` a continuous potential.
Speeding the flow up by a factor `c > 0` multiplies its pressure for the potential `c • F` by `c`:

```text
flowTopologicalPressure (ϕ.timeChange c) (c • F) = c * flowTopologicalPressure ϕ F.
```

Equivalently, the pressure of the time-`t` map `ϕ t`, `t > 0`, for the orbit integral
`F_t x = ∫ s in 0..t, F (ϕ s x)` is `t` times the pressure of the flow. For `F = 0` this recovers
the proportionality `coverEntropy (ϕ t) univ = t * coverEntropy (ϕ 1) univ` of the entropy.

The proof reads both pressures off the separated-set form at real time horizons
(`Flow.flowTopologicalPressure_eq_iSup_limsup_flowPressureNetSum`): continuous-orbit Bowen nets
over `[0,t]` for the time change are Bowen nets over `[0,c * t]` for `ϕ`, with the same weights,
so the growth rate at each entourage is multiplied by `c`.

## Main results

* `Flow.flowPressureNetSum_timeChange`: the Bowen net sums of the time change at horizon `t` are
  those of `ϕ` at horizon `c * t`.
* `TauCeti.flowTopologicalPressure_timeChange`:
  `flowTopologicalPressure (ϕ.timeChange c) (c • F) = c * flowTopologicalPressure ϕ F`.
* `TauCeti.topologicalPressure_flow_of_pos`: for `t > 0`,
  `topologicalPressure (ϕ t) F_t = t * flowTopologicalPressure ϕ F`.

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975),
  181–202: the pressure of a flow as the pressure of its time-one map, and (Remark 4.5) the
  rescaling of time.
-/

public section

open Dynamics Filter Set
open scoped ENNReal Uniformity

variable {X : Type*}

namespace Flow

/-- The continuous-orbit Bowen net sums of `c • F` for the time change by `c > 0` at horizon `t`
are those of `F` for the original flow at horizon `c * t`. -/
theorem flowPressureNetSum_timeChange [TopologicalSpace X] (ϕ : Flow ℝ X) (F : C(X, ℝ))
    (U : SetRel X X) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    flowPressureNetSum (ϕ.timeChange c) (c • F) U t = flowPressureNetSum ϕ F U (c * t) := by
  simp only [flowPressureNetSum_def, flowBowenEntourage_timeChange ϕ U hc,
    TauCeti.intervalIntegral_comp_timeChange]

end Flow

namespace TauCeti

variable [UniformSpace X] [CompactSpace X] (ϕ : Flow ℝ X) (F : C(X, ℝ))

/-- Speeding a flow up by a factor `c > 0` multiplies its pressure for `c • F` by `c`:
`P(ϕ (c * ·), c • F) = c * P(ϕ, F)`. -/
theorem flowTopologicalPressure_timeChange {c : ℝ} (hc : 0 < c) :
    flowTopologicalPressure (ϕ.timeChange c) (c • F) = c * flowTopologicalPressure ϕ F := by
  set L : SetRel X X → EReal := fun U ↦
    limsup (fun t : ℝ ↦ ENNReal.log (ϕ.flowPressureNetSum F U t) / (t : EReal)) atTop
  have hc' : (0 : EReal) < c := EReal.coe_pos.2 hc
  -- At each entourage, the upper growth rate of the time change is `c` times that of `ϕ`.
  have hL (U : SetRel X X) :
      limsup (fun t : ℝ ↦ ENNReal.log ((ϕ.timeChange c).flowPressureNetSum (c • F) U t) /
        (t : EReal)) atTop = c * L U := by
    have hev : (fun t : ℝ ↦ ENNReal.log ((ϕ.timeChange c).flowPressureNetSum (c • F) U t) /
        (t : EReal)) = fun t ↦ (c : EReal) *
          (ENNReal.log (ϕ.flowPressureNetSum F U (c * t)) / ((c * t : ℝ) : EReal)) := by
      funext t
      rw [Flow.flowPressureNetSum_timeChange ϕ F U hc, EReal.mul_div, EReal.coe_mul,
        mul_comm (c : EReal), mul_comm (c : EReal) (t : EReal),
        EReal.mul_div_mul_cancel (EReal.coe_ne_bot c) (EReal.coe_ne_top c) hc'.ne']
    rw [hev, EReal.limsup_const_mul_of_nonneg_of_ne_top hc'.le (EReal.coe_ne_top c)]
    have hmap : map (fun t : ℝ ↦ c * t) atTop = atTop := (OrderIso.mulLeft₀ c hc).map_atTop
    congr 1
    exact (limsup_comp (fun s : ℝ ↦ ENNReal.log (ϕ.flowPressureNetSum F U s) / (s : EReal))
      (c * ·) atTop).trans (by rw [hmap])
  rw [Flow.flowTopologicalPressure_eq_iSup_limsup_flowPressureNetSum,
    Flow.flowTopologicalPressure_eq_iSup_limsup_flowPressureNetSum]
  simp only [hL]
  refine le_antisymm (iSup₂_le fun U hU ↦ mul_le_mul_of_nonneg_left (le_iSup₂ (f := fun U _ ↦ L U)
    U hU) hc'.le) ?_
  exact EReal.mul_iSup_le hc' (EReal.coe_ne_top c) fun U ↦
    EReal.mul_iSup_le hc' (EReal.coe_ne_top c) fun hU ↦ le_iSup₂_of_le U hU le_rfl

/-- For `t > 0`, the pressure of the time-`t` map of a flow for the orbit integral
`F_t x = ∫ s in 0..t, F (ϕ s x)` is `t` times the pressure of the flow. -/
theorem topologicalPressure_flow_of_pos {t : ℝ} (ht : 0 < t) :
    topologicalPressure (ϕ t) (fun x ↦ ∫ s in (0 : ℝ)..t, F (ϕ s x)) =
      t * flowTopologicalPressure ϕ F := by
  rw [← flowTopologicalPressure_timeChange ϕ F ht, flowTopologicalPressure_def,
    Flow.timeChange_apply, mul_one]
  exact congrArg _ (funext fun x ↦ (flowTimeOnePotential_timeChange ϕ F t x).symm)

end TauCeti
