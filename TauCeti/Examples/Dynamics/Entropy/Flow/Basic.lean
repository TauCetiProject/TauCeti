/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow
public import TauCeti.Dynamics.Flow.Basic
public import TauCeti.Dynamics.TopologicalEntropy.Flow
public import TauCeti.Topology.Instances.AddCircle.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Dynamics.Entropy.Equicontinuous
import TauCeti.Data.EReal.Operations
import TauCeti.Dynamics.Entropy.Pressure.Flow.TimeChange
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Worked examples: entropy and pressure of continuous flows

* **Time change.** For `c > 0` the time change `t ↦ ϕ (c * t)` of a flow on a compact space is a
  flow whose time-`1` map has `c` times the entropy of the time-`1` map of `ϕ`: flow entropy
  depends on the time scale. Its pressure for `c • F` is `c` times the pressure of `ϕ` for `F`;
  for a constant potential this is `c * (h + a)`, with `h` the entropy of the time-`1` map of `ϕ`.
* **Unit-speed circle flow.** Every time-`t` map of the translation flow of `AddCircle p` is a
  rotation, of entropy `0`; so is the flow's pressure for the zero potential. The pressure of a
  continuous potential `F` is its orbit average `p⁻¹ * ∫ F d volume`. On `UnitAddCircle`
  the time-`1` map is the identity and the time-`1` potential `F₁ x = ∫ s in 0..1, F (x + s)` is
  the constant `∫ F d volume`, so the flow pressure of every continuous potential `F` is
  `∫ F d volume`, and the time-`t` map, `t > 0`, has pressure `t * ∫ F d volume` for the orbit
  integral `F_t`.
* **Trivial flow.** For the trivial flow the time-`1` potential is `F` itself, and on a nonempty
  finite space the flow pressure is `max F`, the pressure of the identity map.
-/

public section

open Set Dynamics TauCeti

namespace TauCeti.FlowEntropyExamples

variable {X : Type*} [UniformSpace X] [CompactSpace X]

/-- A time change by `c > 0` multiplies the entropy of the time-`1` map by `c`. -/
example (ϕ : Flow ℝ X) {c : ℝ} (hc : 0 < c) :
    coverEntropy (ϕ.timeChange c 1) univ = c * coverEntropy (ϕ 1) univ := by
  rw [Flow.timeChange_apply, mul_one, coverEntropy_flow_of_pos ϕ hc]

/-- Doubling the speed of a flow doubles its pressure for the doubled potential. -/
example (ϕ : Flow ℝ X) (F : C(X, ℝ)) :
    flowTopologicalPressure (ϕ.timeChange 2) ((2 : ℝ) • F) =
      ((2 : ℝ) : EReal) * flowTopologicalPressure ϕ F :=
  flowTopologicalPressure_timeChange ϕ F two_pos

/-- For a constant potential `a`, the time change by `c > 0` has pressure `c * (h + a)` for the
potential `c * a`, where `h` is the entropy of the time-`1` map of the original flow. -/
example (ϕ : Flow ℝ X) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    flowTopologicalPressure (ϕ.timeChange c) (c • ContinuousMap.const X a) =
      c * (coverEntropy (ϕ 1) univ + a) := by
  rw [flowTopologicalPressure_timeChange ϕ _ hc, ← zero_add (ContinuousMap.const X a),
    flowTopologicalPressure_add_const, flowTopologicalPressure_zero]

/-- Every time-`t` map of the unit-speed flow on the circle has entropy `0`. -/
example {p : ℝ} [Fact (0 < p)] (t : ℝ) :
    coverEntropy (AddCircle.translationFlow p t) univ = 0 := by
  rw [AddCircle.translationFlow_eq_add_right, coverEntropy_addCircle_add_right_eq_zero]

/-- The unit-speed flow on the circle has pressure `0` for the zero potential. -/
example {p : ℝ} [Fact (0 < p)] :
    flowTopologicalPressure (AddCircle.translationFlow p) 0 = 0 := by
  rw [flowTopologicalPressure_zero, AddCircle.translationFlow_eq_add_right,
    coverEntropy_addCircle_add_right_eq_zero]

/-- The entropy of the time-`t` maps of the unit-speed circle flow agrees with
`coverEntropy_flow_univ`: `0 = |t| * 0`. -/
example {p : ℝ} [Fact (0 < p)] (t : ℝ) :
    coverEntropy (AddCircle.translationFlow p t) univ =
      |t| * coverEntropy (AddCircle.translationFlow p 1) univ :=
  coverEntropy_flow_univ _ t

/-- For the trivial flow on a nonempty finite space, the flow pressure is the maximum of the
potential. -/
example {Y : Type*} [UniformSpace Y] [Fintype Y] [Nonempty Y] (F : C(Y, ℝ)) :
    flowTopologicalPressure (Flow.id ℝ Y) F =
      (Finset.univ.sup' Finset.univ_nonempty F : ℝ) := by
  rw [flowTopologicalPressure_id, topologicalPressure_id]

/-- On `UnitAddCircle`, the time-`1` potential of the unit-speed flow is the constant
`∫ F d volume`. -/
theorem flowTimeOnePotential_translationFlow_one (F : C(UnitAddCircle, ℝ)) (x : UnitAddCircle) :
    flowTimeOnePotential (AddCircle.translationFlow 1) F x = ∫ y, F y := by
  rw [flowTimeOnePotential_def, AddCircle.intervalIntegral_translationFlow_period]

/-- The pressure of the unit-speed flow on the circle of length `p` is the orbit average of the
potential. -/
theorem flowTopologicalPressure_translationFlow {p : ℝ} [Fact (0 < p)] (F : C(AddCircle p, ℝ)) :
    flowTopologicalPressure (AddCircle.translationFlow p) F = ((p⁻¹ * ∫ y, F y : ℝ) : EReal) := by
  have hp : 0 < p := Fact.out
  have hid : AddCircle.translationFlow p p = id :=
    (AddCircle.translationFlow_eq_id_iff p).2 (AddSubgroup.mem_zmultiples p)
  have h := topologicalPressure_flow_of_pos (AddCircle.translationFlow p) F hp
  rw [hid, funext (AddCircle.intervalIntegral_translationFlow_period F), topologicalPressure_const,
    coverEntropy_id_eq_zero isCompact_univ.totallyBounded univ_nonempty, zero_add] at h
  rw [EReal.coe_mul, h, EReal.coe_inv_mul_cancel_left hp.ne']

/-- **Check.** The unit-speed flow on `UnitAddCircle` has pressure `∫ F d volume` for every
continuous potential `F`. -/
theorem flowTopologicalPressure_translationFlow_one (F : C(UnitAddCircle, ℝ)) :
    flowTopologicalPressure (AddCircle.translationFlow 1) F = ((∫ y, F y : ℝ) : EReal) := by
  rw [flowTopologicalPressure_translationFlow, inv_one, one_mul]

/-- **Check.** For `t > 0`, the time-`t` map of the unit-speed flow on `UnitAddCircle` has pressure
`t * ∫ F d volume` for the orbit integral `F_t x = ∫ s in 0..t, F (x + s)`. -/
example (F : C(UnitAddCircle, ℝ)) {t : ℝ} (ht : 0 < t) :
    topologicalPressure (AddCircle.translationFlow 1 t)
        (fun x ↦ ∫ s in (0 : ℝ)..t, F (AddCircle.translationFlow 1 s x)) =
      t * ((∫ y, F y : ℝ) : EReal) := by
  rw [topologicalPressure_flow_of_pos _ F ht, flowTopologicalPressure_translationFlow_one]

end TauCeti.FlowEntropyExamples
