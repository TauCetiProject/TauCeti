/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.Flow.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Flow.OrbitIntegral

/-!
# Topological pressure of continuous flows

For a continuous real flow `ϕ` on a uniform space and a continuous potential `F : C(X, ℝ)`, the
topological pressure of the flow is the pressure of its time-`1` map for the potential
`F₁ x = ∫ s in 0..1, F (ϕ s x)`, the integral of `F` along the unit flow segment from `x`:

```text
flowTopologicalPressure ϕ F = topologicalPressure (ϕ 1) F₁.
```

The Birkhoff sums of `F₁` under the time-`1` map are the integrals of `F` along flow segments of
integer length: `birkhoffSum (ϕ 1) F₁ n x = ∫ s in 0..n, F (ϕ s x)`. For the zero potential the
flow pressure is the topological entropy of the time-`1` map.

## Main definitions

* `TauCeti.flowTimeOnePotential ϕ F`: the potential `F₁ x = ∫ s in 0..1, F (ϕ s x)`.
* `TauCeti.flowTopologicalPressure ϕ F`: the pressure `topologicalPressure (ϕ 1) F₁`.

## Main results

* `TauCeti.intervalIntegrable_comp_flow`: `s ↦ F (ϕ s x)` is interval integrable.
* `TauCeti.intervalIntegral_comp_flow_add`: orbit integrals split at an intermediate time.
* `TauCeti.continuous_flowTimeOnePotential`: `F₁` is continuous.
* `TauCeti.flowTimeOnePotential_add`, `TauCeti.flowTimeOnePotential_eq_of_coboundary`: `F₁` is
  additive in `F`, and is a coboundary for the time-`1` map if `F` is one for the flow.
* `TauCeti.birkhoffSum_flowTimeOnePotential`: `birkhoffSum (ϕ 1) F₁ n x = ∫ s in 0..n, F (ϕ s x)`.
* `TauCeti.flowTopologicalPressure_zero`: `flowTopologicalPressure ϕ 0 = coverEntropy (ϕ 1) univ`.
* `TauCeti.flowTopologicalPressure_mono`, `TauCeti.flowTopologicalPressure_add_const`:
  monotonicity in the potential and `P(ϕ, F + c) = P(ϕ, F) + c`.
* `TauCeti.flowTopologicalPressure_add_coboundary`: on a compact space, adding a flow coboundary to
  the potential does not change the pressure.
* `TauCeti.intervalIntegral_comp_timeChange`, `TauCeti.flowTimeOnePotential_timeChange`: orbit
  integrals of `c • F` for the time change `t ↦ ϕ (c * t)` are orbit integrals of `F` for `ϕ` over
  segments `c` times as long.
* `TauCeti.flowTopologicalPressure_id`: for the trivial flow, `F₁ = F` and the flow pressure is the
  pressure of the identity map.

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975),
  181–202: the topological pressure of a flow, as the pressure of its time-`1` map for the
  potential `F₁`.
-/

public section

namespace TauCeti

open Dynamics Set intervalIntegral

section Potential

variable {X : Type*} [TopologicalSpace X] (ϕ : Flow ℝ X) (F : C(X, ℝ))

/-- The integral of a potential `F` along the unit flow segment starting at `x`:
`F₁ x = ∫ s in 0..1, F (ϕ s x)`. -/
noncomputable def flowTimeOnePotential (x : X) : ℝ :=
  ∫ s in (0 : ℝ)..1, F (ϕ s x)

theorem flowTimeOnePotential_def (x : X) :
    flowTimeOnePotential ϕ F x = ∫ s in (0 : ℝ)..1, F (ϕ s x) :=
  (rfl)

/-- The time-`1` potential `F₁` of a continuous potential is continuous. -/
theorem continuous_flowTimeOnePotential : Continuous (flowTimeOnePotential ϕ F) :=
  continuous_parametric_intervalIntegral_of_continuous' (f := fun x s ↦ F (ϕ s x))
    (F.continuous.comp (ϕ.continuous continuous_snd continuous_fst)) 0 1

/-- A continuous function composed with a flow line, `s ↦ F (ϕ s x)`, is interval integrable. -/
theorem intervalIntegrable_comp_flow {E : Type*} [NormedAddCommGroup E] (F : C(X, E)) (x : X)
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsLocallyFiniteMeasure μ] (a b : ℝ) :
    IntervalIntegrable (fun s ↦ F (ϕ s x)) μ a b :=
  (F.continuous.comp' (ϕ.continuous_eval_const x)).intervalIntegrable a b

/-- The time-`1` potential is additive in the potential. -/
@[simp]
theorem flowTimeOnePotential_add (F G : C(X, ℝ)) :
    flowTimeOnePotential ϕ (F + G) = flowTimeOnePotential ϕ F + flowTimeOnePotential ϕ G := by
  ext x
  simp only [flowTimeOnePotential_def, Pi.add_apply, add_apply]
  exact integral_add (intervalIntegrable_comp_flow ϕ F x _ _)
    (intervalIntegrable_comp_flow ϕ G x _ _)

/-- The time-`1` potential of a constant is that constant. -/
@[simp]
theorem flowTimeOnePotential_const (c : ℝ) :
    flowTimeOnePotential ϕ (ContinuousMap.const X c) = fun _ ↦ c := by
  ext x
  simp [flowTimeOnePotential_def]

/-- If `G` is a coboundary for the flow, in the sense that a continuous `u` has
`u (ϕ t x) - u x = ∫ s in 0..t, G (ϕ s x)`, then the time-`1` potential of `G` is a coboundary for
the time-`1` map. -/
theorem flowTimeOnePotential_eq_of_coboundary {u G : C(X, ℝ)}
    (h : ∀ (t : ℝ) (x : X), u (ϕ t x) - u x = ∫ s in (0 : ℝ)..t, G (ϕ s x)) :
    flowTimeOnePotential ϕ G = u ∘ ϕ 1 - u :=
  funext fun x ↦ (h 1 x).symm

/-- The integral of `F` along the flow line from `x` over `[0, a + b]` splits at time `a`, with
the second integral taken along the flow line from `ϕ a x`. -/
theorem intervalIntegral_comp_flow_add (a b : ℝ) (x : X) :
    (∫ s in (0 : ℝ)..(a + b), F (ϕ s x)) =
      (∫ s in (0 : ℝ)..a, F (ϕ s x)) + ∫ s in (0 : ℝ)..b, F (ϕ s (ϕ a x)) := by
  have hshift : (∫ s in (0 : ℝ)..b, F (ϕ s (ϕ a x))) = ∫ s in a..(a + b), F (ϕ s x) := by
    simp_rw [← ϕ.map_add]
    rw [intervalIntegral.integral_comp_add_right (fun s ↦ F (ϕ s x)), zero_add, add_comm b]
  rw [hshift, integral_add_adjacent_intervals
    (intervalIntegrable_comp_flow ϕ F x _ _) (intervalIntegrable_comp_flow ϕ F x _ _)]

/-- The Birkhoff sums of `F₁` under the time-`1` map are the integrals of `F` along flow segments
of integer length. -/
theorem birkhoffSum_flowTimeOnePotential (n : ℕ) (x : X) :
    birkhoffSum (ϕ 1) (flowTimeOnePotential ϕ F) n x = ∫ s in (0 : ℝ)..n, F (ϕ s x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hit : (ϕ 1)^[n] x = ϕ n x := by rw [← ϕ.map_nsmul, nsmul_one]
    rw [birkhoffSum_succ_apply, ih, hit, Nat.cast_succ, intervalIntegral_comp_flow_add,
      flowTimeOnePotential_def]

/-- The integral of `c • F` along the segment `[0,t]` of the time change by `c` is the integral of
`F` along the segment `[0,c * t]` of the original flow. -/
theorem intervalIntegral_comp_timeChange (c t : ℝ) (x : X) :
    ∫ s in (0 : ℝ)..t, (c • F) (ϕ.timeChange c s x) = ∫ s in (0 : ℝ)..c * t, F (ϕ s x) := by
  simp only [Flow.timeChange_apply, smul_apply, intervalIntegral.integral_smul,
    smul_integral_comp_mul_left (fun s ↦ F (ϕ s x)), mul_zero]

/-- The time-`1` potential of `c • F` for the time change by `c` is the integral of `F` along the
flow segment of length `c`. -/
@[simp]
theorem flowTimeOnePotential_timeChange (c : ℝ) (x : X) :
    flowTimeOnePotential (ϕ.timeChange c) (c • F) x = ∫ s in (0 : ℝ)..c, F (ϕ s x) := by
  rw [flowTimeOnePotential_def, intervalIntegral_comp_timeChange, mul_one]

end Potential

section Pressure

variable {X : Type*} [UniformSpace X] (ϕ : Flow ℝ X) (F : C(X, ℝ))

/-- The topological pressure of a continuous real flow `ϕ` for a continuous potential `F`: the
pressure of the time-`1` map for the potential `F₁ x = ∫ s in 0..1, F (ϕ s x)`. -/
noncomputable def flowTopologicalPressure : EReal :=
  topologicalPressure (ϕ 1) (flowTimeOnePotential ϕ F)

theorem flowTopologicalPressure_def :
    flowTopologicalPressure ϕ F = topologicalPressure (ϕ 1) (flowTimeOnePotential ϕ F) :=
  (rfl)

/-- The pressure of a flow for the zero potential is the topological entropy of its time-`1`
map. -/
@[simp]
theorem flowTopologicalPressure_zero : flowTopologicalPressure ϕ 0 = coverEntropy (ϕ 1) univ := by
  have : flowTimeOnePotential ϕ 0 = 0 := by
    funext x
    simp [flowTimeOnePotential_def]
  rw [flowTopologicalPressure_def, this, topologicalPressure_zero]

variable {F} in
/-- The pressure of a flow is monotone in the potential. -/
theorem flowTopologicalPressure_mono {G : C(X, ℝ)} (h : ∀ x, F x ≤ G x) :
    flowTopologicalPressure ϕ F ≤ flowTopologicalPressure ϕ G :=
  topologicalPressure_mono fun x ↦ integral_mono_on zero_le_one
    (intervalIntegrable_comp_flow ϕ F x _ _) (intervalIntegrable_comp_flow ϕ G x _ _)
    fun _ _ ↦ h _

/-- Adding a constant `c` to the potential adds `c` to the pressure of a flow. -/
theorem flowTopologicalPressure_add_const (c : ℝ) :
    flowTopologicalPressure ϕ (F + ContinuousMap.const X c) = flowTopologicalPressure ϕ F + c := by
  have : flowTimeOnePotential ϕ (F + ContinuousMap.const X c) =
      fun x ↦ flowTimeOnePotential ϕ F x + c := by
    rw [flowTimeOnePotential_add, flowTimeOnePotential_const, Pi.add_def]
  rw [flowTopologicalPressure_def, this, topologicalPressure_add_const, flowTopologicalPressure_def]

/-- The pressure of a continuous potential for a flow on a nonempty compact space is not `⊥`. -/
theorem flowTopologicalPressure_ne_bot [CompactSpace X] [Nonempty X] :
    flowTopologicalPressure ϕ F ≠ ⊥ := by
  rw [flowTopologicalPressure_def]
  exact topologicalPressure_ne_bot_of_nonempty (ϕ 1)
    ⟨flowTimeOnePotential ϕ F, continuous_flowTimeOnePotential ϕ F⟩

variable {ϕ} in
/-- Adding to the potential a flow coboundary `G`, whose orbit integrals are the increments of a
continuous function `ψ`, does not change the pressure of a flow on a compact space. -/
theorem flowTopologicalPressure_add_coboundary [CompactSpace X] {ψ G : C(X, ℝ)}
    (hψ : ∀ (t : ℝ) (x : X), ψ (ϕ t x) - ψ x = ∫ s in (0 : ℝ)..t, G (ϕ s x)) :
    flowTopologicalPressure ϕ (F + G) = flowTopologicalPressure ϕ F := by
  rw [flowTopologicalPressure_def, flowTimeOnePotential_add,
    flowTimeOnePotential_eq_of_coboundary ϕ hψ, topologicalPressure_add_coboundary_continuousMap,
    flowTopologicalPressure_def]

variable {ϕ} in
/-- Adding to the potential a continuous function `G` that is the derivative of a continuous `ψ`
along the flow does not change the pressure of a flow on a compact space. -/
theorem flowTopologicalPressure_add_of_hasDerivAt [CompactSpace X] {ψ G : C(X, ℝ)}
    (hψ : ∀ x, HasDerivAt (fun t ↦ ψ (ϕ t x)) (G x) 0) :
    flowTopologicalPressure ϕ (F + G) = flowTopologicalPressure ϕ F :=
  flowTopologicalPressure_add_coboundary F
    (ϕ.sub_eq_intervalIntegral_of_hasDerivAt G.continuous hψ)

variable {ϕ} in
/-- Adding a flow coboundary and a constant `c` to the potential adds `c` to the pressure of a flow
on a compact space. -/
theorem flowTopologicalPressure_add_coboundary_add_const [CompactSpace X] {ψ G : C(X, ℝ)}
    (hψ : ∀ (t : ℝ) (x : X), ψ (ϕ t x) - ψ x = ∫ s in (0 : ℝ)..t, G (ϕ s x)) (c : ℝ) :
    flowTopologicalPressure ϕ (F + G + ContinuousMap.const X c) =
      flowTopologicalPressure ϕ F + c := by
  rw [flowTopologicalPressure_add_const, flowTopologicalPressure_add_coboundary F hψ]

variable {ϕ} in
/-- Adding a continuous derivative `G` of a continuous `ψ` along the flow and a constant `c` to the
potential adds `c` to the pressure of a flow on a compact space. -/
theorem flowTopologicalPressure_add_of_hasDerivAt_add_const [CompactSpace X] {ψ G : C(X, ℝ)}
    (hψ : ∀ x, HasDerivAt (fun t ↦ ψ (ϕ t x)) (G x) 0) (c : ℝ) :
    flowTopologicalPressure ϕ (F + G + ContinuousMap.const X c) =
      flowTopologicalPressure ϕ F + c :=
  flowTopologicalPressure_add_coboundary_add_const F
    (ϕ.sub_eq_intervalIntegral_of_hasDerivAt G.continuous hψ) c

/-- For the trivial flow the time-`1` potential is `F` itself. -/
@[simp]
theorem flowTimeOnePotential_id : flowTimeOnePotential (Flow.id ℝ X) F = F := by
  funext x
  simp [flowTimeOnePotential_def]

/-- For the trivial flow the flow pressure is the pressure of the identity map. -/
@[simp]
theorem flowTopologicalPressure_id :
    flowTopologicalPressure (Flow.id ℝ X) F = topologicalPressure id F := by
  rw [flowTopologicalPressure_def, flowTimeOnePotential_id, Flow.id_apply]

end Pressure

end TauCeti
