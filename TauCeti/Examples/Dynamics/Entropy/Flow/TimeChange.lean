/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Coboundary
public import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.TimeChange
public import TauCeti.Dynamics.Flow.Conjugacy
public import TauCeti.Examples.Dynamics.Entropy.Flow.LowerGibbs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Dynamics.Entropy.Pressure.Flow.TimeChange
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
import TauCeti.Dynamics.Flow.OrbitIntegral
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.Topology.Circle.AddCircle

/-!
# Worked examples: time-`t` equilibrium states, rescaling, and flow coboundaries

* **Rescaling vs. unscaled potentials.** Speeding a flow up by `2` gives
  `P(ϕ(2·), F) = 2 P(ϕ, F / 2)`, whereas `P(ϕ(2·), 2 F) = 2 P(ϕ, F)`. On `UnitAddCircle` with the
  constant potential `F = 1`, these values are `1` and `2` respectively. For a flow coboundary `G`,
  both equal `2 h_top(ϕ¹)`.
* **Periodic-orbit coboundaries.** Along the unit-speed flow on `AddCircle p`, the integral of a
  flow coboundary over one period vanishes, and so does its integral against the time measure.
* **Necessity of flow invariance.** On `UnitAddCircle`, every Dirac mass is an equilibrium state of
  the time-one potential `F₁` for the time-one map `id`, but it is not flow-invariant and hence not
  a flow equilibrium state of `F`. Haar probability is a flow equilibrium state and therefore an
  equilibrium state of `F_t` for every time-`t` map (`t > 0`) and of `c • F` for every positive
  rescaling `c`.
* **Differentiation along a flow.** On `UnitAddCircle`, `ψ(s) = sin(2πs)` has derivative
  `2π cos(2πs)` along the unit-speed flow, leaving pressure and equilibrium states unchanged. For
  the continuous flow conjugate to real translation by `s ↦ s ^ (1 / 3)` (the inverse of `x ↦ x³`),
  the smooth function `id : ℝ → ℝ` is not differentiable along the orbit of `0` at time `0`.
-/

public section

open Dynamics Flow MeasureTheory Set TauCeti TauCeti.FlowEntropyExamples
  TauCeti.FlowLowerGibbsExamples
open scoped Real

namespace TauCeti.FlowTimeChangeExamples

section Rescaling

variable {X : Type*} [UniformSpace X] [CompactSpace X]

/-- Speeding a flow up by `2` without doubling the potential gives `2 * P(ϕ, F / 2)`. -/
theorem flowTopologicalPressure_timeChange_two (ϕ : Flow ℝ X) (F : C(X, ℝ)) :
    flowTopologicalPressure (ϕ.timeChange 2) F =
      ((2 : ℝ) : EReal) * flowTopologicalPressure ϕ ((2⁻¹ : ℝ) • F) := by
  have hF : (2 : ℝ) • ((2⁻¹ : ℝ) • F) = F := by
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  simpa only [hF] using flowTopologicalPressure_timeChange ϕ ((2⁻¹ : ℝ) • F) two_pos

/-- For a flow coboundary `G`, both `2 • G` and `G` have pressure `2 * h_top(ϕ¹)` under the
doubled flow `ϕ.timeChange 2`, so coboundaries do not distinguish the two scalings. -/
theorem flowTopologicalPressure_timeChange_two_coboundary (ϕ : Flow ℝ X) {ψ G : C(X, ℝ)}
    (hψ : ∀ x, HasDerivAt (fun t ↦ ψ (ϕ t x)) (G x) 0) :
    flowTopologicalPressure (ϕ.timeChange 2) ((2 : ℝ) • G) =
        ((2 : ℝ) : EReal) * coverEntropy (ϕ 1) univ ∧
      flowTopologicalPressure (ϕ.timeChange 2) G =
        ((2 : ℝ) : EReal) * coverEntropy (ϕ 1) univ := by
  have hG : flowTopologicalPressure ϕ G = coverEntropy (ϕ 1) univ := by
    simpa only [zero_add, flowTopologicalPressure_zero] using
      flowTopologicalPressure_add_of_hasDerivAt (ϕ := ϕ) (F := 0) hψ
  have hhalf : flowTopologicalPressure ϕ ((2⁻¹ : ℝ) • G) = coverEntropy (ϕ 1) univ := by
    have hψ' : ∀ x, HasDerivAt (fun t ↦ ((2⁻¹ : ℝ) • ψ) (ϕ t x)) (((2⁻¹ : ℝ) • G) x) 0 :=
      fun x ↦ by simpa only [smul_apply, smul_eq_mul] using (hψ x).const_mul (2⁻¹ : ℝ)
    simpa only [zero_add, flowTopologicalPressure_zero] using
      flowTopologicalPressure_add_of_hasDerivAt (ϕ := ϕ) (F := 0) hψ'
  refine ⟨?_, ?_⟩
  · rw [flowTopologicalPressure_timeChange ϕ G two_pos, hG]
  · rw [flowTopologicalPressure_timeChange_two, hhalf]

end Rescaling

/-- On `UnitAddCircle` with the constant potential `F = 1`, `P(ϕ(2·), 2 • F) = 2` while
`P(ϕ(2·), F) = 1`. -/
theorem flowTopologicalPressure_timeChange_two_const_one :
    let ϕ := AddCircle.translationFlow 1
    let F := ContinuousMap.const UnitAddCircle (1 : ℝ)
    flowTopologicalPressure (ϕ.timeChange 2) ((2 : ℝ) • F) = ((2 : ℝ) : EReal) ∧
      flowTopologicalPressure (ϕ.timeChange 2) F = ((1 : ℝ) : EReal) ∧
      flowTopologicalPressure (ϕ.timeChange 2) ((2 : ℝ) • F) ≠
        flowTopologicalPressure (ϕ.timeChange 2) F := by
  intro ϕ F
  have hvol : (volume : Measure UnitAddCircle).real univ = 1 := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp [measureReal_def]
  have h2 : flowTopologicalPressure (ϕ.timeChange 2) ((2 : ℝ) • F) = ((2 : ℝ) : EReal) := by
    rw [flowTopologicalPressure_timeChange ϕ F two_pos, flowTopologicalPressure_translationFlow_one]
    simp [F, hvol]
  have h1 : flowTopologicalPressure (ϕ.timeChange 2) F = ((1 : ℝ) : EReal) := by
    rw [flowTopologicalPressure_timeChange_two, flowTopologicalPressure_translationFlow_one]
    simp [F, hvol]
    norm_cast
    norm_num
  refine ⟨h2, h1, ?_⟩
  rw [h2, h1]
  norm_num

section Circle

variable {p : ℝ} [Fact (0 < p)]

omit [Fact (0 < p)] in
/-- Along the unit-speed flow on `AddCircle p`, the orbit integral of a flow coboundary over one
period `p` vanishes. -/
theorem intervalIntegral_period_translationFlow_eq_zero_of_hasDerivAt {ψ G : C(AddCircle p, ℝ)}
    (hψ : ∀ x, HasDerivAt (fun t ↦ ψ (AddCircle.translationFlow p t x)) (G x) 0)
    (x : AddCircle p) :
    ∫ s in (0 : ℝ)..p, G (AddCircle.translationFlow p s x) = 0 :=
  (AddCircle.translationFlow p).intervalIntegral_eq_zero_of_apply_eq_self_of_hasDerivAt
    G.continuous hψ
    ((AddCircle.translationFlow_apply_eq_self_iff p).2 (AddSubgroup.mem_zmultiples p))

/-- Against the time measure of `AddCircle p`, every flow coboundary of the unit-speed flow has
integral `0`. -/
theorem integral_timeMeasure_eq_zero_of_hasDerivAt {ψ G : C(AddCircle p, ℝ)}
    (hψ : ∀ x, HasDerivAt (fun t ↦ ψ (AddCircle.translationFlow p t x)) (G x) 0) :
    ∫ y, G y ∂(timeMeasure p : Measure (AddCircle p)) = 0 := by
  have hp : 0 < p := Fact.out
  have hinv : timeMeasure p ∈ flowInvariantProbabilities (AddCircle.translationFlow p) :=
    mem_flowInvariantProbabilities.2 fun t ↦ by
      rw [coe_timeMeasure]
      exact AddCircle.measurePreserving_translationFlow _ t
  exact (AddCircle.translationFlow p).integral_eq_zero_of_sub_eq_intervalIntegral hp.ne'
    ((AddCircle.translationFlow p).sub_eq_intervalIntegral_of_hasDerivAt G.continuous hψ p) hinv

end Circle

/-- The time measure on `UnitAddCircle` is a flow equilibrium state of every continuous potential
for the unit-speed flow. -/
theorem isFlowEquilibriumState_timeMeasure_translationFlow_one (F : C(UnitAddCircle, ℝ)) :
    IsFlowEquilibriumState (AddCircle.translationFlow 1) F (timeMeasure 1) := by
  have hinv : timeMeasure 1 ∈ flowInvariantProbabilities (AddCircle.translationFlow 1) :=
    mem_flowInvariantProbabilities.2 fun t ↦ by
      rw [coe_timeMeasure]
      exact AddCircle.measurePreserving_translationFlow _ t
  refine IsFlowEquilibriumState.of_mem_flowInvariantProbabilities hinv ?_
  have hid : AddCircle.translationFlow 1 1 = id :=
    (AddCircle.translationFlow_eq_id_iff 1).2 (AddSubgroup.mem_zmultiples 1)
  rw [hid, measureEntropy_id, EReal.coe_ennreal_zero, zero_add,
    flowTopologicalPressure_translationFlow_one, coe_timeMeasure,
    AddCircle.volume_eq_smul_haarAddCircle]
  simp

/-- The time measure on `UnitAddCircle` is an equilibrium state of `F_t` for every time-`t` map
(`t > 0`) and of `c • F` for every positive rescaling `c`. -/
example (F : C(UnitAddCircle, ℝ)) {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    IsEquilibriumState (AddCircle.translationFlow 1 t)
        (fun x ↦ ∫ s in (0 : ℝ)..t, F (AddCircle.translationFlow 1 s x)) (timeMeasure 1) ∧
      IsFlowEquilibriumState ((AddCircle.translationFlow 1).timeChange c) (c • F)
        (timeMeasure 1) := by
  have h := isFlowEquilibriumState_timeMeasure_translationFlow_one F
  exact ⟨(isFlowEquilibriumState_iff_isEquilibriumState_apply_of_mem
      h.mem_flowInvariantProbabilities ht).1 h,
    (isFlowEquilibriumState_timeChange_iff hc).2 h⟩

/-- For every `x : UnitAddCircle` and continuous `F`, the Dirac mass at `x` is an equilibrium state
of `F₁` for the time-one map `id`, but it is not flow-invariant and therefore not a flow
equilibrium state of `F`. -/
theorem isEquilibriumState_dirac_and_not_isFlowEquilibriumState_translationFlow_one
    (F : C(UnitAddCircle, ℝ)) (x : UnitAddCircle) :
    let ϕ := AddCircle.translationFlow 1
    let δ : ProbabilityMeasure UnitAddCircle := ⟨Measure.dirac x, inferInstance⟩
    IsEquilibriumState (ϕ 1) (flowTimeOnePotential ϕ F) δ ∧
      δ ∉ flowInvariantProbabilities ϕ ∧
      ¬ IsFlowEquilibriumState ϕ F δ := by
  intro ϕ δ
  have hid : ϕ 1 = id := (AddCircle.translationFlow_eq_id_iff 1).2 (AddSubgroup.mem_zmultiples 1)
  have heq : IsEquilibriumState (ϕ 1) (flowTimeOnePotential ϕ F) δ := by
    refine IsEquilibriumState.of_mem_invariantProbabilities ?_ ?_
    · rw [mem_invariantProbabilities, hid]
      exact MeasurePreserving.id _
    · have hpot : flowTimeOnePotential ϕ F = fun _ ↦ ∫ y, F y :=
        funext (flowTimeOnePotential_translationFlow_one F)
      have htop : topologicalPressure id (flowTimeOnePotential ϕ F) =
          ((∫ y, F y : ℝ) : EReal) := by
        rw [← hid, ← flowTopologicalPressure_def, flowTopologicalPressure_translationFlow_one]
      simp only [δ, ProbabilityMeasure.coe_mk, hid, measureEntropy_dirac,
        EReal.coe_ennreal_zero, zero_add, htop]
      rw [hpot, MeasureTheory.integral_const, probReal_univ, one_smul]
  have hnotinv : δ ∉ flowInvariantProbabilities ϕ := by
    intro hinv
    have hmp := mem_flowInvariantProbabilities.1 hinv (1 / 2 : ℝ)
    have hm := hmp.measure_preimage (measurableSet_singleton x).nullMeasurableSet
    have hne : ϕ (1 / 2 : ℝ) x ≠ x := by
      rw [AddCircle.translationFlow_apply]
      intro h
      exact AddCircle.coe_half_period_ne_zero one_ne_zero (add_eq_left.1 h)
    have hpre : x ∉ ϕ (2⁻¹ : ℝ) ⁻¹' {x} := by
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      simpa only [one_div] using hne
    simp [δ, Measure.dirac_apply' x (measurableSet_singleton x), hpre] at hm
  exact ⟨heq, hnotinv, fun h ↦ hnotinv h.mem_flowInvariantProbabilities⟩

/-- On `UnitAddCircle`, the smooth function `ψ x = (AddCircle.toCircle x : ℂ).im` (equal to
`sin (2πs)` at `x = (s : UnitAddCircle)`) has derivative `2π * (AddCircle.toCircle x : ℂ).re`
(equal to `2π cos (2πs)`) along the unit-speed flow. -/
theorem hasDerivAt_im_toCircle_translationFlow_one (x : UnitAddCircle) :
    HasDerivAt (fun t ↦ (AddCircle.toCircle (AddCircle.translationFlow 1 t x) : ℂ).im)
      (2 * π * (AddCircle.toCircle x : ℂ).re) 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    have hfun : (fun t : ℝ ↦
        (AddCircle.toCircle (AddCircle.translationFlow 1 t (s : UnitAddCircle)) : ℂ).im) =
        fun t : ℝ ↦ Real.sin (2 * π * (s + t)) := by
      ext t
      rw [AddCircle.translationFlow_apply, ← AddCircle.coe_add, AddCircle.im_toCircle_coe, div_one]
    rw [hfun, AddCircle.re_toCircle_coe, div_one]
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * π * (s + t)) (2 * π) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ s + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add s
      simpa only [mul_one] using h1.const_mul (2 * π)
    have hs := (Real.hasDerivAt_sin (2 * π * (s + 0))).comp 0 hd
    exact (by simpa only [Function.comp_def, add_zero, mul_comm (2 * π)] using hs)

/-- Adding the flow derivative `2π cos (2πs)` of `sin (2πs)` to a potential on `UnitAddCircle`
leaves its flow equilibrium states unchanged. -/
theorem isFlowEquilibriumState_add_two_pi_cos_iff (F : C(UnitAddCircle, ℝ))
    (ν : ProbabilityMeasure UnitAddCircle) :
    let G : C(UnitAddCircle, ℝ) :=
      ⟨fun x ↦ 2 * π * (AddCircle.toCircle x : ℂ).re, by fun_prop⟩
    IsFlowEquilibriumState (AddCircle.translationFlow 1) (F + G) ν ↔
      IsFlowEquilibriumState (AddCircle.translationFlow 1) F ν := by
  let ψ : C(UnitAddCircle, ℝ) := ⟨fun x ↦ (AddCircle.toCircle x : ℂ).im, by fun_prop⟩
  exact isFlowEquilibriumState_add_of_hasDerivAt_iff F (u := ψ)
    hasDerivAt_im_toCircle_translationFlow_one

/-- The homeomorphism `s ↦ s ^ (1 / 3)` of `ℝ` (inverse of `x ↦ x³`) exists, and for the
continuous flow `g` obtained by conjugating real translation by any such homeomorphism `e`, the
smooth coordinate function `id : ℝ → ℝ` is not differentiable along the orbit of `0` at time `0`. -/
theorem not_differentiableAt_orbit_conjFlow_cbrt :
    let τ : Flow ℝ ℝ :=
      { toFun := fun t x ↦ x + t
        cont' := continuous_snd.add continuous_fst
        map_add' := fun t s x ↦ by ring
        map_zero' := fun x ↦ add_zero x }
    ∃ e : ℝ ≃ₜ ℝ, (∀ x : ℝ, e.symm x = x ^ 3) ∧
      ¬ DifferentiableAt ℝ (fun t : ℝ ↦ id (e.conjFlow τ t 0)) 0 := by
  intro τ
  let iso : ℝ ≃o ℝ :=
    StrictMono.orderIsoOfSurjective (fun x : ℝ ↦ x ^ 3)
      ((by decide : Odd 3).strictMono_pow) fun y ↦ by
        by_cases hy : 0 ≤ y
        · refine ⟨y ^ (1 / 3 : ℝ), ?_⟩
          dsimp only
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
          norm_num
        · have hny : 0 ≤ -y := by linarith
          refine ⟨-((-y) ^ (1 / 3 : ℝ)), ?_⟩
          dsimp only
          rw [show (-((-y) ^ (1 / 3 : ℝ))) ^ 3 = -(((-y) ^ (1 / 3 : ℝ)) ^ 3) by ring,
            ← Real.rpow_natCast, ← Real.rpow_mul hny]
          norm_num
  have hiso (x : ℝ) : iso x = x ^ 3 :=
    congrFun (StrictMono.coe_orderIsoOfSurjective _ _ _) x
  have hiso0 : iso 0 = 0 := by rw [hiso]; norm_num
  refine ⟨iso.toHomeomorph.symm, hiso, fun hd ↦ ?_⟩
  let g : Flow ℝ ℝ := iso.toHomeomorph.symm.conjFlow τ
  have h0 : g 0 0 = 0 := g.map_zero_apply 0
  have hcube : (fun t : ℝ ↦ (g t 0) ^ 3) = id := by
    ext t
    rw [← hiso, id_eq]
    simp only [g, τ, Homeomorph.conjFlow_apply, Homeomorph.symm_symm,
      OrderIso.coe_toHomeomorph, OrderIso.coe_toHomeomorph_symm,
      iso.apply_symm_apply, hiso0, zero_add]
  have hder : HasDerivAt (fun t : ℝ ↦ (g t 0) ^ 3) (3 * (g 0 0) ^ 2 * deriv (fun t ↦ g t 0) 0) 0 :=
    (hd.hasDerivAt).pow 3
  rw [hcube, h0] at hder
  have hzero : HasDerivAt (id : ℝ → ℝ) 0 0 := by simpa using hder
  have := hzero.unique (hasDerivAt_id (0 : ℝ))
  norm_num at this

end TauCeti.FlowTimeChangeExamples
