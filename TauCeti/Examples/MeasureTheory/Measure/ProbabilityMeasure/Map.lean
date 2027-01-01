/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import TauCeti.Examples.Probability.Process.SkorokhodSpace.FiniteDimensional
public import TauCeti.Probability.BrownianMotion.WienerMeasure
public import TauCeti.Probability.Process.SkorokhodSpace.Continuous
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Measurable

/-!
# Checks: the mapping theorem

These examples check the mapping theorem
`MeasureTheory.ProbabilityMeasure.tendsto_map_of_ae_continuousAt`: if probability measures `P i`
converge weakly to `Q`, and `h` is continuous at `Q`-almost every point, then the image laws
`(P i).map h` converge weakly to `Q.map h`.

* The continuity hypothesis cannot be dropped. On `ℝ`, the point masses at `1 / (n + 1)` converge
  to the point mass at `0`. Their images under the indicator function of `(0, ∞)` are all the point
  mass at `1`, while the image of the limit is the point mass at `0`. The limit gives full mass to
  `0`, the one point at which the indicator function is not continuous.
* On `D([0, ∞); ℝ)`, evaluation at time `1` is continuous at every path continuous at `1`. So it
  carries weak convergence to the law of Brownian motion, whose paths are continuous, over to
  convergence of the laws of the values at time `1` to the standard normal law.
* Evaluation at time `1` does not carry the convergence of the point masses at
  `1_{[1 + 1 / (n + 1), ∞)}` to the point mass at `1_{[1, ∞)}`, as shown in
  `TauCeti.Examples.Probability.Process.SkorokhodSpace.FiniteDimensional`: the limit gives full mass
  to a path that jumps at `1`, at which evaluation at `1` is not continuous.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, Theorem 2.7,
  p. 21.
-/

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Cadlag
open TauCeti.Examples.SkorokhodFiniteDimensional (unitStep not_continuousAt_unitStep)
open scoped NNReal Topology

public noncomputable section

namespace TauCeti.Examples.ProbabilityMeasureMap

/-! ### The continuity hypothesis -/

/-- The point masses at `1 / (n + 1)` converge weakly to the point mass at `0`, but almost every
point of the limit, namely `0`, is a discontinuity of the indicator function of `(0, ∞)`, and the
images of the point masses under this function do not converge to the image of the limit. -/
example :
    let h : ℝ → ℝ := (Ioi 0).indicator 1
    Tendsto (fun n : ℕ ↦ diracProba (1 / ((n : ℝ) + 1))) atTop (𝓝 (diracProba 0)) ∧
      ¬(∀ᵐ x ∂(diracProba (0 : ℝ) : Measure ℝ), ContinuousAt h x) ∧
      ¬Tendsto (fun n : ℕ ↦ (diracProba (1 / ((n : ℝ) + 1))).map h) atTop
        (𝓝 ((diracProba 0).map h)) := by
  intro h
  have hh : Measurable h := measurable_const.indicator measurableSet_Ioi
  have hpos (n : ℕ) : h (1 / ((n : ℝ) + 1)) = 1 := by
    simp only [h, indicator_of_mem (mem_Ioi.2 Nat.one_div_pos_of_nat), Pi.one_apply]
  have hzero : h 0 = 0 := indicator_of_notMem (lt_irrefl _) _
  refine ⟨(continuous_diracProba.tendsto 0).comp ?_, fun hcont ↦ ?_, fun hlim ↦ ?_⟩
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [diracProba_toMeasure, ae_dirac_eq, eventually_pure] at hcont
    -- `h` is `1` at the points `1 / (n + 1)`, which tend to `0`, and `h 0 = 0`.
    have h1 := hcont.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [Function.comp_def, hpos, hzero, tendsto_const_nhds_iff] at h1
    exact one_ne_zero h1
  · simp only [ProbabilityMeasure.map_diracProba hh, hpos, hzero, tendsto_const_nhds_iff] at hlim
    exact one_ne_zero (injective_diracProba hlim)

/-! ### Evaluation on the Skorokhod space -/

/-- Let laws `P i` on `D([0, ∞); ℝ)` converge weakly to the law of Brownian motion, the image of
Wiener measure under the inclusion of the continuous paths. Then the laws of the value at time `1`
converge weakly to the standard normal law: the limit is carried by paths continuous at `1`. -/
example {ι : Type*} {L : Filter ι} {P : ι → ProbabilityMeasure (Cadlag ℝ)}
    (hP : Tendsto P L (𝓝 (wienerMeasure.toProbabilityMeasure.map ofContinuous))) :
    Tendsto (fun i ↦ (P i).map fun x : Cadlag ℝ ↦ x 1) L
      (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  have hmeas : Measurable (ofContinuous : C(ℝ≥0, ℝ) → Cadlag ℝ) :=
    isClosedEmbedding_ofContinuous.continuous.measurable
  have hcont : ∀ᵐ x ∂(wienerMeasure.toProbabilityMeasure.map ofContinuous : Measure (Cadlag ℝ)),
      ContinuousAt (fun y : Cadlag ℝ ↦ y 1) x := by
    rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hmeas.aemeasurable
      (measurableSet_of_continuousAt _)]
    exact .of_forall fun f ↦ continuousAt_eval_iff.2 (by simpa using f.continuous.continuousAt)
  have hlim : (wienerMeasure.toProbabilityMeasure.map ofContinuous).map (fun x : Cadlag ℝ ↦ x 1) =
      (gaussianReal 0 1).toProbabilityMeasure := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
    rw [Measure.map_map (measurable_eval 1) hmeas]
    simpa [Function.comp_def] using (hasLaw_eval_wienerMeasure 1).map_eq
  simpa only [hlim] using ProbabilityMeasure.tendsto_map_of_ae_continuousAt hP
    (fun _ ↦ (measurable_eval 1).aemeasurable) hcont

/-- The point mass at `1_{[1, ∞)}` gives full mass to a discontinuity of evaluation at time `1`. -/
example : ¬∀ᵐ x ∂(diracProba (unitStep 1) : Measure (Cadlag ℝ)),
    ContinuousAt (fun y : Cadlag ℝ ↦ y 1) x := by
  rw [diracProba_toMeasure, ae_dirac_eq, eventually_pure, continuousAt_eval_iff]
  exact not_continuousAt_unitStep one_pos

end TauCeti.Examples.ProbabilityMeasureMap
