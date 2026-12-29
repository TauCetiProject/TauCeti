/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Donsker
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Examples.Probability.Process.SkorokhodSpace.Unit.RandomWalk
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky

/-!
# Examples: Donsker's theorem for polygonal paths

Worked instances of `ProbabilityTheory.iIndepFun.tendstoInDistribution_interpolate_brownian`, and a
walk with dependent steps to which it does not apply.

* For independent Rademacher steps, the rescaled polygonal path of the walk converges in
  distribution to Brownian motion. This is deduced here from the convergence of the step paths.
* For steps of variance `0`, the limit of the centred and rescaled polygonal paths is the zero path.
* **Independence is needed.** If all steps are equal to one Rademacher variable, the path at time
  `1` is `± √n`, and the polygonal paths do not converge in distribution.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval
open TauCeti.Examples.SkorokhodUnitRandomWalk
open scoped Topology

namespace TauCeti.Examples.PolygonalDonsker

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → C(I, ℝ)}

/-- The rescaled polygonal paths of the simple symmetric random walk converge in distribution to
Brownian motion. -/
example (hB : IsBrownianOnUnit B P) :
    TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℝ) ↦ interpolate n fun j ↦
        (√n)⁻¹ * ∑ i ∈ Finset.range j, x i) atTop B
      (fun _ ↦ Measure.infinitePi fun _ ↦ rademacherMeasure) P :=
  (tendstoInDistribution_unitStepPath_rademacherMeasure hB).interpolate_of_unitStepPath

/-- If the steps have variance `0`, the centred and rescaled polygonal paths converge in
distribution to the zero path. -/
example {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ℕ → Ω' → ℝ} (hξ : iIndepFun ξ P') (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P' P')
    (hL2 : MemLp (ξ 0) 2 P') (hvar : Var[ξ 0; P'] = 0) (hB : IsBrownianOnUnit B P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ interpolate n fun j ↦
        (√n)⁻¹ * (∑ i ∈ Finset.range j, ξ i ω - j * P'[ξ 0])) atTop (fun _ ↦ 0) (fun _ ↦ P') P := by
  simpa [hvar] using hξ.tendstoInDistribution_interpolate_brownian hident hL2 hB

/-- **Independence is needed.** If every step is equal to the same Rademacher variable, the steps
are identically distributed, centred and of variance `1`, but the rescaled polygonal paths do not
converge in distribution to any random path, in particular not to Brownian motion. -/
example (Z : Ω → C(I, ℝ)) :
    ¬ TendstoInDistribution (fun (n : ℕ) (y : ℝ) ↦ interpolate n fun j ↦
        (√n)⁻¹ * ∑ _i ∈ Finset.range j, y) atTop Z (fun _ ↦ rademacherMeasure) P := by
  intro h
  -- The value at time `1` is `√n y`, which is not bounded in probability.
  obtain ⟨C, -, hC⟩ := isBoundedInProbabilityAlong_iff.1
    (h.continuous_comp (continuous_eval_const (1 : I))).isBoundedInProbabilityAlong 2⁻¹ (by simp)
  have hs : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hCn⟩ := (hC.and (hs.eventually_gt_atTop C)).exists
  have hae : ∀ᵐ y ∂rademacherMeasure, C < ‖(√(n : ℝ))⁻¹ * (n * y)‖ := by
    filter_upwards [HasLaw.id.ae_norm_eq_one_of_rademacherMeasure] with y hy
    rw [← mul_assoc, inv_mul_eq_div, Real.div_sqrt, norm_mul, ← id_eq y, hy, mul_one]
    exact hCn.trans_le (Real.le_norm_self _)
  have hone : rademacherMeasure.real {y | C < ‖(√(n : ℝ))⁻¹ * (n * y)‖} = 1 := by
    rw [measureReal_congr (eventuallyEqSet_univ.2 hae), probReal_univ]
  have hle : rademacherMeasure.real {y | C < ‖(√(n : ℝ))⁻¹ * (n * y)‖} ≤ 2⁻¹ := by
    simpa [Function.comp_def] using hn
  exact absurd (hone.symm.trans_le hle) (by norm_num)

end TauCeti.Examples.PolygonalDonsker
