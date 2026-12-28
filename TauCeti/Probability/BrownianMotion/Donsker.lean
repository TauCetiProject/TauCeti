/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.BrownianMotion.WienerMeasure
public import TauCeti.Topology.ContinuousMap.Interpolate
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Donsker
import TauCeti.Probability.Process.SkorokhodSpace.Unit.StepPath
import TauCeti.Probability.Process.SkorokhodSpace.Unit.WeakConvergence

/-!
# Donsker's theorem for polygonal paths

Let `ξ 0, ξ 1, …` be independent identically distributed square-integrable real variables with mean
`m` and variance `σ²`, and let `S j = ξ 0 + ⋯ + ξ (j - 1)`. **Donsker's theorem** says that the
random polygonal paths on `[0, 1]` through the points `(j / n, (S j - j m) / √n)`, `j ≤ n`, converge
in distribution to `σ B`, where `B` is a Brownian motion on `[0, 1]`, in the space `C([0, 1], ℝ)` of
continuous paths with the uniform topology.

The proof starts from Donsker's theorem for step paths on the half-line, in the Skorokhod space
(`ProbabilityTheory.iIndepFun.tendstoInDistribution_stepPath_brownian`). Restricted to `[0, 1]`, the
step path is at distance at most `max {|ξ j - m| : j < n} / √n` from the polygonal path. This bound
tends to `0` almost surely, because the steps have a finite second moment. So the polygonal paths
converge to `σ B` in the Skorokhod space, and therefore uniformly, since the continuous paths form a
closed subspace on which the Skorokhod topology is the uniform one.

## Main results

* `ProbabilityTheory.iIndepFun.tendstoInDistribution_interpolate_brownian`: Donsker's theorem in
  `C([0, 1], ℝ)`.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, Theorem 8.2,
  p. 90, for centred steps and `σ > 0`.
* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Theorem 5.22, p. 132,
  for centred steps of variance `1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped NNReal Topology

namespace TauCeti

/-- **Donsker's theorem** in the space of continuous paths on `[0, 1]`, for the uniform topology.
Let `ξ` be independent identically distributed square-integrable real variables. Then the polygonal
paths through the points `(j / n, (∑ i < j, ξ i - j 𝔼[ξ 0]) / √n)`, `j ≤ n`, converge in
distribution to `σ B`, where `σ²` is the variance of `ξ 0` and `B` is any Brownian motion on
`[0, 1]`, on any probability space. If `σ = 0`, the limit is the zero path. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_interpolate_brownian
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ : ℕ → Ω → ℝ} {B : Ω' → C(I, ℝ)}
    (hξ : iIndepFun ξ P) (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hL2 : MemLp (ξ 0) 2 P) (hB : IsBrownianOnUnit B P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ interpolate n fun j ↦
        (√n)⁻¹ * (∑ i ∈ Finset.range j, ξ i ω - j * P[ξ 0])) atTop
      (fun ω ↦ √(Var[ξ 0; P]) • B ω) (fun _ ↦ P) P' := by
  let w (n : ℕ) (ω : Ω) (j : ℕ) : ℝ := (√n)⁻¹ * (∑ i ∈ Finset.range j, ξ i ω - j * P[ξ 0])
  let R (ω : C(ℝ≥0, ℝ)) : C(I, ℝ) := ω.comp ⟨toNNReal, toNNReal_continuous⟩
  have hR : IsBrownianOnUnit R wienerMeasure := isBrownianOnUnit_comp_toNNReal_wienerMeasure
  have hm (i : ℕ) : AEMeasurable (ξ i) P := (hident i).aemeasurable_fst
  have hw (n : ℕ) : AEMeasurable (fun ω ↦ interpolate n (w n ω)) P :=
    ContinuousMap.aemeasurable_iff_eval.2 fun t ↦ by
      simp only [interpolate_apply, w]
      fun_prop
  -- Donsker's theorem for the step paths, restricted to `[0, 1]`.
  have hstep : TendstoInDistribution (fun (n : ℕ) ω ↦ CadlagUnit.unitStepPath n (w n ω)) atTop
      (fun ω ↦ CadlagUnit.ofContinuous (√(Var[ξ 0; P]) • R ω)) (fun _ ↦ P) wienerMeasure := by
    have h := hξ.tendstoInDistribution_stepPath_brownian hident hL2
      isPreBrownianReal_eval_wienerMeasure
      (Z := fun ω ↦ Cadlag.ofContinuous (√(Var[ξ 0; P]) • ω)) fun t ↦ .of_forall fun ω ↦ by simp
    have h1 := (h.aemeasurable_limit.cadlag_tendstoInDistribution_iff_restrictUnit.1 h) 1 one_pos
      (.of_forall fun ω ↦ (Cadlag.mem_range_ofContinuous.1 (Set.mem_range_self _)).continuousAt)
    refine h1.congr (fun n ↦ .of_forall fun ω ↦ by simp [w]) (.of_forall fun ω ↦ ?_)
    ext t
    simp [R]
  -- The largest increment tends to `0`, so the polygonal paths have the same limit.
  have hinc (n : ℕ) (ω : Ω) : ⨆ j : Fin n, |w n ω (j + 1) - w n ω j| =
      (⨆ j : Fin n, ‖ξ j ω - P[ξ 0]‖) / √n := by
    rw [div_eq_mul_inv, Real.iSup_mul_of_nonneg (by positivity)]
    congr! 2 with j
    have : w n ω (j + 1) - w n ω j = (ξ j ω - P[ξ 0]) * (√n)⁻¹ := by
      simp only [w, Finset.sum_range_succ]
      push_cast
      ring
    rw [this, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), Real.norm_eq_abs]
  have hmax : TendstoInProbability (fun _ ↦ P)
      (fun (n : ℕ) ω ↦ ⨆ j : Fin n, |w n ω (j + 1) - w n ω j|) atTop 0 := by
    simp only [hinc]
    refine tendstoInProbability_iff_tendstoInMeasure.2 (tendstoInMeasure_of_tendsto_ae (fun n ↦
      (AEMeasurable.iSup fun j ↦ by fun_prop).div_const _ |>.aestronglyMeasurable) ?_)
    exact Probability.ae_tendsto_iSup_norm_div_of_identDistrib (p := 2) (m := id)
      (fun i ↦ (hident i).sub_const _) (hL2.sub (memLp_const _))
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) (.of_forall fun n ↦ by simp)
  have hdist := CadlagUnit.tendstoInProbability_dist_unitStepPath_ofContinuous_interpolate hmax
  have hpoly := hstep.of_tendstoInProbability_dist
    (Y := fun (n : ℕ) ω ↦ CadlagUnit.ofContinuous (interpolate n (w n ω)))
    (fun n ↦ CadlagUnit.isClosedEmbedding_ofContinuous.continuous.measurable.comp_aemeasurable
      (hw n)) (by simpa only [dist_comm] using hdist)
  have hunit := CadlagUnit.isClosedEmbedding_ofContinuous.tendstoInDistribution_comp_iff.1 hpoly
  have hRB : IdentDistrib R B wienerMeasure P' := ⟨hR.aemeasurable, hB.aemeasurable, hR.map_eq hB⟩
  exact hunit.congr_map hw (hB.aemeasurable.fun_const_smul _) (.of_forall fun _ ↦ rfl)
    (hRB.comp (measurable_const_smul √(Var[ξ 0; P]))).map_eq

end TauCeti
