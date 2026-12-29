/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.BrownianLimit
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Examples: the Brownian limit of the walk and the height process of a critical forest

* For geometric offspring of parameter `½`, of variance `2`, the walk divided by `√2 √n` and the
  height process divided by `√n` converge jointly in distribution to `B` and `√2 (B - I)`, where `I`
  is the running infimum of the Brownian motion `B`.
* The largest height among the vertices `k ≤ n`, divided by `√n`, converges in distribution to
  `2 / σ` times the maximum of `B - I`.
* At the vertex `A n`, the walk divided by `σ √n` converges in distribution to `N(0, A)`.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti unitInterval
open TauCeti.Examples.GaltonWatsonLocalLimit
open scoped Topology

namespace TauCeti.Examples.ForestBrownianLimit

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {B : Ω → C(I, ℝ)}

/-- For geometric offspring of parameter `½`, where `σ = √2`, the walk is divided by `√2 √n` and the
constant `2 / σ` in the limit of the height process divided by `√n` is `√2`. -/
example (hB : IsBrownianOnUnit B P) :
    TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℕ) ↦
        (interpolate n fun k ↦ (forestWalk x k : ℝ) / (√2 * √n),
        interpolate n fun k ↦ (forestHeight x k : ℝ) / √n)) atTop
      (fun ω ↦ (B ω, √2 • (B ω - (B ω).runningInf)))
      (fun _ ↦ infinitePi fun _ : ℕ ↦ geometricMeasure half) P := by
  simpa only [variance_geometricMeasure_half, Real.div_sqrt] using
    tendstoInDistribution_interpolate_forestWalk_prodMk_forestHeight
      offspringMean_geometricMeasure_half (by simp [variance_geometricMeasure_half]) hB

/-- The maximum of the height process over the vertices `k ≤ n`, as the norm of the path. -/
example (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν])
    (hB : IsBrownianOnUnit B P) :
    TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → ℕ) ↦ ‖interpolate n fun k ↦ (forestHeight x k : ℝ) / √n‖) atTop
      (fun ω ↦ 2 / √(Var[fun k : ℕ ↦ (k : ℝ); ν]) * ‖B ω - (B ω).runningInf‖)
      (fun _ ↦ infinitePi fun _ : ℕ ↦ ν) P := by
  have h := (tendstoInDistribution_interpolate_forestWalk_prodMk_forestHeight hcrit hvar
    hB).continuous_comp (continuous_norm.comp continuous_snd)
  simpa [Function.comp_def, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _)] using h

/-- At the vertex `A n` the walk divided by `σ √n` has the limit law `N(0, A)`. -/
example (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (A : ℕ) :
    TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℕ) ↦
        (forestWalk x (A * n) : ℝ) / (√(Var[fun k : ℕ ↦ (k : ℝ); ν]) * √n)) atTop id
      (fun _ ↦ infinitePi fun _ : ℕ ↦ ν) (gaussianReal 0 A) := by
  obtain ⟨Q, hQ⟩ := exists_isBrownianOnUnit
  have := hQ.isProbabilityMeasure
  have h := (tendstoInDistribution_interpolate_mul_forestWalk_prodMk_forestHeight hcrit hvar hQ
    A).continuous_comp ((continuous_eval_const (1 : I)).comp continuous_fst)
  refine h.congr_map (fun n ↦ (h.forall_aemeasurable n).congr (.of_forall fun x ↦ by simp))
    aemeasurable_id (.of_forall fun n ↦ by simp [Function.comp_def]) ?_
  have hlaw := (gaussianReal_const_mul (hQ.hasLaw_eval 1) (√(A : ℝ))).map_eq
  have hvarA : NNReal.mk (√(A : ℝ) ^ 2) (sq_nonneg _) = A := NNReal.eq (by simp)
  simpa [Function.comp_def, hvarA] using hlaw

end TauCeti.Examples.ForestBrownianLimit
