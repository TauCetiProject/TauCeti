/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import TauCeti.Probability.BrownianMotion.WienerMeasure
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Topology.ContinuousMap.RunningInf
import TauCeti.Combinatorics.Tree.Plane.Interpolated.Forest
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.GaltonWatson.MaximalDiscrepancy
import TauCeti.Probability.GaltonWatson.OffspringSum.Donsker
import TauCeti.Probability.GaltonWatson.Regeneration

/-!
# The Brownian limit of the walk and the height process of a critical forest

Let `ν` be an offspring law on `ℕ` of mean `1` and variance `σ² ∈ (0, ∞)`, and let `x 0, x 1, …` be
independent offspring numbers of law `ν`. They code a forest of independent Bienaymé–Galton–Watson
trees. Let `S = TauCeti.forestWalk x` be its walk, with steps `x k - 1`, and let
`H = TauCeti.forestHeight x` be its height process, so that `H k` is the height of the vertex `k`.
This file proves that the two processes, linearly interpolated, have a joint limit in distribution,
uniformly on compact time intervals:

  `(S (n t) / (σ √n), H (n t) / √n) → (B t, (2 / σ) (B t - inf_{s ≤ t} B s))`,

where `B` is a Brownian motion. So the height process converges to a multiple of Brownian motion
reflected above its running infimum, and the limit of the walk determines the limit of the height
process.

The limit of the walk is Donsker's theorem. The running infimum depends continuously on the path,
so the walk above its running minimum converges jointly with the walk, and the height process
is uniformly close, up to `o(√n)` in probability, to `2 / σ²` times the walk above its running
minimum
(`MeasureTheory.Measure.tendsto_infinitePi_exists_lt_abs_forestHeight_sub_two_div_variance`).

## Main results

* `MeasureTheory.Measure.tendstoInDistribution_interpolate_forestWalk_prodMk_forestHeight`: the
  joint limit on the time interval `[0, 1]`.
* `MeasureTheory.Measure.tendstoInDistribution_interpolate_mul_forestWalk_prodMk_forestHeight`: the
  joint limit on the time interval `[0, A]`, for every natural number `A`.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), Theorem 1.8, p. 254,
  for the height process.
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281 (2002), Corollary 2.5.1, for the joint limit of the walk, the height process and
  the contour process, in the Skorokhod space and also for offspring laws of infinite variance.
-/

public section

open Filter ProbabilityTheory TauCeti unitInterval
open scoped Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Ω → C(I, ℝ)}

/-- **The Brownian limit of the walk and the height process of a critical forest.** Let `ν` be an
offspring law of mean `1` and variance `σ² ∈ (0, ∞)`. For independent offspring numbers of law `ν`,
divide the walk `S` of the forest by `σ √n` and its height process `H` by `√n`, and interpolate both
linearly on `[0, 1]` at speed `n`. They converge jointly in distribution, for the uniform norm, to a
Brownian motion `B` and to `(2 / σ) (B - I)`, where `I t = inf_{s ≤ t} B s`. A variance that is
infinite is `0` by convention, so `hvar` contains the finiteness. -/
theorem tendstoInDistribution_interpolate_forestWalk_prodMk_forestHeight [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν])
    (hB : IsBrownianOnUnit B P) :
    TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℕ) ↦
        (interpolate n fun k ↦
          (forestWalk x k : ℝ) / (√(Var[fun k : ℕ ↦ (k : ℝ); ν]) * √n),
        interpolate n fun k ↦ (forestHeight x k : ℝ) / √n)) atTop
      (fun ω ↦ (B ω, (2 / √(Var[fun k : ℕ ↦ (k : ℝ); ν])) • (B ω - (B ω).runningInf)))
      (fun _ ↦ infinitePi fun _ : ℕ ↦ ν) P := by
  have hW := tendstoInDistribution_interpolate_forestWalk hcrit hvar hB
  have hdisc {δ : ℝ} (hδ : 0 < δ) :=
    tendsto_infinitePi_exists_lt_abs_forestHeight_sub_two_div_variance hcrit hvar 1 hδ
  set v := Var[fun k : ℕ ↦ (k : ℝ); ν]
  -- The walk and its height above its running infimum converge by continuous mapping.
  have hpair := hW.continuous_comp (g := fun f ↦ (f, (2 / √v) • (f - f.runningInf))) (by fun_prop)
  refine hpair.of_tendstoInProbability_dist (fun n ↦ (hW.forall_aemeasurable n).prodMk
    (ContinuousMap.measurable_iff_eval.2 fun t ↦ ?_).aemeasurable) ?_
  · have hH (k : ℕ) : Measurable fun x : ℕ → ℕ ↦ (forestHeight x k : ℝ) :=
      measurable_from_nat.comp ((measurable_pi_apply k).comp measurable_forestHeight)
    simp only [interpolate_apply]
    fun_prop
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  have hv : √v ^ 2 = v := Real.sq_sqrt hvar.le
  -- For large `n`, a distance of at least `ε` needs a discrepancy above `(ε / 2) √n` at a vertex.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hdisc (half_pos hε)) (.of_forall fun _ ↦ zero_le) ?_
  have hsmall : Tendsto (fun n : ℕ ↦ 2 / (v * √(n : ℝ))) atTop (𝓝 0) :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hvar).const_div_atTop 2
  filter_upwards [hsmall.eventually_lt_const (half_pos hε), eventually_gt_atTop 0] with n hn hn0
  refine measure_mono fun x hx ↦ ?_
  by_contra hcon
  have h := dist_interpolate_forestHeight_le (Real.sqrt_nonneg v) hn0 (x := x) (M := ε / 2)
    fun k hk ↦ by
      rw [hv]
      exact not_lt.1 fun hlt ↦ hcon ⟨k, by simpa using hk, hlt⟩
  rw [hv] at h
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_dist, Prod.dist_eq, dist_self,
    dist_nonneg, sup_of_le_right, Function.comp_apply] at hx
  linarith

/-- **The Brownian limit of the walk and the height process of a critical forest on `[0, A]`.** In
the setting of
`MeasureTheory.Measure.tendstoInDistribution_interpolate_forestWalk_prodMk_forestHeight`, the walk
divided by `σ √n` and the height process divided by `√n`, over the vertices `k ≤ A n`, converge
jointly in distribution. The paths are parametrized by `[0, 1]`, so that `t` stands for the time
`A t`: they are interpolated at speed `A n`, and the limit is `√A` times the one on `[0, 1]`, as
`√A B` has the law of a Brownian motion run up to time `A`. -/
theorem tendstoInDistribution_interpolate_mul_forestWalk_prodMk_forestHeight
    [IsProbabilityMeasure ν] (hcrit : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (hB : IsBrownianOnUnit B P) (A : ℕ) :
    TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℕ) ↦
        (interpolate (A * n) fun k ↦
          (forestWalk x k : ℝ) / (√(Var[fun k : ℕ ↦ (k : ℝ); ν]) * √n),
        interpolate (A * n) fun k ↦ (forestHeight x k : ℝ) / √n)) atTop
      (fun ω ↦ √A • (B ω, (2 / √(Var[fun k : ℕ ↦ (k : ℝ); ν])) • (B ω - (B ω).runningInf)))
      (fun _ ↦ infinitePi fun _ : ℕ ↦ ν) P := by
  rcases A.eq_zero_or_pos with rfl | hA
  · -- Both sides are `0`.
    simp [ContinuousMap.const_zero, forestHeight_def]
  -- This is the limit on `[0, 1]` along the speeds `A n`, multiplied by `√A`.
  have h := ((tendstoInDistribution_interpolate_forestWalk_prodMk_forestHeight hcrit hvar
    hB).comp_tendsto (tendsto_id.const_mul_atTop' hA)).continuous_comp
      (continuous_const_smul (√(A : ℝ)))
  have hA' : √(A : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hA)).ne'
  have hinterp (n : ℕ) (f : ℕ → ℝ) (c : ℝ) : √(A : ℝ) • interpolate (A * n) (fun k ↦
      f k / (c * √((A * n : ℕ) : ℝ))) = interpolate (A * n) fun k ↦ f k / (c * √n) := by
    ext t
    simp only [_root_.smul_apply, interpolate_apply, smul_eq_mul, Finset.mul_sum, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg A)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp
  refine h.congr (fun n ↦ .of_forall fun x ↦ Prod.ext (hinterp n _ _) ?_) .rfl
  simpa using hinterp n (fun k ↦ forestHeight x k) 1

end MeasureTheory.Measure
