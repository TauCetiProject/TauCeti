/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.RandomSums.MomentBound.Unit
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.BoundedFamily
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Moments.ExpSquare
import TauCeti.Probability.RandomSums.Realization

/-!
# Exponential square integrability of unit series

If a series with independent real signs or uniform phases converges in probability, its
limit has every exponential square moment. The target need not be complete. More generally,
the same holds for any essentially bounded coefficient law with moment multipliers
`K √(2k - 1)` from the second to the even moments.

Along an almost surely converging subsequence, a fourth-moment comparison turns pathwise
boundedness into a uniform second-moment bound. The same comparison now gives uniform
integrability in `L²`, so Vitali's theorem gives convergence in `L²` along this subsequence.
The even-moment bounds apply to its increments. Every prescribed exponential square moment
is therefore finite for a sufficiently late tail, and the finite initial sum is bounded.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.4.4, pp. 36–37.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (partialSum partialSum_apply partialSum_sub_partialSum)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {μ : Measure Ω} {ν : Measure 𝕜} {a : ℕ → Ω → 𝕜} {x : ℕ → E} {S : Ω → E}

/-- A series with independent coefficients of a common essentially bounded law admitting
multipliers `K √(2k - 1)` from the second to the even moments has every exponential square
moment as soon as it converges in probability. -/
theorem integrable_exp_mul_norm_sq_of_momentBound [OpensMeasurableSpace 𝕜]
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ) (hm : MemLp (id : 𝕜 → 𝕜) ∞ ν) (K : ℝ≥0)
    (hb : ∀ k : ℕ, 1 ≤ k → TauCeti.MomentBound ν E (2 * k) 2 (K * (√(2 * k - 1)).toNNReal))
    (h : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) (δ : ℝ) :
    Integrable (fun ω ↦ Real.exp (δ * ‖S ω‖ ^ 2)) μ := by
  have := hi.isProbabilityMeasure
  obtain ⟨u, hu, hlim⟩ := h.exists_seq_tendsto_ae
  let f (n : ℕ) := partialSum (fun i ω ↦ a i ω • x i) (u n)
  have hf (n : ℕ) : MemLp (f n) ∞ μ :=
    TauCeti.Probability.memLp_partialSum fun i _ ↦
      ((ha i).memLp hm).smul (memLp_top_const (x i))
  let C := K * (√3).toNNReal
  have h4 (n : ℕ) : eLpNorm (f n) 4 μ ≤ C * eLpNorm (f n) 2 μ := by
    have heq : f n = fun ω ↦ ∑ i ∈ Finset.range (u n), a i ω • x i :=
      funext (partialSum_apply _ _)
    rw [heq]
    have hfour := hb 2 (by decide)
    norm_num at hfour
    exact hi.eLpNorm_finsetSum_smul_le_of_momentBound ha hfour x (Finset.range (u n))
  have h2 : (⨆ n, eLpNorm (f n) 2 μ) < ∞ := by
    refine iSup_eLpNorm_lt_top_of_eLpNorm_le_mul_of_ae_bounded (q := 4) (by norm_num)
      (fun n ↦ (hf n).mono_exponent le_top) h4 ?_
    filter_upwards [hlim] with ω hω
    obtain ⟨M, hM⟩ := hω.norm.bddAbove_range
    exact ⟨M, fun n ↦ hM (Set.mem_range_self n)⟩
  have hui : UniformIntegrable f 2 μ := by
    refine uniformIntegrable_of_eLpNorm_le (q := 4) (by norm_num)
      (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := C)) h2.ne) fun n ↦ ?_
    exact (h4 n).trans (mul_le_mul_right (le_iSup (fun m ↦ eLpNorm (f m) 2 μ) n) _)
  have hl := tendsto_Lp_finite_of_tendsto_ae one_le_two ENNReal.ofNat_ne_top
    hui.aestronglyMeasurable (hui.memLp_of_ae_tendsto hlim two_ne_zero) hui.unifIntegrable hlim
  refine integrable_exp_mul_norm_sq_of_tendsto_eLpNorm_sub_of_bounded
    hui.aestronglyMeasurable prob_le_one
    (fun n ↦ ⟨_, ae_le_lpNorm_exponent_top (hf n)⟩) K ?_ hl δ
  intro n k hk
  filter_upwards [eventually_ge_atTop n] with m hnm
  have heq : f m - f n = fun ω ↦ ∑ i ∈ Finset.Ico (u n) (u m), a i ω • x i :=
    funext (partialSum_sub_partialSum _ (hu.monotone hnm))
  rw [heq]
  simpa only [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal] using
    hi.eLpNorm_finsetSum_smul_le_of_momentBound ha (hb k hk) x (Finset.Ico (u n) (u m))

/-- **Exponential square integrability of unit series.** If the partial sums with independent
real signs or uniform phases converge in probability to `S`, then `exp (δ ‖S‖²)` is integrable
for every real `δ`. -/
theorem integrable_exp_mul_norm_sq_of_isUnitLaw [BorelSpace 𝕜]
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsUnitLaw)
    (h : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) (δ : ℝ) :
    Integrable (fun ω ↦ Real.exp (δ * ‖S ω‖ ^ 2)) μ := by
  have := hi.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (ha 0).isProbabilityMeasure_iff.1 inferInstance
  refine hi.integrable_exp_mul_norm_sq_of_momentBound ha hν.memLp_id_top 1 (fun k hk ↦ ?_) h δ
  have hle : (2 : ℝ) ≤ 2 * k := by
    exact le_mul_of_one_le_right zero_le_two (by exact_mod_cast hk)
  simpa only [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
    show (2 : ℝ) - 1 = 1 by norm_num, div_one, one_mul] using
    hν.momentBound_sqrt (E := E) one_lt_two hle

end ProbabilityTheory.iIndepFun
