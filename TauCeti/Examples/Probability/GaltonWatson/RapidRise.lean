/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Probability.GaltonWatson.RapidRise
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.GaltonWatson.OffspringSum.Donsker
import TauCeti.Probability.GaltonWatson.Survival.Basic

/-!
# Examples: tightness of the rescaled height process of a Galton–Watson forest

Checks for `TauCeti.Probability.GaltonWatson.RapidRise`.

* The hypotheses hold for geometric offspring of parameter `½`, of mean `1` and variance `2`, with
  `B n = √n`: the walk satisfies the central limit theorem
  (`MeasureTheory.Measure.tendstoInDistribution_forestWalk_div_sqrt`), and a tree reaches generation
  `h` with probability `O(1 / h)` by Kolmogorov's estimate
  (`MeasureTheory.Measure.exists_mul_bgwLaw_real_generationSize_ne_zero_le`).
* The bound on the survival probabilities is needed. For the offspring law `δ₁` the walk is `0`, so
  that it converges with every norming, but the height of the vertex `k` is `k`, so that the
  probability that it rises by `√n` within `x n` steps has upper limit `1` for every `x > 0`. Every
  generation is reached with probability `1`.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology
open unitInterval (half)

namespace TauCeti.Examples.GaltonWatsonRapidRise

open GaltonWatsonLocalLimit

/-- For a critical offspring law other than the point mass at one, `√n` times the probability that
a tree reaches generation `⌈δ √n⌉` stays bounded. -/
theorem isBoundedUnder_sqrt_mul_bgwLaw {ν : Measure ℕ} (hcrit : ν.offspringMean = 1)
    (h1 : ν {1} ≠ 1) {δ : ℝ} (hδ : 0 < δ) :
    atTop.IsBoundedUnder (· ≤ ·) fun n : ℕ ↦
      √n * (bgwLaw ν).real {T | T.generationSize ⌈δ * (n / √n)⌉₊ ≠ 0} := by
  obtain ⟨C, -, hC⟩ := exists_mul_bgwLaw_real_generationSize_ne_zero_le hcrit h1
  refine isBoundedUnder_of ⟨C / δ, fun n ↦ ?_⟩
  set h := ⌈δ * (n / √n)⌉₊
  have h2 : δ * √n ≤ h := by
    rw [← Real.div_sqrt (x := (n : ℝ))]
    exact Nat.le_ceil _
  rw [le_div_iff₀ hδ]
  calc _ = δ * √n * (bgwLaw ν).real {T | T.generationSize h ≠ 0} := by ring
    _ ≤ h * (bgwLaw ν).real {T | T.generationSize h ≠ 0} := by gcongr
    _ ≤ C := hC h

/-- For geometric offspring of parameter `½`, the height rarely rises by `δ n / √n = δ √n` within
`x n` steps from a time at most `T n`: the hypotheses of
`TauCeti.tendsto_limsup_infinitePi_exists_add_le_forestHeight_of_tendstoInDistribution` hold with
`B n = √n`. -/
example (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦ infinitePi (fun _ : ℕ ↦ geometricMeasure half)
      {y | ∃ j k : ℕ, j ≤ T * n ∧ k ≤ x * n ∧
        (forestHeight y j : ℝ) + δ * (n / √n) ≤ forestHeight y (j + k)}) atTop) (𝓝[>] 0) (𝓝 0) := by
  have hvar : Var[fun k : ℕ ↦ (k : ℝ); geometricMeasure half] ≠ 0 := by
    rw [variance_geometricMeasure_half]
    exact two_ne_zero
  have h1 : geometricMeasure half {1} ≠ 1 :=
    (evariance_eq_zero_iff_of_offspringMean_eq_one offspringMean_geometricMeasure_half).not.1
      fun h ↦ hvar (by simp [variance, h])
  exact tendsto_limsup_infinitePi_exists_add_le_forestHeight_of_tendstoInDistribution
    tendsto_sqrt_natCast_atTop
    (by simpa only [Real.div_sqrt] using tendsto_sqrt_natCast_atTop)
    (tendstoInDistribution_forestWalk_div_sqrt offspringMean_geometricMeasure_half
      (memLp_two_of_variance_ne_zero .of_discrete hvar))
    (fun _ h ↦ isBoundedUnder_sqrt_mul_bgwLaw offspringMean_geometricMeasure_half h1 h) T hδ

/-- The survival bound is needed: for the offspring law `δ₁`, whose walk is `0`, the probability
that the height rises by `√n` within `x n` steps has upper limit `1` for every `x > 0`, so that the
conclusion of the rise theorem fails. -/
theorem limsup_infinitePi_dirac_one_exists_add_le_forestHeight_eq_one {x : ℝ} (hx : 0 < x) :
    limsup (fun n : ℕ ↦ infinitePi (fun _ : ℕ ↦ (dirac 1 : Measure ℕ)) {y | ∃ j k : ℕ,
      j ≤ (0 : ℝ) * n ∧ k ≤ x * n ∧
        (forestHeight y j : ℝ) + 1 * (n / √n) ≤ forestHeight y (j + k)}) atTop = 1 := by
  refine (limsup_congr ?_).trans (limsup_const 1)
  filter_upwards [tendsto_sqrt_natCast_atTop.eventually_ge_atTop (2 / x),
    tendsto_sqrt_natCast_atTop.eventually_ge_atTop 1] with n hn hn1
  rw [infinitePi_dirac, dirac_apply_of_mem]
  have hk : ((⌈√(n : ℝ)⌉₊ : ℕ) : ℝ) ≤ x * n := by
    have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))
    have h2 : 2 ≤ √n * x := (div_le_iff₀ hx).1 hn
    nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨0, ⌈√(n : ℝ)⌉₊, by simp, hk, ?_⟩
  rw [zero_add, Real.div_sqrt, forestHeight_zero,
    forestHeight_eq_self_iff.2 fun _ _ ↦ one_ne_zero, Nat.cast_zero, zero_add, one_mul]
  exact Nat.le_ceil √(n : ℝ)

/-- For the offspring law `δ₁` the walk is `0`. -/
example (n : ℕ) : forestWalk (fun _ ↦ 1) n = 0 := by simp [forestWalk_eq_sum]

/-- For the offspring law `δ₁`, `√n` times the survival probability is unbounded, whatever the
generations. -/
example (h : ℕ → ℕ) : ¬atTop.IsBoundedUnder (· ≤ ·) fun n : ℕ ↦
    √n * (bgwLaw (dirac 1)).real {T | T.generationSize (h n) ≠ 0} := by
  have h1 (k : ℕ) : bgwLaw (dirac 1) {T | T.generationSize k ≠ 0} = 1 := by
    rw [bgwLaw_setOf_generationSize_ne_zero]
    have : (pgf id (dirac 1 : Measure ℕ))^[k] 0 = 0 :=
      Function.iterate_fixed (by simp [pgf_dirac]) k
    simp [this]
  simp only [measureReal_def, h1, ENNReal.toReal_one, mul_one]
  exact not_isBoundedUnder_of_tendsto_atTop tendsto_sqrt_natCast_atTop

end TauCeti.Examples.GaltonWatsonRapidRise
