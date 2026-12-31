/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Probability.GaltonWatson.RapidRise
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.GaltonWatson.HeightMaximum
import TauCeti.Probability.GaltonWatson.Survival.Basic
import TauCeti.Probability.Independence.IdenticallyDistributed

/-!
# Examples: tightness of the rescaled height process of a Galton–Watson forest

Checks for `TauCeti.Probability.GaltonWatson.RapidRise`.

* The hypotheses hold for geometric offspring of parameter `½`, of mean `1` and variance `2`, with
  `B n = √n`: the walk satisfies the central limit theorem, and a tree reaches generation `h` with
  probability `O(1 / h)` by Kolmogorov's estimate.
* The bound on the survival probabilities is needed. For the offspring law `δ₁` the walk is `0`, so
  that it converges with every norming, but the height of the vertex `k` is `k`, which rises by
  `√n` within `x n` steps for every `x > 0` and large `n`. Every generation is reached with
  probability `1`.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology
open unitInterval (half)

namespace TauCeti.Examples.GaltonWatsonRapidRise

open GaltonWatsonLocalLimit

theorem tendsto_sqrt_natCast : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- For a critical offspring law of positive finite variance, `√n` times the probability that a tree
reaches generation `δ √n` stays bounded. -/
theorem isBoundedUnder_sqrt_mul_bgwLaw {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) {δ : ℝ} (hδ : 0 < δ) :
    atTop.IsBoundedUnder (· ≤ ·) fun n : ℕ ↦
      √n * (bgwLaw ν).real {T | T.generationSize ⌈δ * (n / √n)⌉₊ ≠ 0} := by
  have heVar : eVar[(fun k : ℕ ↦ (k : ℝ)); ν] ≠ 0 := by
    rw [← (memLp_two_of_variance_ne_zero .of_discrete hvar.ne').ofReal_variance_eq]
    exact (ENNReal.ofReal_pos.2 hvar).ne'
  obtain ⟨C, hC⟩ := ((ENNReal.tendsto_toReal (ENNReal.div_ne_top ENNReal.ofNat_ne_top heVar)).comp
    (tendsto_natCast_mul_one_sub_iterate_pgf_zero hcrit)).bddAbove_range
  refine isBoundedUnder_of ⟨C / δ, fun n ↦ ?_⟩
  set h := ⌈δ * (n / √n)⌉₊
  have h1 : h * (bgwLaw ν).real {T | T.generationSize h ≠ 0} ≤ C := by
    have := hC (Set.mem_range_self h)
    rwa [Function.comp_apply, ← bgwLaw_setOf_generationSize_ne_zero, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ← measureReal_def] at this
  have h2 : δ * √n ≤ h := by
    rw [← Real.div_sqrt (x := (n : ℝ))]
    exact Nat.le_ceil _
  rw [le_div_iff₀ hδ]
  calc _ = δ * √n * (bgwLaw ν).real {T | T.generationSize h ≠ 0} := by ring
    _ ≤ h * (bgwLaw ν).real {T | T.generationSize h ≠ 0} := by gcongr
    _ ≤ C := h1

/-- The central limit theorem for the walk of a forest with critical offspring law. -/
theorem tendstoInDistribution_forestWalk_div_sqrt {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) :
    TendstoInDistribution (fun (n : ℕ) (y : ℕ → ℕ) ↦ (forestWalk y n : ℝ) / √n) atTop id
      (fun _ ↦ infinitePi fun _ : ℕ ↦ ν)
      (gaussianReal 0 Var[fun y : ℕ → ℕ ↦ (y 0 : ℝ); infinitePi fun _ : ℕ ↦ ν].toNNReal) := by
  have hf : Measurable fun k : ℕ ↦ (k : ℝ) := .of_discrete
  have heval := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0
  have hiid := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp hf
  have hL2 : MemLp (fun y : ℕ → ℕ ↦ (y 0 : ℝ)) 2 (infinitePi fun _ : ℕ ↦ ν) :=
    (memLp_two_of_variance_ne_zero hf.aestronglyMeasurable hvar.ne').comp_measurePreserving heval
  have hmean : ∫ y : ℕ → ℕ, (y 0 : ℝ) ∂infinitePi (fun _ : ℕ ↦ ν) = 1 := by
    have h := integral_map (μ := infinitePi fun _ : ℕ ↦ ν) (f := fun k : ℕ ↦ (k : ℝ))
      heval.measurable.aemeasurable hf.aestronglyMeasurable
    rw [heval.map_eq] at h
    refine h.symm.trans ?_
    rw [integral_natCast_eq_toReal_lintegral, ← offspringMean_def, hcrit, ENNReal.toReal_one]
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (Y := id) ⟨aemeasurable_id, map_id⟩
    hL2 hiid.iIndepFun fun i ↦ hiid.identDistrib i 0
  convert h using 3 with n y
  · simp only [Function.comp_apply, hmean, forestWalk_eq_sum]
    push_cast
    rw [Finset.sum_sub_distrib]
    simp [div_eq_inv_mul]
  · rfl

/-- The hypotheses hold for geometric offspring of parameter `½` with `B n = √n`. -/
example (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦ infinitePi (fun _ : ℕ ↦ geometricMeasure half)
      {y | ∃ j k : ℕ, j ≤ T * n ∧ k ≤ x * n ∧
        (forestHeight y j : ℝ) + δ * (n / √n) ≤ forestHeight y (j + k)}) atTop) (𝓝[>] 0) (𝓝 0) := by
  have hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); geometricMeasure half] := by
    rw [variance_geometricMeasure_half]
    exact two_pos
  exact tendsto_limsup_infinitePi_exists_add_le_forestHeight_of_tendstoInDistribution
    tendsto_sqrt_natCast
    (by simpa only [Real.div_sqrt] using tendsto_sqrt_natCast)
    (tendstoInDistribution_forestWalk_div_sqrt offspringMean_geometricMeasure_half hvar)
    (fun _ h ↦ isBoundedUnder_sqrt_mul_bgwLaw offspringMean_geometricMeasure_half hvar h) T hδ

/-- The survival bound is needed: for the offspring law `δ₁`, whose walk is `0`, the height rises by
`√n` within `x n` steps with probability `1` for every `x > 0` and large `n`. -/
theorem limsup_infinitePi_dirac_one_eq_one {x : ℝ} (hx : 0 < x) :
    limsup (fun n : ℕ ↦ infinitePi (fun _ : ℕ ↦ (dirac 1 : Measure ℕ)) {y | ∃ j k : ℕ,
      j ≤ (0 : ℝ) * n ∧ k ≤ x * n ∧
        (forestHeight y j : ℝ) + 1 * (n / √n) ≤ forestHeight y (j + k)}) atTop = 1 := by
  refine (limsup_congr ?_).trans (limsup_const 1)
  filter_upwards [tendsto_sqrt_natCast.eventually_ge_atTop (2 / x),
    tendsto_sqrt_natCast.eventually_ge_atTop 1] with n hn hn1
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
  exact not_isBoundedUnder_of_tendsto_atTop tendsto_sqrt_natCast

end TauCeti.Examples.GaltonWatsonRapidRise
