/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.Stable.Operations
public import TauCeti.Probability.LocalLimit.MaximalSpan.One
public import TauCeti.Probability.LocalLimit.Stable.NormalAttraction
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Fourier.AbsSin
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Int
import TauCeti.Probability.Distributions.Gaussian.CharFun

/-!
# Lattice local limit theorems with a Cauchy limit and on a coset

* The integer law with masses `1 - 2 / π` at `0` and `2 / (π (4 k² - 1))` at `k ≠ 0` has
  characteristic function `1 - |sin (t / 2)|`, by the Fourier series of `|sin (t / 2)|`. It has
  maximal span one, and `(1 - φ(t)) / |t| → 1 / 2` as `t → 0`, so its partial sums obey a local
  limit theorem at the scale `n` whose limit is the Cauchy law of scale `1 / 2`.
* The Rademacher law has maximal span `2` and characteristic function `cos t`, with
  `(1 - cos t) / t² → 1 / 2`. So the simple random walk obeys a local limit theorem at the scale
  `√n` on the integers of the parity of `n`, with the factor `1 / 2 = 1 / d` and the standard normal
  density.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Real unitInterval
open scoped NNReal Topology

namespace TauCeti.Examples.LocalLimitStable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### An integer law in the domain of attraction of the Cauchy law -/

/-- The masses `1 - 2 / π` at `0` and `2 / (π (4 k² - 1))` at `k ≠ 0`. -/
noncomputable def cauchyMass (k : ℤ) : ℝ :=
  2 / (π * (4 * (k : ℝ) ^ 2 - 1)) + if k = 0 then 1 else 0

/-- The integer law with masses `cauchyMass`. -/
noncomputable def cauchyLattice : Measure ℤ :=
  .sum fun k ↦ ENNReal.ofReal (cauchyMass k) • .dirac k

/-- The mass at `0`. -/
@[simp]
theorem cauchyMass_zero : cauchyMass 0 = 1 - 2 / π := by
  simp [cauchyMass, div_neg]
  ring

/-- The masses away from `0`. -/
theorem cauchyMass_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    cauchyMass k = 2 / (π * (4 * (k : ℝ) ^ 2 - 1)) := by
  simp [cauchyMass, hk]

/-- All masses are positive. -/
theorem cauchyMass_pos (k : ℤ) : 0 < cauchyMass k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [cauchyMass_zero, sub_pos, div_lt_one pi_pos]
    linarith [pi_gt_three]
  · have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Int.add_one_le_iff.2 (sq_pos_of_ne_zero hk)
    rw [cauchyMass_of_ne_zero hk]
    have : 0 < 4 * (k : ℝ) ^ 2 - 1 := by linarith
    positivity

/-- `2 ∑_{j ≥ 1} p j cos (j t) = 2 / π - |sin (t / 2)|`, where `p k` are the masses. -/
theorem hasSum_two_mul_cauchyMass_mul_cos (t : ℝ) :
    HasSum (fun j : ℕ ↦ 2 * cauchyMass (j + 1) * cos ((j + 1) * t)) (2 / π - |sin (t / 2)|) := by
  convert (Real.hasSum_cos_two_mul_div_four_mul_sq_sub_one (t / 2)).mul_left (4 / π) using 1
  · ext j
    rw [cauchyMass_of_ne_zero (by omega), ← div_div,
      show 2 * ((j : ℝ) + 1) * (t / 2) = (j + 1) * t by ring]
    push_cast
    ring
  · field_simp
    ring

/-- `∑ₖ p k exp (i k t) = 1 - |sin (t / 2)|`. -/
theorem hasSum_cauchyMass (t : ℝ) :
    HasSum (fun k : ℤ ↦ cauchyMass k * Complex.exp (t * k * Complex.I))
      (1 - |sin (t / 2)| : ℝ) := by
  have hneg (k : ℤ) : cauchyMass (-k) = cauchyMass k := by simp [cauchyMass]
  -- The masses at `1, 2, …` are summable, by the cosine series at `0`.
  have h0 : Summable fun j : ℕ ↦ cauchyMass (j + 1) := by
    have h := (hasSum_two_mul_cauchyMass_mul_cos 0).summable
    simp only [mul_zero, cos_zero, mul_one] at h
    exact (summable_mul_left_iff two_ne_zero).1 h
  have hs (f : ℕ → ℤ) : Summable fun j : ℕ ↦
      (cauchyMass (j + 1) : ℂ) * Complex.exp (t * f j * Complex.I) := by
    refine .of_norm_bounded h0 fun j ↦ ?_
    simp [Complex.norm_exp, abs_of_pos (cauchyMass_pos _)]
  have h1 := (hs fun j ↦ j + 1).hasSum
  have h2 := (hs fun j ↦ -(j + 1)).hasSum
  -- The terms at `j + 1` and `-(j + 1)` add up to `2 p (j + 1) cos ((j + 1) t)`.
  have hadd := (h1.add h2).unique ((Complex.hasSum_ofReal.2
    (hasSum_two_mul_cauchyMass_mul_cos t)).congr_fun fun j ↦ ?_)
  · convert! HasSum.of_add_one_of_neg_add_one
      (f := fun k : ℤ ↦ (cauchyMass k : ℂ) * Complex.exp (t * k * Complex.I)) h1
      (by simpa only [hneg] using h2) using 1
    rw [add_right_comm, hadd, cauchyMass_zero]
    push_cast
    simp
  · rw [← mul_add]
    push_cast [Complex.ofReal_cos]
    rw [Complex.cos]
    ring_nf

/-- The masses are summable. -/
theorem summable_cauchyMass : Summable cauchyMass := by
  simpa using (hasSum_cauchyMass 0).summable

/-- The integral against `cauchyLattice` of a function bounded by `1` is its sum against the
masses. -/
theorem hasSum_integral_cauchyLattice {f : ℤ → ℂ} (hf : ∀ k, ‖f k‖ ≤ 1) :
    HasSum (fun k ↦ cauchyMass k * f k) (∫ k, f k ∂cauchyLattice) := by
  have h := hasSum_integral_sum_dirac (x := id) (c := fun k ↦ ENNReal.ofReal (cauchyMass k))
    (f := f) (fun _ ↦ ENNReal.ofReal_ne_top) ?_
  · simpa [cauchyLattice, ENNReal.toReal_ofReal (cauchyMass_pos _).le] using h
  · refine summable_cauchyMass.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    rw [ENNReal.toReal_ofReal (cauchyMass_pos k).le]
    exact mul_le_of_le_one_right (cauchyMass_pos k).le (hf k)

/-- The masses add up to `1`. -/
instance : IsProbabilityMeasure cauchyLattice := by
  have h0 : ∑' k, cauchyMass k = 1 := by
    have h := (hasSum_cauchyMass 0).tsum_eq
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, zero_div, sin_zero,
      abs_zero, sub_zero] at h
    exact_mod_cast h
  constructor
  rw [cauchyLattice, Measure.sum_apply _ .univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (cauchyMass_pos k).le)
    summable_cauchyMass, h0, ENNReal.ofReal_one]

/-- The characteristic function of `cauchyLattice` is `1 - |sin (t / 2)|`. -/
theorem charFun_cauchyLattice (t : ℝ) :
    charFun (cauchyLattice.map (Int.cast : ℤ → ℝ)) t = (1 - |sin (t / 2)| : ℝ) := by
  rw [charFun_map_intCast_apply]
  refine (hasSum_integral_cauchyLattice fun k ↦ ?_).unique (hasSum_cauchyMass t)
  simp [Complex.norm_exp]

/-- `cauchyLattice` has maximal span one, since it charges `0` and `1`. -/
theorem hasMaximalSpanOne_cauchyLattice : cauchyLattice.HasMaximalSpanOne := by
  have h (k : ℤ) : cauchyLattice {k} ≠ 0 := by
    refine (lt_of_lt_of_le ?_ (Measure.le_sum _ k {k})).ne'
    simp [cauchyMass_pos]
  exact Measure.hasMaximalSpanOne_of_measure_singleton_ne_zero_of_measure_singleton_add_one_ne_zero
    (h 0) (h (0 + 1))

/-- The limit law in the next example is a Cauchy law. -/
example : stableMeasure 1 0 (1 / 2) 0 = cauchyMeasure 0 (1 / 2) :=
  stableMeasure_one_zero (1 / 2) 0

/-- **A local limit theorem with a Cauchy limit.** For independent summands of law `cauchyLattice`,
`n P(Sₙ = k)` is close to the density of the Cauchy law of scale `1 / 2` at `k / n`, uniformly in
`k`. -/
example {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlaw : HasLaw (X 0) cauchyLattice P) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |n * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal 1 0 (1 / 2) 0 (k / n)| ≤ ε := by
  have hspan : (P.map (X 0)).HasMaximalSpan 0 1 := by
    rw [hlaw.map_eq]
    exact Measure.hasMaximalSpan_one_iff.2 hasMaximalSpanOne_cauchyLattice
  have hφ (t : ℝ) : charFun (P.map fun ω ↦ (X 0 ω : ℝ)) t = (1 - |sin (t / 2)| : ℝ) := by
    rw [← charFun_cauchyLattice, ← hlaw.map_eq, AEMeasurable.map_map_of_aemeasurable
      (measurable_of_countable _).aemeasurable hlaw.aemeasurable, Function.comp_def]
  have h := localLimit_lattice_of_tendsto_one_sub_charFun_div (α := 1) (s := 1 / 2) hindep hident
    hspan (by norm_num) ?_
  · simpa using h
  -- `|sin (t / 2)| / |t| = |sinc (t / 2)| / 2 → 1 / 2`.
  have hsinc : Tendsto (fun t : ℝ ↦ |sinc (t / 2)| / 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have : Continuous fun t : ℝ ↦ |sinc (t / 2)| / 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [Real.rpow_one, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  refine ((Complex.continuous_ofReal.tendsto _).comp hsinc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [hφ, Function.comp_apply, sinc_of_ne_zero (by simpa using ht'), abs_div, abs_div t,
    Real.rpow_one, abs_two]
  have : ((|t| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.2 ht'
  push_cast
  field_simp
  ring

/-! ### Rademacher sums: a limit on a coset of `2ℤ` -/

/-- **The local limit theorem for the simple random walk.** For independent Rademacher summands,
uniformly over the integers `k` of the parity of `n`, `(√n / 2) P(Sₙ = k)` is close to the standard
normal density at `k / √n`. -/
example {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {p : I} (hp : (p : ℝ) = 1 / 2) (hlaw : HasLaw (X 0) Ber((1 : ℤ), -1, p) P) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, 2 ∣ k - n →
      |√n / 2 * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        gaussianPDFReal 0 1 (k / √n)| ≤ ε := by
  have hspan : (P.map (X 0)).HasMaximalSpan 1 2 := by
    rw [hlaw.map_eq, Measure.hasMaximalSpan_bernoulliMeasure_iff]
    norm_num [hp]
  have hφ (t : ℝ) : charFun (P.map fun ω ↦ (X 0 ω : ℝ)) t = (cos t : ℝ) := by
    have hmap : P.map (fun ω ↦ (X 0 ω : ℝ)) = Ber((1 : ℝ), -1, p) := by
      rw [← Function.comp_def (Int.cast : ℤ → ℝ), ← AEMeasurable.map_map_of_aemeasurable
        (measurable_of_countable _).aemeasurable hlaw.aemeasurable, hlaw.map_eq]
      simp [map_bernoulliMeasure]
    rw [hmap, charFun_apply_real, integral_bernoulliMeasure, hp, Complex.ofReal_cos, Complex.cos]
    simp
    ring_nf
  have hs : ((NNReal.sqrt (1 / 2) : ℝ≥0) : ℝ) ^ 2 = 1 / 2 := by simp
  have hs' : 2 * NNReal.sqrt (1 / 2) ^ 2 = 1 := by simp
  have h := localLimit_lattice_of_tendsto_one_sub_charFun_div (α := 2) (s := NNReal.sqrt (1 / 2))
    hindep hident hspan (by simp) ?_
  · simpa [stablePDFReal_def, stableMeasure_two, hs', charFunDensity_gaussianReal,
      sqrt_eq_rpow] using h
  -- `(1 - cos t) / t² = sinc (t / 2)² / 2 → 1 / 2`.
  have hsinc : Tendsto (fun t : ℝ ↦ sinc (t / 2) ^ 2 / 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have : Continuous fun t : ℝ ↦ sinc (t / 2) ^ 2 / 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [Real.rpow_two, hs]
  refine ((Complex.continuous_ofReal.tendsto _).comp hsinc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [hφ, Function.comp_apply, Real.rpow_two, sq_abs, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_div, one_sub_cos_eq_sq_div_two_mul_sinc_sq]
  congr 1
  field_simp

end TauCeti.Examples.LocalLimitStable
