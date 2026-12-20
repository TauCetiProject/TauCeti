/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Cdf.KolmogorovDist
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Analysis.Real.Pi.Wallis
import TauCeti.Probability.RandomWalk.Endpoints

/-!
# The rate `n^(-1/2)` in the central limit theorem is sharp

Let `X 0, X 1, …` be independent random signs, with the Rademacher law, and `Sₙ` the sum of the
first `n` of them. The Kolmogorov distance between the law of `Sₙ / √n` and `N(0, 1)` is at least
`exp (-2 / n) / √(2π n)`. Thus the rate `n^(-1/2)` of the Berry–Esseen theorem cannot be improved,
even for bounded summands, and no constant smaller than `1 / √(2π)` is possible in it: for random
signs the variance and the third absolute moment are both `1`.

There are two ways to see the order of the distance. The law of `S₂ₖ` has an atom of mass
`C(2k, k) / 4 ^ k` at `0`, while the normal distribution function `Φ` is continuous, so by the jump
bound the distance is at least half this mass, which is asymptotic to `1 / √(2π · 2k)`. On the other
hand `Sₙ` has the parity of `n`, so the distribution function of `Sₙ / √n` is constant on a gap of
length `2 / √n` near `0`, where `Φ` grows by about `2 / √(2π n)`. The second argument also covers
odd `n`, and it does not use independence, so the lower bounds for the distance are stated for
arbitrary variables with values `±1`.

## Main results

* `TauCeti.Probability.measureReal_rademacher_sum_eq_zero`: `P(S₂ₖ = 0) = C(2k, k) / 4 ^ k` for
  sums of independent real random signs.
* `TauCeti.Probability.tendsto_sqrt_mul_measureReal_rademacher_sum_eq_zero`:
  `√(2k) · P(S₂ₖ = 0) / 2 → 1 / √(2π)`.
* `TauCeti.Probability.inv_sqrt_mul_exp_le_sqrt_mul_kolmogorovDist_sum`: for variables with values
  `±1` and `n ≥ 1`, `√n` times the distance is at least `exp (-2 / n) / √(2π)`.
* `TauCeti.Probability.kolmogorovDist_rademacher_sum_ge`: for variables with values `±1`, the
  distance is at least `P(Sₙ = 0) / 2`, and `√n` times it is eventually at least `1 / √(2π) - ε`,
  for every `ε > 0`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press, 2019,
  remarks after Theorem 3.4.17, p. 136.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Real Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The sum of `2k` independent real random signs vanishes with probability `C(2k, k) / 4 ^ k`. -/
theorem measureReal_rademacher_sum_eq_zero (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) rademacherMeasure P) (k : ℕ) :
    P.real {ω | ∑ i ∈ range (2 * k), X i ω = 0} = k.centralBinom / 4 ^ k := by
  have hae : ∀ᵐ ω ∂P, ∀ i, (⌊X i ω⌋ : ℝ) = X i ω := ae_all_iff.2 fun i ↦
    (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hX i).map_eq).mono fun ω h ↦ by
      rcases h with h | h <;> norm_num [h]
  have hset : {ω | ∑ i ∈ range (2 * k), X i ω = 0} =ᵐ[P]
      {ω | partialSum (fun i ω ↦ ⌊X i ω⌋) (2 * k) ω = 0} := by
    refine eventuallyEqSet_iff.2 (hae.mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq, partialSum_apply, ← Int.cast_eq_zero (α := ℝ), Int.cast_sum, hω]
  rw [measureReal_congr hset, measureReal_def,
    (isSimpleRandomWalk_floor hindep hX).measure_partialSum_two_mul_eq_zero_eq_centralBinom_div]
  simp

/-- The return probability has order `k^(-1/2)`: `√(2k) · P(S₂ₖ = 0) / 2 → 1 / √(2π)` for the sums
`S₂ₖ` of `2k` independent real random signs. -/
theorem tendsto_sqrt_mul_measureReal_rademacher_sum_eq_zero (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) rademacherMeasure P) :
    Tendsto (fun k : ℕ ↦ √(2 * k) * (P.real {ω | ∑ i ∈ range (2 * k), X i ω = 0} / 2)) atTop
      (𝓝 (√(2 * π))⁻¹) := by
  have hk (k : ℕ) : √(2 * k) * (P.real {ω | ∑ i ∈ range (2 * k), X i ω = 0} / 2) =
      (√(2 * π))⁻¹ * (k.centralBinom * √(π * k) / 4 ^ k) := by
    have h : √(2 * k) * √(2 * π) = 2 * √(k * π) := by
      rw [← Real.sqrt_mul (by positivity), show (2 * k * (2 * π) : ℝ) = 2 ^ 2 * (k * π) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    rw [measureReal_rademacher_sum_eq_zero hindep hX, mul_comm π]
    field_simp
    linear_combination (k.centralBinom : ℝ) * h
  simpa only [hk, mul_one] using
    Nat.tendsto_centralBinom_mul_sqrt_pi_mul_div_four_pow.const_mul (√(2 * π))⁻¹

/-- The sum of `n` signs has the parity of `n`, so it lies in no open interval of length `2` which
starts at an integer of this parity; here this integer is `0` or `-1`. -/
private theorem sum_range_notMem_Ioo_of_sign {x : ℕ → ℝ} (hx : ∀ i, x i = 1 ∨ x i = -1) (n : ℕ) :
    ∑ i ∈ range n, x i ∉ Set.Ioo (-(n % 2 : ℕ) : ℝ) (-(n % 2 : ℕ) + 2) := by
  have hsum : ∃ j : ℤ, ∑ i ∈ range n, x i = ((n + 2 * j : ℤ) : ℝ) := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨j, hj⟩ := ih
      rw [sum_range_succ, hj]
      rcases hx n with h | h
      · exact ⟨j, by rw [h]; push_cast; ring⟩
      · exact ⟨j - 1, by rw [h]; push_cast; ring⟩
  obtain ⟨j, hj⟩ := hsum
  rw [hj]
  rintro ⟨h₁, h₂⟩
  have h₁' : -((n % 2 : ℕ) : ℤ) < n + 2 * j := by exact_mod_cast h₁
  have h₂' : (n + 2 * j : ℤ) < -((n % 2 : ℕ) : ℤ) + 2 := by exact_mod_cast h₂
  omega

/-- The standard normal law gives an interval `(a, b)` contained in `[-r, r]` at least the mass
`(b - a) exp (-r² / 2) / √(2π)`. -/
private theorem mul_exp_le_measureReal_gaussianReal_Ioo {a b r : ℝ} (ha : -r ≤ a) (hb : b ≤ r) :
    (b - a) * ((√(2 * π))⁻¹ * Real.exp (-r ^ 2 / 2)) ≤ (gaussianReal 0 1).real (Set.Ioo a b) := by
  rcases le_total b a with hab | hab
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans measureReal_nonneg
  have hint := (integrable_gaussianPDFReal 0 1).integrableOn (s := Set.Ioo a b)
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 1 x)]
  have h := setIntegral_ge_of_const_le_real (c := (√(2 * π))⁻¹ * Real.exp (-r ^ 2 / 2))
    measurableSet_Ioo (by simp) (fun x hx ↦ ?_) hint
  · rwa [Real.volume_real_Ioo_of_le hab, mul_comm] at h
  · have hxr : x ^ 2 ≤ r ^ 2 := sq_le_sq' (ha.trans hx.1.le) (hx.2.le.trans hb)
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    gcongr

/-- **An explicit lower bound for the normal approximation of sums of signs.** Let the variables
`X 0, X 1, …` take the values `±1`; no independence is needed. For every `n ≥ 1`, the product of
`√n` and the Kolmogorov distance between the law of `(∑ i < n, X i) / √n` and `N(0, 1)` is at
least `exp (-2 / n) / √(2π)`. -/
theorem inv_sqrt_mul_exp_le_sqrt_mul_kolmogorovDist_sum [IsProbabilityMeasure P]
    (hm : ∀ i, AEMeasurable (X i) P) (hX : ∀ i, ∀ᵐ ω ∂P, X i ω = 1 ∨ X i ω = -1) {n : ℕ}
    (hn : n ≠ 0) :
    (√(2 * π))⁻¹ * Real.exp (-2 / n) ≤
      √n * kolmogorovDist (P.map fun ω ↦ (∑ i ∈ range n, X i ω) / √n) (gaussianReal 0 1) := by
  have hm' : AEMeasurable (fun ω ↦ (∑ i ∈ range n, X i ω) / √n) P :=
    (aemeasurable_fun_sum _ fun i _ ↦ hm i).div_const _
  have := (Measure.isProbabilityMeasure_map_iff hm').2 ‹_›
  have hs : 0 < √(n : ℝ) := by positivity
  have hc₀ : (0 : ℝ) ≤ (n % 2 : ℕ) := Nat.cast_nonneg _
  have hc₁ : ((n % 2 : ℕ) : ℝ) ≤ 1 := mod_cast Nat.le_of_lt_succ (n.mod_lt two_pos)
  set c : ℝ := ((n % 2 : ℕ) : ℝ)
  -- The law of the normalized sum gives no mass to the gap `(-c / √n, (-c + 2) / √n)`.
  have h₀ : (P.map fun ω ↦ (∑ i ∈ range n, X i ω) / √n).real
      (Set.Ioo (-c / √n) ((-c + 2) / √n)) = 0 := by
    rw [map_measureReal_apply_of_aemeasurable hm' measurableSet_Ioo, measureReal_eq_zero_iff,
      measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_all_iff.2 hX] with ω hω hmem
    exact sum_range_notMem_Ioo_of_sign hω n
      ⟨(div_lt_div_iff_of_pos_right hs).1 hmem.1, (div_lt_div_iff_of_pos_right hs).1 hmem.2⟩
  have hgauss := mul_exp_le_measureReal_gaussianReal_Ioo (a := -c / √n) (b := (-c + 2) / √n)
    (r := 2 / √n) (by rw [← neg_div]; gcongr; linarith) (by gcongr; linarith)
  have hdist := (abs_le.1 (abs_measureReal_Ioo_sub_le_two_mul_kolmogorovDist
    (P.map fun ω ↦ (∑ i ∈ range n, X i ω) / √n) (gaussianReal 0 1) (-c / √n) ((-c + 2) / √n))).1
  rw [h₀] at hdist
  have hexp : -(2 / √n) ^ 2 / 2 = -2 / (n : ℝ) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hlen : (-c + 2) / √n - -c / √n = 2 / √n := by ring
  rw [hexp, hlen] at hgauss
  calc (√(2 * π))⁻¹ * Real.exp (-2 / n)
      = √n * (2 / √n * ((√(2 * π))⁻¹ * Real.exp (-2 / n)) / 2) := by field_simp
    _ ≤ _ := by gcongr; linarith

/-- **Sharpness of the rate `n^(-1/2)` in the central limit theorem.** Let the variables
`X 0, X 1, …` take the values `±1`, for instance independent random signs. For every `n` the
Kolmogorov distance between the law of `(∑ i < n, X i) / √n` and `N(0, 1)` is at least half the
probability that the sum vanishes, and for every `ε > 0` the product of `√n` and this distance is at
least `1 / √(2π) - ε` for all large `n`. -/
theorem kolmogorovDist_rademacher_sum_ge [IsProbabilityMeasure P]
    (hm : ∀ i, AEMeasurable (X i) P) (hX : ∀ i, ∀ᵐ ω ∂P, X i ω = 1 ∨ X i ω = -1) :
    (∀ n : ℕ, P.real {ω | ∑ i ∈ range n, X i ω = 0} / 2 ≤
      kolmogorovDist (P.map fun ω ↦ (∑ i ∈ range n, X i ω) / √n) (gaussianReal 0 1)) ∧
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (√(2 * π))⁻¹ - ε ≤
      √n * kolmogorovDist (P.map fun ω ↦ (∑ i ∈ range n, X i ω) / √n) (gaussianReal 0 1) := by
  refine ⟨fun n ↦ ?_, fun ε hε ↦ ?_⟩
  · have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have hm' : AEMeasurable (fun ω ↦ (∑ i ∈ range n, X i ω) / √n) P :=
      (aemeasurable_fun_sum _ fun i _ ↦ hm i).div_const _
    have := (Measure.isProbabilityMeasure_map_iff hm').2 ‹_›
    refine le_trans ?_ (measureReal_singleton_div_two_le_kolmogorovDist _ _
      (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).continuousAt (x := 0))
    rw [map_measureReal_apply_of_aemeasurable hm' (measurableSet_singleton 0)]
    refine div_le_div_of_nonneg_right (measureReal_mono fun ω hω ↦ ?_) zero_le_two
    rw [Set.mem_ofPred_eq] at hω
    simp [hω]
  · have hlim : Tendsto (fun n : ℕ ↦ (√(2 * π))⁻¹ * Real.exp (-2 / n)) atTop
        (𝓝 (√(2 * π))⁻¹) := by
      simpa using ((Real.continuous_exp.tendsto 0).comp
        (tendsto_const_div_atTop_nhds_zero_nat (-2 : ℝ))).const_mul (√(2 * π))⁻¹
    filter_upwards [hlim.eventually_const_le (sub_lt_self _ hε), eventually_ne_atTop 0] with n h hn
    exact h.trans (inv_sqrt_mul_exp_le_sqrt_mul_kolmogorovDist_sum hm hX hn)

end TauCeti.Probability
