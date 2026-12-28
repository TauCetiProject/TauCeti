/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Cdf.KolmogorovDist
import TauCeti.Algebra.BigOperators.Ring.Int
import TauCeti.Probability.Distributions.Gaussian.SmallBall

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

/-- The sum of `n` signs has the parity of `n`, so it lies in no open interval of length `2` which
starts at an integer of this parity; here this integer is `0` or `-1`. -/
private theorem sum_range_notMem_Ioo_of_sign {x : ℕ → ℝ} {n : ℕ}
    (hx : ∀ i < n, x i = 1 ∨ x i = -1) :
    ∑ i ∈ range n, x i ∉ Set.Ioo (-(n % 2 : ℕ) : ℝ) (-(n % 2 : ℕ) + 2) := by
  obtain ⟨j, hj⟩ :=
    (range n).exists_sum_eq_card_add_two_mul_of_sign (fun i hi ↦ hx i (mem_range.mp hi))
  rw [card_range] at hj
  rw [hj]
  rintro ⟨h₁, h₂⟩
  have h₁' : -((n % 2 : ℕ) : ℤ) < n + 2 * j := by exact_mod_cast h₁
  have h₂' : (n + 2 * j : ℤ) < -((n % 2 : ℕ) : ℤ) + 2 := by exact_mod_cast h₂
  omega

/-- **An explicit lower bound for the normal approximation of sums of signs.** Let the first
`n` variables take the values `±1` almost surely. For `n ≥ 1`, the product of
`√n` and the Kolmogorov distance between the law of `(∑ i < n, X i) / √n` and `N(0, 1)` is at
least `exp (-2 / n) / √(2π)`. -/
theorem inv_sqrt_mul_exp_le_sqrt_mul_kolmogorovDist_sum [IsProbabilityMeasure P] {n : ℕ}
    (hm : ∀ i < n, AEMeasurable (X i) P) (hX : ∀ i < n, ∀ᵐ ω ∂P, X i ω = 1 ∨ X i ω = -1)
    (hn : n ≠ 0) :
    (√(2 * π))⁻¹ * Real.exp (-2 / n) ≤
      √n * kolmogorovDist (P.map fun ω ↦ (∑ i ∈ range n, X i ω) / √n) (gaussianReal 0 1) := by
  have hm' : AEMeasurable (fun ω ↦ (∑ i ∈ range n, X i ω) / √n) P :=
    (aemeasurable_fun_sum _ fun i hi ↦ hm i (mem_range.mp hi)).div_const _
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
    have hae : ∀ᵐ ω ∂P, ∀ i ∈ range n, X i ω = 1 ∨ X i ω = -1 :=
      (eventually_all_finset _).2 fun i hi ↦ hX i (mem_range.mp hi)
    filter_upwards [hae] with ω hω hmem
    exact sum_range_notMem_Ioo_of_sign (x := fun i ↦ X i ω) (n := n)
      (fun i hi ↦ hω i (mem_range.mpr hi))
      ⟨(div_lt_div_iff_of_pos_right hs).1 hmem.1, (div_lt_div_iff_of_pos_right hs).1 hmem.2⟩
  have hdist := (abs_le.1 (abs_measureReal_Ioo_sub_le_two_mul_kolmogorovDist
    (P.map fun ω ↦ (∑ i ∈ range n, X i ω) / √n) (gaussianReal 0 1) (-c / √n) ((-c + 2) / √n))).1
  rw [h₀] at hdist
  have hexp : -(2 / √n) ^ 2 / 2 = -2 / (n : ℝ) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hgauss : gaussianPDFReal 0 1 (2 / √n) * (2 / √n) ≤
      (gaussianReal 0 1).real (Set.Ioo (-c / √n) ((-c + 2) / √n)) := by
    rw [measureReal_congr Ioo_ae_eq_Icc]
    have h := ofReal_mul_le_gaussianReal_Icc 0 ((1 - c) / √n) 1 (1 / √n)
    rw [sub_zero, ← sub_div, ← add_div, show 1 - c - 1 = -c by ring,
      show 1 - c + 1 = -c + 2 by ring, ← mul_div_assoc, mul_one] at h
    refine le_trans ?_ ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply antitoneOn_gaussianPDFReal 0 1 (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr (by positivity))
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hc₁) hs.le), ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  rw [gaussianPDFReal_zero_one, ← neg_div, hexp] at hgauss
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
    exact h.trans (inv_sqrt_mul_exp_le_sqrt_mul_kolmogorovDist_sum
      (fun i _ ↦ hm i) (fun i _ ↦ hX i) hn)

end TauCeti.Probability
