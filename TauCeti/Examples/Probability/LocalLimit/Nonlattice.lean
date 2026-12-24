/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Nonlattice
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# The nonlattice hypothesis of Stone's local limit theorem is needed

For centred integer-valued summands of finite nonzero variance, such as Rademacher variables, the
conclusion of `TauCeti.Probability.localLimit_nonlattice` fails: the interval `[1/4, 3/4]` contains
no integer, so the sums never fall in it, whereas the normal density at `1 / (4 √n)` stays away
from `0`.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Set
open scoped Topology

namespace TauCeti.Examples.LocalLimitNonlattice

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For centred integer-valued summands with nonzero variance, the probabilities
`√n · P(Sₙ ∈ [x, x + h])` are not uniformly approximated by the normal density, already for
`h ∈ [0, 1/2]`. -/
example (X : ℕ → Ω → ℤ) (hmean : P[fun ω ↦ (X 0 ω : ℝ)] = 0)
    (hvar : Var[fun ω ↦ (X 0 ω : ℝ); P] ≠ 0) :
    ¬ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 (1 / 2 : ℝ),
      |√(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc x (x + h)} -
        h * gaussianPDFReal 0 (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal
          ((x - n * P[fun ω ↦ (X 0 ω : ℝ)]) / √(n : ℝ))| ≤ ε := by
  intro hlim
  set v := (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal
  have hv : v ≠ 0 := by
    simpa [v] using (variance_nonneg _ _).lt_of_ne' hvar
  have hg₀ : 0 < gaussianPDFReal 0 v 0 := gaussianPDFReal_pos 0 v 0 hv
  -- The sums are integers, so they never fall in `[1/4, 3/4]`.
  have hempty (n : ℕ) :
      {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc (1 / 4 : ℝ) (1 / 4 + 1 / 2)} = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
    obtain ⟨h₁, h₂⟩ := hω
    rw [← Int.cast_sum] at h₁ h₂
    have h₃ : 0 < ∑ i ∈ Finset.range n, X i ω := by
      exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 4).trans_le h₁
    have h₄ : ∑ i ∈ Finset.range n, X i ω < 1 := by
      exact_mod_cast h₂.trans_lt (by norm_num : (1 / 4 + 1 / 2 : ℝ) < 1)
    lia
  -- The normal term tends to half the normal density at `0`.
  have hdens : Tendsto (fun n : ℕ ↦ 1 / 2 * gaussianPDFReal 0 v (1 / 4 / √(n : ℝ))) atTop
      (𝓝 (1 / 2 * gaussianPDFReal 0 v 0)) :=
    (((contDiff_gaussianPDFReal 0 v (n := 0)).continuous.tendsto 0).comp
      (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))).const_mul _
  have hle : ∀ᶠ n : ℕ in atTop,
      1 / 2 * gaussianPDFReal 0 v (1 / 4 / √(n : ℝ)) ≤ 1 / 4 * gaussianPDFReal 0 v 0 := by
    filter_upwards [hlim _ (by positivity : 0 < 1 / 4 * gaussianPDFReal 0 v 0)] with n hn
    have h := hn (1 / 4) (1 / 2) ⟨by norm_num, le_rfl⟩
    rw [hempty, hmean, measureReal_empty, mul_zero, mul_zero, sub_zero, zero_sub, abs_neg] at h
    exact (le_abs_self _).trans h
  linarith [le_of_tendsto hdens hle]

end TauCeti.Examples.LocalLimitNonlattice
