/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
public import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Stable
public import TauCeti.Probability.GaltonWatson.LocalLimit.ManyAncestors

/-!
# Examples: the total progeny of many ancestors

Worked cases of the local limit theorems for the total number of vertices `|F_r|` of `r` independent
Bienaymé–Galton–Watson trees as `r → ∞`, uniformly in the number of vertices.

* Geometric offspring of parameter `½`, of variance `2` and span `1`: the total progeny of the
  process started from `r` individuals, divided by `r²`, is locally close to the Lévy law of
  scale `½`.
* Offspring law `½ δ₀ + ½ δ₂`, of span `2`: the limit fails without the condition that `n` and `r`
  have the same parity.
* Offspring law with generating function `w + (1 - w) ^ α / α`, for `1 < α < 2`, of infinite
  variance: `|F_r|` is of the order of `r ^ α`.
-/

public section

open MeasureTheory Measure ProbabilityTheory Filter Asymptotics TauCeti TauCeti.Probability
open unitInterval (half)
open scoped Topology

namespace TauCeti.Examples.GaltonWatsonLocalLimitManyAncestors

open GaltonWatsonLocalLimit

/-! ### Geometric offspring -/

/-- For geometric offspring of parameter `½`, of variance `2`, the total progeny `T` of the
Galton–Watson process started from `r` individuals satisfies `r² P_r(T = n) - ℓ(n / r²) → 0`
uniformly in `n`, where `ℓ` is the density of the Lévy law of scale `½`. -/
example : ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ n : ℕ,
    |r ^ 2 * (markovChainLaw (dirac r) (geometricMeasure half).gwKernel).real
        {x | totalProgeny x = n} - levyPDFReal 0 2⁻¹ (n / r ^ 2)| ≤ ε := by
  intro ε hε
  have hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (geometricMeasure half) :=
    memLp_two_of_variance_ne_zero .of_discrete (by simp [variance_geometricMeasure_half])
  filter_upwards [localLimit_bgwForestLaw_sum_vertexCount_levyPDFReal _
    offspringMean_geometricMeasure_half hν ε hε] with r hr n
  have h := hr n (by rw [offspringSpan_geometricMeasure_half]; exact Nat.modEq_one)
  rwa [offspringSpan_geometricMeasure_half, variance_geometricMeasure_half, Nat.cast_one, div_one,
    measureReal_def, ← markovChainLaw_gwKernel_totalProgeny_eq_bgwForestLaw, ← measureReal_def] at h

/-! ### Binary offspring -/

open GaltonWatsonConditionedTree (binary offspringSpan_binary)

/-- The congruence is needed: for the offspring law `½ δ₀ + ½ δ₂`, `r` trees never have `r² + 1`
vertices in total, while the density at `(r² + 1) / r² ∈ [1, 2]` is bounded away from `0`. -/
example : ¬ ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ n : ℕ,
    |r ^ 2 / 2 * (bgwForestLaw binary r).real {F | ∑ i, (F i).vertexCount = n} -
      levyPDFReal 0 1 (n / r ^ 2)| ≤ ε := by
  intro H
  have hzero (r : ℕ) :
      (bgwForestLaw binary r).real {F | ∑ i, (F i).vertexCount = (r ^ 2 + 1 : ℕ)} = 0 := by
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
    refine .inl (by_contra fun h ↦ ?_)
    have hmod := modEq_offspringSpan_of_bgwForestLaw_sum_vertexCount_ne_zero h
    rw [offspringSpan_binary, ← Int.natCast_modEq_iff, Int.modEq_iff_dvd] at hmod
    have := Int.even_mul_succ_self (r : ℤ)
    push_cast at hmod
    grind
  -- On `[1, 2]` the density is bounded below by a positive constant `c`.
  set c : ℝ := √(1 / (2 * Real.pi)) * 2 ^ (-(3 / 2) : ℝ) * Real.exp (-1 / (2 * 1))
  have hc : 0 < c := by positivity
  have hlow (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 2) : c ≤ levyPDFReal 0 1 x := by
    have hrpow : (2 : ℝ) ^ (-(3 / 2) : ℝ) ≤ x ^ (-(3 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by norm_num)
    have hexp : -1 / (2 * 1) ≤ -1 / (2 * x) := by
      rw [neg_div, neg_div]
      gcongr
    rw [levyPDFReal_of_lt (one_pos.trans_le h1), sub_zero]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow (by positivity)) (Real.exp_le_exp.2 hexp)
      (by positivity) (by positivity)
  obtain ⟨r, hr, hr0⟩ := ((H _ (half_pos hc)).and (eventually_gt_atTop 0)).exists
  have h := hr (r ^ 2 + 1)
  rw [hzero, mul_zero, zero_sub, abs_neg] at h
  have hr1 : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hr0)
  have hlow' := hlow (((r ^ 2 + 1 : ℕ) : ℝ) / r ^ 2)
    (by rw [le_div_iff₀ (by positivity)]; push_cast; linarith)
    (by rw [div_le_iff₀ (by positivity)]; push_cast; linarith)
  linarith [(le_abs_self _).trans h]

/-! ### Offspring laws of infinite variance -/

open GaltonWatsonLocalLimitStable

/-- For the offspring law with generating function `w + (1 - w) ^ α / α`, `1 < α < 2`, uniformly in
`n`, `r ^ α P(|F_r| = n) - h(n / r ^ α) → 0` as `r → ∞`, where
`h(t) = t ^ (-(1 + 1 / α)) p(-t ^ (-1 / α))` and `p = stableDensity α (1 / α)`. -/
example {α : ℝ} (hα : α ∈ Set.Ioo 1 2) :
    ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ n : ℕ,
      |(r : ℝ) ^ α * (bgwForestLaw (stableOffspring α) r).real {F | ∑ i, (F i).vertexCount = n} -
        (n / (r : ℝ) ^ α) ^ (-(1 + α⁻¹)) *
          stableDensity α (1 / α) (-(n / (r : ℝ) ^ α) ^ (-α⁻¹))| ≤ ε := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hν : (fun w : ℂ ↦ ∫ k, w ^ k ∂stableOffspring α - w - (1 / α : ℝ) * (1 - w) ^ (α : ℂ))
      =o[𝓝[Metric.sphere 0 1] 1] fun w ↦ ‖1 - w‖ ^ α := by
    refine (isLittleO_zero _ _).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [integral_pow_stableOffspring ⟨hα.1, hα.2.le⟩ (mem_sphere_zero_iff_norm.1 hw).le]
    ring
  simpa [offspringSpan_stableOffspring hα, Nat.modEq_one] using
    localLimit_bgwForestLaw_sum_vertexCount_atTop_of_isLittleO hα.1 (by positivity) hν

end TauCeti.Examples.GaltonWatsonLocalLimitManyAncestors
