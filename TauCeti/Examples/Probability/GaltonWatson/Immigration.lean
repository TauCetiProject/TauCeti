/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Immigration

/-!
# Examples: Galton–Watson processes with immigration

Worked values for the Galton–Watson process with immigration of
`MeasureTheory.Measure.IsGaltonWatsonImmigration`.

* Doubling with one immigrant, `ν = δ₂` and `ρ = δ₁`: generation `n` has `2 ^ n - 1`
  individuals almost surely, its mean is `2 ^ n - 1`, and `Z n / 2 ^ n → 1` almost surely.
* Binary splitting with one immigrant, `ν = ½ δ₀ + ½ δ₂` and `ρ = δ₁`: from one individual the
  next generation has `1` or `3` individuals, with probability `½` each. A kernel in which the
  immigrant arrived before reproduction would instead let two individuals reproduce, giving
  `0`, `2` or `4` individuals with probabilities `¼`, `½` and `¼`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Section 12.1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace TauCeti.Examples.GaltonWatsonImmigration

/-! ### Doubling with one immigrant per generation -/

section Doubling

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- With two children per individual and one immigrant per generation, generation `n` has
`2 ^ n - 1` individuals almost surely. -/
theorem ae_eq_two_pow_sub_one
    (h : Measure.IsGaltonWatsonImmigration (Measure.dirac 2) (Measure.dirac 1) Z μ) :
    ∀ᵐ ω ∂μ, ∀ n, Z n ω = 2 ^ n - 1 := by
  filter_upwards [h.ae_eq_of_dirac] with ω hω n
  rw [hω, one_mul, Nat.geomSum_eq le_rfl, Nat.div_one]

-- The mean of generation `n` is `2 ^ n - 1`, as given by the mean formula.
example (h : Measure.IsGaltonWatsonImmigration (Measure.dirac 2) (Measure.dirac 1) Z μ) (n : ℕ) :
    ∫ ω, (Z n ω : ℝ) ∂μ = 2 ^ n - 1 := by
  rw [h.integral_eq (integrable_dirac eNorm_lt_top) n]
  simp only [integral_dirac, Nat.cast_one, Nat.cast_ofNat, one_mul]
  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  norm_num

-- Normalized by `2 ^ n`, the process converges to `1` almost surely.
example (h : Measure.IsGaltonWatsonImmigration (Measure.dirac 2) (Measure.dirac 1) Z μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (Z n ω : ℝ) / 2 ^ n) atTop (𝓝 1) := by
  filter_upwards [ae_eq_two_pow_sub_one h] with ω hω
  have hlim : Tendsto (fun n : ℕ => 1 - ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  rw [sub_zero] at hlim
  refine hlim.congr fun n => ?_
  rw [hω, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_div,
    div_self (by positivity), one_div]

end Doubling

/-! ### Binary splitting with one immigrant per generation -/

-- From one individual, binary splitting followed by one immigrant gives `1` or `3` individuals
-- with probability `½` each.
example : (((2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2 :
    Measure ℕ).immigrationKernel (Measure.dirac 1)) 1 =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 3 := by
  rw [Measure.immigrationKernel_dirac_apply, Measure.gwKernel_one,
    Measure.map_add _ _ (by fun_prop), Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' (by fun_prop), Measure.map_dirac' (by fun_prop)]
  all_goals fun_prop

end TauCeti.Examples.GaltonWatsonImmigration
