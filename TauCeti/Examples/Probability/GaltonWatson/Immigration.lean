/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.GaltonWatson.Immigration
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.GaltonWatson.Seneta
import TauCeti.Topology.UnitInterval.Half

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
* Heavy-tailed immigration, `ρ {2 ^ 2 ^ j} = 2 ^ (-j)` for `j ≥ 1`: the logarithmic moment is
  infinite, so by Seneta's theorem the population exceeds every exponential bound infinitely often,
  whatever the offspring law.
* One child each and one immigrant, `ν = ρ = δ₁`: the offspring mean is `1` and the logarithmic
  moment of the immigration is `0`, but `Z n = n` does not converge. Seneta's theorem needs an
  offspring mean above `1`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Sections 12.1 and 12.2.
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

/-! ### Heavy-tailed immigration -/

section HeavyTailed

/-- The immigration law with mass `2 ^ (-j)` at `2 ^ 2 ^ j` for `j ≥ 1`: the image of the geometric
law of parameter `½` under `k ↦ 2 ^ 2 ^ (k + 1)`. Its logarithmic moment is infinite. -/
noncomputable def heavyTailedImmigration : Measure ℕ :=
  (geometricMeasure unitInterval.half).map fun k => 2 ^ 2 ^ (k + 1)

instance : IsProbabilityMeasure heavyTailedImmigration :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance

/-- The mass of `heavyTailedImmigration` at `2 ^ 2 ^ j` is `2 ^ (-j)`, for `j ≥ 1`. -/
theorem heavyTailedImmigration_apply_singleton {j : ℕ} (hj : j ≠ 0) :
    heavyTailedImmigration {2 ^ 2 ^ j} = 2⁻¹ ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have hpre : (fun i : ℕ => 2 ^ 2 ^ (i + 1)) ⁻¹' {2 ^ 2 ^ (k + 1)} = {k} := by
    ext i
    simp
  rw [heavyTailedImmigration, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _), hpre, Probability.geometricMeasure_half_singleton]

/-- The logarithmic moment of `heavyTailedImmigration` is infinite: every `j ≥ 1` contributes
`2 ^ (-j) * log (2 ^ 2 ^ j) = log 2` to it. -/
theorem not_integrable_log_heavyTailedImmigration :
    ¬ Integrable (fun k : ℕ => Real.log k) heavyTailedImmigration := by
  rw [heavyTailedImmigration, integrable_map_measure
    (measurable_of_countable _).aestronglyMeasurable (measurable_of_countable _).aemeasurable,
    integrable_geometricMeasure_iff unitInterval.half_ne_zero]
  have hterm (n : ℕ) : (1 - (unitInterval.half : ℝ)) ^ n * (unitInterval.half : ℝ) *
      ‖((fun k : ℕ => Real.log k) ∘ fun k : ℕ => 2 ^ 2 ^ (k + 1)) n‖ = Real.log 2 := by
    have hhalf : (1 - (unitInterval.half : ℝ)) ^ n * (unitInterval.half : ℝ) =
        ((2 : ℝ) ^ (n + 1))⁻¹ := by
      rw [unitInterval.coe_half, pow_succ, mul_inv, ← inv_pow]
      norm_num
    rw [hhalf, Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow,
      Nat.cast_ofNat, Real.norm_of_nonneg (by positivity), inv_mul_cancel_left₀ (by positivity)]
  simp only [hterm, summable_const_iff]
  exact (Real.log_pos one_lt_two).ne'

/-- **Heavy-tailed immigration.** If the numbers of immigrants have law `heavyTailedImmigration`,
then almost surely the population exceeds every exponential bound infinitely often. This holds for
every offspring law, even if nobody has children. -/
theorem ae_frequently_lt_div_pow_heavyTailedImmigration {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℕ} {μ : Measure Ω} {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h : ν.IsGaltonWatsonImmigration heavyTailedImmigration Z μ) :
    ∀ᵐ ω ∂μ, ∀ c : ℝ, 0 < c → ∀ C : ℝ, ∃ᶠ n in atTop, C < (Z n ω : ℝ) / c ^ n :=
  h.ae_frequently_lt_div_pow_of_not_integrable_log not_integrable_log_heavyTailedImmigration

end HeavyTailed

/-! ### One child each and one immigrant per generation -/

section Critical

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

-- With one child per individual and one immigrant per generation, generation `n` has `n`
-- individuals almost surely.
example (h : Measure.IsGaltonWatsonImmigration (Measure.dirac 1) (Measure.dirac 1) Z μ) :
    ∀ᵐ ω ∂μ, ∀ n, Z n ω = n := by
  filter_upwards [h.ae_eq_of_dirac] with ω hω n
  simp [hω]

-- The offspring mean is `1` and the logarithmic moment of the immigration law is finite, but the
-- normalized population `Z n / 1 ^ n` almost surely has no finite limit.
example (h : Measure.IsGaltonWatsonImmigration (Measure.dirac 1) (Measure.dirac 1) Z μ) :
    Integrable (fun k : ℕ => Real.log k) (Measure.dirac 1) ∧
      ∀ᵐ ω ∂μ, ¬ ∃ w : ℝ, Tendsto (fun n => (Z n ω : ℝ) / 1 ^ n) atTop (𝓝 w) := by
  refine ⟨integrable_dirac eNorm_lt_top, ?_⟩
  simpa using h.ae_not_exists_tendsto_div_pow (by simp) (by simp)
    (dirac_ne_dirac one_ne_zero) (by simp)

end Critical

end TauCeti.Examples.GaltonWatsonImmigration
