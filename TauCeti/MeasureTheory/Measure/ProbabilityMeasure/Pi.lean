/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable

/-!
# Weak convergence of finite products of probability measures

Mathlib's `MeasureTheory.ProbabilityMeasure.continuous_pi` says that a finite product of probability
measures depends continuously on its factors. This file states the consequence for convergence along
a filter, and extends the convergence of expectations from bounded continuous functions to
continuous functions of at most Gaussian growth on `ℝ^V`, when the factors have bounded quadratic
exponential moments.

For `|G φ| ≤ C exp (c ∑_x φ_x²)` the second moment of `G` under a product measure `⨂_x μ_x` is at
most `C² ∏_x ∫ exp (2 c t²) dμ_x`. If these are eventually bounded along a weakly convergent family,
the integrals of `G` converge (`TauCeti.tendsto_integral_of_rpow_bound`).

## Main declarations

* `MeasureTheory.ProbabilityMeasure.tendsto_pi`: if every factor converges weakly, so does the
  product.
* `MeasureTheory.ProbabilityMeasure.tendsto_integral_pi_of_exp_mul_sq_bound`: convergence of the
  integrals of a continuous function of at most Gaussian growth under finite products of real
  probability measures.
* `MeasureTheory.ProbabilityMeasure.tendsto_lintegral_pi_of_exp_mul_sq_bound`: the same for lower
  Lebesgue integrals.
-/

public section

open Filter TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- If the factors `μs n i` converge weakly to `μ i` for every `i` in a finite index type, then the
product measures converge weakly to the product of the limits. -/
theorem tendsto_pi {ι κ : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
    [∀ i, PseudoMetrizableSpace (α i)] [∀ i, OpensMeasurableSpace (α i)] {l : Filter κ}
    {μs : κ → ∀ i, ProbabilityMeasure (α i)} {μ : ∀ i, ProbabilityMeasure (α i)}
    (h : ∀ i, Tendsto (fun n ↦ μs n i) l (𝓝 (μ i))) :
    Tendsto (fun n ↦ ProbabilityMeasure.pi (μs n)) l (𝓝 (ProbabilityMeasure.pi μ)) :=
  (continuous_pi.tendsto μ).comp (tendsto_pi_nhds.2 h)

variable {V κ : Type*} [Fintype V] {l : Filter κ} {μs : κ → V → ProbabilityMeasure ℝ}
  {μ : V → ProbabilityMeasure ℝ} {G : (V → ℝ) → ℝ} {C c : ℝ}

/-- The second moments of a function of at most Gaussian growth are eventually bounded along the
product measures. -/
private theorem exists_lintegral_rpow_le
    (hbound : ∀ x, ∃ B : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ t, ENNReal.ofReal (Real.exp (2 * c * t ^ 2)) ∂(μs n x : Measure ℝ) ≤ B)
    (hGC : ∀ φ, |G φ| ≤ C * Real.exp (c * ∑ x, φ x ^ 2)) :
    ∃ D : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ φ, ‖G φ‖ₑ ^ (2 : ℝ) ∂(Measure.pi fun x ↦ (μs n x : Measure ℝ)) ≤ D := by
  choose B hB using hbound
  refine ⟨(C ^ 2).toNNReal * ∏ x, B x, (eventually_all.2 hB).mono fun n hn ↦ ?_⟩
  have hpt (φ : V → ℝ) : ‖G φ‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (C ^ 2) * ∏ x, ENNReal.ofReal (Real.exp (2 * c * φ x ^ 2)) := by
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (sq_nonneg C), ← Real.exp_sum, ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (abs_nonneg _) (hGC φ) 2).trans_eq ?_)
    rw [mul_pow, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  calc ∫⁻ φ, ‖G φ‖ₑ ^ (2 : ℝ) ∂(Measure.pi fun x ↦ (μs n x : Measure ℝ))
      ≤ ∫⁻ φ, ENNReal.ofReal (C ^ 2) * ∏ x, ENNReal.ofReal (Real.exp (2 * c * φ x ^ 2))
          ∂(Measure.pi fun x ↦ (μs n x : Measure ℝ)) := lintegral_mono hpt
    _ = ENNReal.ofReal (C ^ 2) *
          ∏ x, ∫⁻ t, ENNReal.ofReal (Real.exp (2 * c * t ^ 2)) ∂(μs n x : Measure ℝ) := by
        rw [lintegral_const_mul _ (by fun_prop), TauCeti.lintegral_fintype_prod_eq_prod
          (fun x ↦ (μs n x : Measure ℝ))
          (f := fun _ t ↦ ENNReal.ofReal (Real.exp (2 * c * t ^ 2))) fun _ ↦ by fun_prop]
    _ ≤ ENNReal.ofReal (C ^ 2) * ∏ x, (B x : ℝ≥0∞) := by
        gcongr with x
        exact hn x
    _ = ((C ^ 2).toNNReal * ∏ x, B x : ℝ≥0) := by
        rw [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal, ENNReal.ofNNReal_finsetProd]

/-- **Convergence of product expectations under Gaussian growth.** If `μs n x → μ x` weakly for
every `x` in a finite type and each `∫ exp (2 c t²) d(μs n x)` is eventually bounded, then the
integrals of `G` under the products of the `μs n x` converge to its integral under the product of
the `μ x`, for every continuous `G` with `|G φ| ≤ C exp (c ∑_x φ_x²)`. -/
theorem tendsto_integral_pi_of_exp_mul_sq_bound (h : ∀ x, Tendsto (fun n ↦ μs n x) l (𝓝 (μ x)))
    (hbound : ∀ x, ∃ B : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ t, ENNReal.ofReal (Real.exp (2 * c * t ^ 2)) ∂(μs n x : Measure ℝ) ≤ B)
    (hG : Continuous G) (hGC : ∀ φ, |G φ| ≤ C * Real.exp (c * ∑ x, φ x ^ 2)) :
    Tendsto (fun n ↦ ∫ φ, G φ ∂(Measure.pi fun x ↦ (μs n x : Measure ℝ))) l
      (𝓝 (∫ φ, G φ ∂(Measure.pi fun x ↦ (μ x : Measure ℝ)))) := by
  obtain ⟨D, hD⟩ := exists_lintegral_rpow_le hbound hGC
  have key := TauCeti.tendsto_integral_of_rpow_bound (C := D) hG
    ((tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).1 (tendsto_pi h)) one_lt_two
  simp only [Function.comp_apply, toMeasure_comp_toFiniteMeasure_eq_toMeasure, toMeasure_pi] at key
  exact key hD

/-- The version of `tendsto_integral_pi_of_exp_mul_sq_bound` for the lower Lebesgue integrals of
`ENNReal.ofReal (G φ)`. -/
theorem tendsto_lintegral_pi_of_exp_mul_sq_bound (h : ∀ x, Tendsto (fun n ↦ μs n x) l (𝓝 (μ x)))
    (hbound : ∀ x, ∃ B : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ t, ENNReal.ofReal (Real.exp (2 * c * t ^ 2)) ∂(μs n x : Measure ℝ) ≤ B)
    (hG : Continuous G) (hGC : ∀ φ, |G φ| ≤ C * Real.exp (c * ∑ x, φ x ^ 2)) :
    Tendsto (fun n ↦ ∫⁻ φ, ENNReal.ofReal (G φ) ∂(Measure.pi fun x ↦ (μs n x : Measure ℝ))) l
      (𝓝 (∫⁻ φ, ENNReal.ofReal (G φ) ∂(Measure.pi fun x ↦ (μ x : Measure ℝ)))) := by
  obtain ⟨D, hD⟩ := exists_lintegral_rpow_le hbound hGC
  have key := TauCeti.tendsto_lintegral_of_rpow_bound (C := D) (g := fun φ ↦ (G φ).toNNReal)
    (by fun_prop) ((tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).1 (tendsto_pi h)) one_lt_two
  simp only [Function.comp_apply, toMeasure_comp_toFiniteMeasure_eq_toMeasure, toMeasure_pi,
    ENNReal.ofNNReal_toNNReal] at key
  refine key (hD.mono fun n hn ↦ (lintegral_mono fun φ ↦ ?_).trans hn)
  gcongr
  exact Real.ofReal_le_eNorm _

end MeasureTheory.ProbabilityMeasure
