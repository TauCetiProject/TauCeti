/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Process.Telegraph.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Process.Telegraph.CharFun

/-!
# The diffusive limit of the telegraph process

A particle that moves with speed `c` and reverses its direction at rate `a` behaves like a Brownian
particle on long time scales. If the rates `a m` tend to infinity and `c m ^ 2 / a m` tends to `s`,
then the position at time `t ≥ 0` converges in distribution to the centred Gaussian law of variance
`s t` (`TauCeti.Probability.tendstoInDistribution_telegraphPosition`), whatever the laws of the
initial signs are.

The proof goes through the characteristic function
`TauCeti.Probability.charFun_map_telegraphPosition`. For large `m` its root
`r = √(a² - c² ξ²)` is real and positive, and the characteristic function is

`e^((r - a) t) (1 + a / r + i c ξ E[σ] / r) / 2 + e^(-(r + a) t) (1 - a / r - i c ξ E[σ] / r) / 2`.

Here `a / r → 1`, `c / r → 0` and `r - a → -s ξ² / 2`, so the first term tends to `e^(-s t ξ² / 2)`
and the second to `0`.

## References

* A. D. Kolesnik, *The explicit probability distribution of the sum of two telegraph processes*,
  arXiv:1402.6866v1, Section 1, which records the limit.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace TauCeti.Probability

/-- For a rate `a > 0` and `ρ > 0` with `ρ² = 1 - c² ξ² / a²`, the formula for the characteristic
function with the root `r = a ρ`, as a sum of two exponentials. -/
private theorem exp_mul_cosh_add_eq {a c ξ e ρ t : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (h : ρ ^ 2 = 1 - c ^ 2 / a * ξ ^ 2 / a) :
    Complex.exp (-(a * t)) * (Complex.cosh ((a * ρ : ℝ) * t) +
        (a + Complex.I * c * ξ * e) * (Complex.sinh ((a * ρ : ℝ) * t) / (a * ρ : ℝ))) =
      (Real.exp (-(c ^ 2 / a * ξ ^ 2 / (1 + ρ)) * t) : ℂ) *
          ((1 + (ρ⁻¹ : ℝ) + Complex.I * (c / a * ξ * e * ρ⁻¹ : ℝ)) / 2) +
        (Real.exp (-(a * ρ + a) * t) : ℂ) *
          ((1 - (ρ⁻¹ : ℝ) - Complex.I * (c / a * ξ * e * ρ⁻¹ : ℝ)) / 2) := by
  have h₁ : -(c ^ 2 / a * ξ ^ 2 / (1 + ρ)) * t = -(a * t) + a * ρ * t := by
    have h₂ : c ^ 2 / a * ξ ^ 2 = a * (1 - ρ ^ 2) := by
      rw [h]
      field_simp
      ring
    rw [h₂]
    field_simp
    ring
  have h₂ : -(a * ρ + a) * t = -(a * t) + -(a * ρ * t) := by ring
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  rw [h₁, h₂, Real.exp_add, Real.exp_add, Complex.cosh, Complex.sinh]
  push_cast
  field_simp
  ring

/-- If `a → ∞` and `c² / a` converges, then `c / a → 0`, so that the last factor of the formula
`exp_mul_cosh_add_eq` tends to `0` for bounded means `e` and `ρ → 1`. -/
private theorem tendsto_div_mul_mul_inv {a c e ρ : ℕ → ℝ} {s ξ : ℝ} (ha : Tendsto a atTop atTop)
    (hc : Tendsto (fun m ↦ c m ^ 2 / a m) atTop (𝓝 s)) (he : ∀ m, ‖e m‖ ≤ 1)
    (hρ : Tendsto ρ atTop (𝓝 1)) :
    Tendsto (fun m ↦ c m / a m * ξ * e m * (ρ m)⁻¹) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun m ↦ c m / a m) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero, ← Real.sqrt_zero]
    refine (hc.div_atTop ha).sqrt.congr fun m ↦ ?_
    rw [Function.comp_apply, ← Real.sqrt_sq_eq_abs, div_pow, div_div, sq (a m)]
  have h₂ : Tendsto (fun m ↦ c m / a m * ξ * e m) atTop (𝓝 0) :=
    Tendsto.zero_mul_isBoundedUnder_le (by simpa using h₁.mul_const ξ) (isBoundedUnder_of ⟨1, he⟩)
  simpa using h₂.mul (hρ.inv₀ one_ne_zero)

/-- The limit of the right-hand side of `exp_mul_cosh_add_eq` for `a → ∞`, `c² / a → s` and
`ρ → 1`. -/
private theorem tendsto_exp_add_exp {a c e ρ : ℕ → ℝ} {s ξ t : ℝ} (ha₀ : ∀ m, 0 ≤ a m)
    (ha : Tendsto a atTop atTop) (hc : Tendsto (fun m ↦ c m ^ 2 / a m) atTop (𝓝 s))
    (he : ∀ m, ‖e m‖ ≤ 1) (hρ₀ : ∀ m, 0 ≤ ρ m) (hρ : Tendsto ρ atTop (𝓝 1)) (ht : 0 ≤ t) :
    Tendsto (fun m ↦ (Real.exp (-(c m ^ 2 / a m * ξ ^ 2 / (1 + ρ m)) * t) : ℂ) *
          ((1 + ((ρ m)⁻¹ : ℝ) + Complex.I * (c m / a m * ξ * e m * (ρ m)⁻¹ : ℝ)) / 2) +
        (Real.exp (-(a m * ρ m + a m) * t) : ℂ) *
          ((1 - ((ρ m)⁻¹ : ℝ) - Complex.I * (c m / a m * ξ * e m * (ρ m)⁻¹ : ℝ)) / 2))
      atTop (𝓝 (Real.exp (-(s * ξ ^ 2 / 2) * t) : ℂ)) := by
  have hinv := hρ.inv₀ one_ne_zero
  have hca := tendsto_div_mul_mul_inv (ξ := ξ) ha hc he hρ
  have hexp : Tendsto (fun m ↦ Real.exp (-(c m ^ 2 / a m * ξ ^ 2 / (1 + ρ m)) * t)) atTop
      (𝓝 (Real.exp (-(s * ξ ^ 2 / 2) * t))) := by
    have h := (((hc.mul_const (ξ ^ 2)).div (hρ.const_add 1) (by norm_num)).neg.mul_const t).rexp
    rwa [one_add_one_eq_two] at h
  have h₁ := hexp.ofReal.mul (((tendsto_const_nhds (x := (1 : ℂ))).add hinv.ofReal).add
    (hca.ofReal.const_mul Complex.I) |>.div_const 2)
  -- The second exponential is at most `1`, and its factor tends to `0`.
  have h₂ : Tendsto (fun m ↦ (Real.exp (-(a m * ρ m + a m) * t) : ℂ) *
      ((1 - ((ρ m)⁻¹ : ℝ) - Complex.I * (c m / a m * ξ * e m * (ρ m)⁻¹ : ℝ)) / 2))
      atTop (𝓝 0) := by
    refine isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of ⟨1, fun m ↦ ?_⟩) ?_
    · simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (add_nonneg (mul_nonneg (ha₀ m) (hρ₀ m)) (ha₀ m))) ht)
    · simpa using (((tendsto_const_nhds (x := (1 : ℂ))).sub hinv.ofReal).sub
        (hca.ofReal.const_mul Complex.I)).div_const (2 : ℂ)
  have h := h₁.add h₂
  rwa [show (Real.exp (-(s * ξ ^ 2 / 2) * t) : ℂ) *
    ((1 + ((1 : ℝ)⁻¹ : ℝ) + Complex.I * (0 : ℝ)) / 2) + 0 =
      Real.exp (-(s * ξ ^ 2 / 2) * t) by norm_num] at h

/-- **The diffusive limit of the telegraph process.** For each `m` let the holding times `T m` be
independent with exponential law of rate `a m`, and let the initial sign `σ m = ±1` be independent
of them. If `a m → ∞` and `c m ^ 2 / a m → s`, then for every `t ≥ 0` the positions at time `t` of
the telegraph processes with speeds `c m` converge in distribution to the centred Gaussian law of
variance `s t`. -/
theorem tendstoInDistribution_telegraphPosition {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)] {a : ℕ → ℝ≥0} {c : ℕ → ℝ} {s : ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : Tendsto (fun m ↦ c m ^ 2 / a m) atTop (𝓝 s))
    {T : ∀ m, ℕ → Ω m → ℝ≥0} (hindep : ∀ m, iIndepFun (T m) (P m))
    (hlaw : ∀ m n, HasLaw (fun ω ↦ (T m n ω : ℝ)) (expMeasure (a m)) (P m))
    {σ : ∀ m, Ω m → ℝ} (hσm : ∀ m, AEMeasurable (σ m) (P m))
    (hσ : ∀ m, ∀ᵐ ω ∂P m, σ m ω = 1 ∨ σ m ω = -1)
    (hσT : ∀ m, IndepFun (σ m) (fun ω n ↦ T m n ω) (P m)) {t : ℝ} (ht : 0 ≤ t) :
    TendstoInDistribution (fun m ↦ telegraphPosition (c m) (σ m) (T m) t) atTop id P
      (gaussianReal 0 (s * t.toNNReal)) := by
  have hT (m n : ℕ) : AEMeasurable (T m n) (P m) :=
    aemeasurable_coe_nnreal_real_iff.1 (hlaw m n).aemeasurable
  refine .of_tendsto_charFun (fun m ↦ aemeasurable_telegraphPosition (hT m) (hσm m) _)
    aemeasurable_id fun ξ ↦ ?_
  rw [Measure.map_id, charFun_gaussianReal]
  have haR : Tendsto (fun m ↦ (a m : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 ha
  set ρ : ℕ → ℝ := fun m ↦ √(1 - c m ^ 2 / a m * ξ ^ 2 / a m)
  have hρ : Tendsto ρ atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((hc.mul_const (ξ ^ 2)).div_atTop haR)).sqrt
  have he (m : ℕ) : ‖∫ ω, σ m ω ∂P m‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
    filter_upwards [hσ m] with ω hω
    rcases hω with h | h <;> simp [h]
  have hlim := tendsto_exp_add_exp (fun m ↦ (a m).coe_nonneg) haR hc he
    (fun m ↦ Real.sqrt_nonneg _) hρ ht (ξ := ξ)
  have hval : (Real.exp (-(s * ξ ^ 2 / 2) * t) : ℂ) =
      Complex.exp (ξ * (0 : ℝ) * Complex.I - (s * t.toNNReal : ℝ≥0) * ξ ^ 2 / 2) := by
    have : ((s * t.toNNReal : ℝ≥0) : ℝ) = s * t := by simp [ht]
    rw [this]
    push_cast
    ring_nf
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [haR.eventually_gt_atTop 0, hρ.eventually (lt_mem_nhds one_pos)] with m hm hρm
  have hsq : ρ m ^ 2 = 1 - c m ^ 2 / a m * ξ ^ 2 / a m := Real.sq_sqrt (Real.sqrt_pos.1 hρm).le
  have hr : ((a m * ρ m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hm hρm).ne'
  rw [charFun_map_telegraphPosition (hindep m) (hlaw m) (hσm m) (hσ m) (hσT m) (c m) ξ ht
    (r := (a m * ρ m : ℝ)) ?_, ite_eq_right hr]
  · exact (exp_mul_cosh_add_eq hm hρm hsq).symm
  · have : (a m * ρ m) ^ 2 = (a m : ℝ) ^ 2 - c m ^ 2 * ξ ^ 2 := by
      rw [mul_pow, hsq]
      field_simp
    exact_mod_cast this

end TauCeti.Probability
