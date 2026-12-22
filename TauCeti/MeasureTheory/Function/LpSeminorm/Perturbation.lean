/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Asymptotics.SecondOrder
import TauCeti.RingTheory.Binomial

/-!
# Moments of small bounded perturbations of a constant

For an essentially bounded real random variable `X`, expand the moment of `1 + t X`
to second order at zero. If `X` is centered, its `Lᵖ` norm is
`1 + (p - 1) (∫ X²) t² / 2 + o(t²)`, also for positive exponents below one.
Comparing these expansions forces the hypercontractive threshold for any nonzero
centered bounded eigenfunction of an averaging operator.

The moment estimate uses the uniform binomial remainder
`TauCeti.exists_abs_one_add_rpow_sub_sum_le`; taking the root and comparing coefficients
use `Asymptotics.IsLittleO.rpow_sub_one_add_mul` and
`Asymptotics.IsLittleO.sq_mul_le_of_le`.

The norm expansion and threshold comparison adapt the affine-phase argument in
`TauCeti.Probability.isLittleO_eLpNorm_one_add_mul_phaseLaw_sub` and the two-point
argument in `TauCeti.isLittleO_twoPointNorm_one_sub`, together with their threshold
comparisons, to arbitrary centered essentially bounded real random variables.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on
  the circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public section

open Asymptotics Filter MeasureTheory Topology
open scoped ENNReal

namespace MeasureTheory.MemLp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- The moment of a bounded perturbation has its usual quadratic Taylor expansion,
with a cubic remainder, for every real power. -/
theorem isBigO_integral_abs_one_add_mul_rpow_sub (hX : MemLp X ∞ μ) (p : ℝ) :
    (fun t : ℝ ↦ (∫ ω, |1 + t * X ω| ^ p ∂μ) -
      (1 + p * t * (∫ ω, X ω ∂μ) + p * (p - 1) / 2 * t ^ 2 * (∫ ω, X ω ^ 2 ∂μ)))
      =O[𝓝 0] fun t ↦ t ^ 3 := by
  let M : ℝ := max (lpNorm X ∞ μ) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hXM : ∀ᵐ ω ∂μ, |X ω| ≤ M := (ae_le_lpNorm_exponent_top hX).mono fun ω hω ↦
    (Real.norm_eq_abs (X ω) ▸ hω).trans (le_max_left _ _)
  obtain ⟨A, ε, hε, hA⟩ := TauCeti.exists_abs_one_add_rpow_sub_sum_le p 3
  refine IsBigO.of_bound (|A| * M ^ 3) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos (lt_min one_pos hε) hM)] with t ht
  have htM : |t| * M < min 1 ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact (lt_div_iff₀ hM).mp ht
  let g : Ω → ℝ := fun ω ↦ 1 + p * t * X ω + p * (p - 1) / 2 * t ^ 2 * X ω ^ 2
  have hrem : ∀ᵐ ω ∂μ, ‖|1 + t * X ω| ^ p - g ω‖ ≤ |A| * M ^ 3 * |t| ^ 3 := by
    filter_upwards [hXM] with ω hω
    have hu : |t * X ω| ≤ |t| * M := by rw [abs_mul]; gcongr
    have hpos : 0 < 1 + t * X ω := by linarith [neg_abs_le (t * X ω), (lt_min_iff.mp htM).1]
    have hb := hA (t * X ω) (hu.trans_lt (lt_min_iff.mp htM).2)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Ring.choose_zero_right, Ring.choose_one_right, TauCeti.Ring.choose_two_right] at hb
    calc ‖|1 + t * X ω| ^ p - g ω‖ = |(1 + t * X ω) ^ p -
        (1 + p * (t * X ω) + p * (p - 1) / 2 * (t * X ω) ^ 2)| := by
          rw [Real.norm_eq_abs, abs_of_pos hpos]; congr 1; dsimp [g]; ring
      _ ≤ A * |t * X ω| ^ 3 := by
        simpa only [pow_zero, pow_one, mul_one, zero_add, add_zero] using hb
      _ ≤ |A| * (|t| * M) ^ 3 := by gcongr; exact le_abs_self A
      _ = |A| * M ^ 3 * |t| ^ 3 := by ring
  have hlin : Integrable (fun ω ↦ 1 + p * t * X ω) μ :=
    (integrable_const 1).add ((hX.integrable le_top).const_mul (p * t))
  have hquad : Integrable (fun ω ↦ p * (p - 1) / 2 * t ^ 2 * X ω ^ 2) μ :=
    ((hX.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)).integrable_sq).const_mul _
  have hg : Integrable g μ := hlin.add hquad
  have hmean : ∫ ω, g ω ∂μ =
      1 + p * t * (∫ ω, X ω ∂μ) + p * (p - 1) / 2 * t ^ 2 * (∫ ω, X ω ^ 2 ∂μ) := by
    dsimp only [g]
    rw [integral_add hlin hquad,
      integral_add (integrable_const 1) ((hX.integrable le_top).const_mul _)]
    simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hR := norm_integral_le_of_norm_le_const hrem
  have hi : Integrable (fun ω ↦ |1 + t * X ω| ^ p - g ω) μ :=
    .of_bound (((hX.aestronglyMeasurable.const_mul t).const_add 1).norm.aemeasurable.pow_const p
      |>.aestronglyMeasurable.sub hg.aestronglyMeasurable) _ hrem
  have hfull : Integrable (fun ω ↦ |1 + t * X ω| ^ p) μ := by
    exact (hi.add hg).congr (.of_forall fun ω ↦ sub_add_cancel _ _)
  rw [← hmean, ← integral_sub hfull hg]
  simpa only [Real.norm_eq_abs, abs_pow, probReal_univ, mul_one] using hR

/-- For a centered essentially bounded random variable, the quadratic term of the
positive `Lᵖ` (quasi)norm is half its second moment times `p - 1`. -/
theorem isLittleO_eLpNorm_one_add_mul_sub (hX : MemLp X ∞ μ)
    (hmean : ∫ ω, X ω ∂μ = 0) {p : ℝ} (hp : 0 < p) :
    (fun t : ℝ ↦ (eLpNorm (fun ω ↦ 1 + t * X ω) (ENNReal.ofReal p) μ).toReal -
      (1 + (p - 1) / 2 * (∫ ω, X ω ^ 2 ∂μ) * t ^ 2))
      =o[𝓝 0] fun t ↦ t ^ 2 := by
  have hF := (hX.isBigO_integral_abs_one_add_mul_rpow_sub p).trans_isLittleO
    (isLittleO_pow_pow (by norm_num) : (fun t : ℝ ↦ t ^ 3) =o[𝓝 0] fun t ↦ t ^ 2)
  simp only [hmean, mul_zero, add_zero] at hF
  have he := hF.rpow_sub_one_add_mul
    (((isBigO_refl (fun t : ℝ ↦ t ^ 2) _).const_mul_left
      (p * (p - 1) / 2 * ∫ ω, X ω ^ 2 ∂μ)).congr_left fun t ↦ by ring)
    (by simpa using (continuous_pow 2).tendsto (0 : ℝ)) p⁻¹
  refine he.congr_left fun t ↦ ?_
  have ht : MemLp (fun ω ↦ 1 + t * X ω) (ENNReal.ofReal p) μ :=
    ((memLp_const 1).add (hX.const_mul t)).mono_exponent le_top
  rw [ht.eLpNorm_eq_integral_rpow_norm (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs]
  field_simp

/-- If contracting a nonconstant centered bounded perturbation of `1` sends its
`Lᵖ` norm into its `L^q` norm, its multiplier satisfies the quadratic
hypercontractive threshold. Only sufficiently small perturbations need be tested. -/
theorem sq_mul_sub_le_of_eLpNorm_one_add_mul_le (hX : MemLp X ∞ μ)
    (hmean : ∫ ω, X ω ∂μ = 0) (hsecond : 0 < ∫ ω, X ω ^ 2 ∂μ)
    {p q ρ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : ∀ᶠ t in 𝓝 0,
      eLpNorm (fun ω ↦ 1 + (ρ * t) * X ω) (ENNReal.ofReal q) μ ≤
        eLpNorm (fun ω ↦ 1 + t * X ω) (ENNReal.ofReal p) μ) :
    ρ ^ 2 * (q - 1) ≤ p - 1 := by
  have hle : ∀ᶠ t in 𝓝 0,
      (eLpNorm (fun ω ↦ 1 + (ρ * t) * X ω) (ENNReal.ofReal q) μ).toReal ≤
        (eLpNorm (fun ω ↦ 1 + t * X ω) (ENNReal.ofReal p) μ).toReal := by
    filter_upwards [h] with t ht
    exact ENNReal.toReal_mono
      (((memLp_const 1).add (hX.const_mul t)).mono_exponent le_top).eLpNorm_ne_top ht
  have he := (hX.isLittleO_eLpNorm_one_add_mul_sub hmean hp).sq_mul_le_of_le
    (hX.isLittleO_eLpNorm_one_add_mul_sub hmean hq) hle
  nlinarith

end MeasureTheory.MemLp
