/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Normed.Lp.Summation
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Remainder
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Probability.HasLaw

/-!
# Gaussian linear combinations in `Lᵖ`

A linear combination `∑ i, a i * γ i` of independent centered Gaussians, real with a common
variance or standard proper complex, has the law of `√(∑ i, ‖a i‖ ^ 2) * γ` for a single such
Gaussian `γ` (`ProbabilityTheory.iIndepFun.hasLaw_sum_mul_gaussianReal`,
`ProbabilityTheory.iIndepFun.hasLaw_sum_mul_properComplexGaussianScalar`). Hence, for every
exponent `p`, its `Lᵖ` norm is `c * √(∑ i, ‖a i‖ ^ 2)`, where `c` is the `Lᵖ` norm of `γ`. For
`0 < p < ∞` this constant is explicit:

* for a centered real Gaussian of variance `v`, `c = √(2 * v) * (Γ ((p + 1) / 2) / √π) ^ (1 / p)`;
* for a standard proper complex Gaussian (`E ‖γ‖ ^ 2 = 1`), `c = Γ (1 + p / 2) ^ (1 / p)`.

These values come from the absolute moments of `γ`, which are moments of the chi laws with one and
two degrees of freedom. By Stirling's formula for `Γ`, the real constant grows like `√(v p / e)` as
`p → ∞`.

Consequently, for `1 ≤ p < ∞`, an independent Gaussian family `g` of this kind in `Lᵖ`, real
centered with a common variance `v ≠ 0` or standard proper complex, spans an isometric copy of
`ℓ²` (a zero-variance family is zero, so its span is trivial): the map sending the `i`-th unit
vector to `c⁻¹ • g i` extends to a linear isometry from `ℓ²(ι, 𝕜)` onto the closed linear span of
the family, for `𝕜 = ℝ` and `𝕜 = ℂ`. The isometry is `TauCeti.lpSummation` at `q = 2`. Such Gaussian
spans are the standard device for transferring estimates for scalar operators to Hilbert-valued
functions.

## Main results

* `TauCeti.Probability.eLpNorm_id_gaussianReal` and
  `TauCeti.Probability.eLpNorm_id_properComplexGaussianScalar`: the `Lᵖ` norms of the laws.
* `TauCeti.Probability.eLpNorm_id_gaussianReal_eq_sqrt_mul`: the real constant is proportional to
  the standard deviation.
* `TauCeti.Probability.eLpNorm_id_gaussianReal_lt_top`,
  `TauCeti.Probability.eLpNorm_id_gaussianReal_ne_zero` and
  `TauCeti.Probability.toReal_eLpNorm_id_gaussianReal_pos`: the real Gaussian constant is finite
  and, for nonzero variance, nonzero and positive.
* `TauCeti.Probability.tendsto_toReal_eLpNorm_id_gaussianReal_div_sqrt_atTop`: the real Gaussian
  constant divided by `√p` tends to `√(v / e)`.
* `TauCeti.Probability.eLpNorm_id_properComplexGaussianScalar_ne_top`,
  `TauCeti.Probability.eLpNorm_id_properComplexGaussianScalar_ne_zero` and
  `TauCeti.Probability.toReal_eLpNorm_id_properComplexGaussianScalar_pos`: the same for the
  standard proper complex Gaussian constant.
* `ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_gaussianReal` and
  `ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_properComplexGaussianScalar`: the `Lᵖ` norm of a
  linear combination of random variables.
* `TauCeti.Probability.norm_sum_smul_gaussianReal` and
  `TauCeti.Probability.norm_sum_smul_properComplexGaussianScalar`: the same identity for finite
  combinations of elements of `Lᵖ`.
* `TauCeti.Probability.exists_linearIsometry_lpTwo_gaussianReal` and
  `TauCeti.Probability.exists_linearIsometry_lpTwo_properComplexGaussianScalar`: the Gaussian
  span is isometric to `ℓ²`.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Proposition E.2.3 and §2.1.
* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 1,
  second edition, Wiley, 1994, chapter 18.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Real Topology

namespace TauCeti.Probability

/-! ### `Lᵖ` norms of the laws -/

/-- The `Lᵖ` norm of a centered real Gaussian of variance `v`, for `0 < p < ∞`, is
`√(2 * v) * (Γ ((p + 1) / 2) / √π) ^ (1 / p)`. -/
theorem eLpNorm_id_gaussianReal (v : ℝ≥0) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm id p (gaussianReal 0 v) =
      ENNReal.ofReal (√(2 * v) * (Real.Gamma ((p.toReal + 1) / 2) / √π) ^ p.toReal⁻¹) := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hΓ : 0 ≤ Real.Gamma ((p.toReal + 1) / 2) / √π :=
    div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Real.sqrt_nonneg _)
  rw [(memLp_id_gaussianReal' p hp).eLpNorm_eq_integral_rpow_norm hp₀ hp]
  simp only [id, Real.norm_eq_abs]
  have hmom := integral_abs_sub_rpow_gaussianReal 0 v (r := p.toReal) (by linarith)
  simp only [sub_zero] at hmom
  rw [hmom, mul_div_assoc,
    Real.mul_rpow (by positivity) hΓ, ← Real.rpow_mul (by positivity),
    div_mul_eq_mul_div, mul_inv_cancel₀ hp'.ne', ← Real.sqrt_eq_rpow]

/-- The `Lᵖ` norm, for every exponent, of a centered real Gaussian of variance `v` is `√v` times
that of a standard one. -/
theorem eLpNorm_id_gaussianReal_eq_sqrt_mul (v : ℝ≥0) (p : ℝ≥0∞) :
    eLpNorm id p (gaussianReal 0 v) =
      ENNReal.ofReal √v * eLpNorm id p (gaussianReal 0 1) := by
  have hsmul : id ∘ (√(v : ℝ) * ·) = √(v : ℝ) • id := by
    ext t
    rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul, id, id]
  rw [← gaussianReal_zero_one_map_const_mul _ (Real.sq_sqrt v.coe_nonneg),
    eLpNorm_map_measure (by fun_prop) (by fun_prop), hsmul, eLpNorm_const_smul,
    Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]

/-- The `Lᵖ` norm of a centered real Gaussian of variance `v` grows like `√(v p / e)`:
divided by `√p`, it tends to `√(v / e)` as `p → ∞`. -/
theorem tendsto_toReal_eLpNorm_id_gaussianReal_div_sqrt_atTop (v : ℝ≥0) :
    Tendsto (fun p : ℝ ↦ (eLpNorm id (ENNReal.ofReal p) (gaussianReal 0 v)).toReal / √p)
      atTop (𝓝 √(v / Real.exp 1)) := by
  -- Write the quotient as `√(2 v) * exp (B p)`, with
  -- `B p = log (Γ ((p + 1) / 2) / √π) / p - log p / 2`.
  set B : ℝ → ℝ := fun p ↦
    Real.log (Real.Gamma ((p + 1) / 2) / √π) / p - Real.log p / 2 with hB_def
  have hx : Tendsto (fun p : ℝ ↦ (p + 1) / 2) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_id).atTop_div_const two_pos
  have hxp : Tendsto (fun p : ℝ ↦ (p + 1) / 2 / p) atTop (𝓝 (1 / 2)) := by
    have h : Tendsto (fun p : ℝ ↦ 1 / 2 + p⁻¹ / 2) atTop (𝓝 (1 / 2)) := by
      simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).div_const 2)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with p hp
    field_simp
  have hlog : Tendsto (fun p ↦ Real.log p / p) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  -- `B p = (log Γ(x) / x - log x) (x / p) + (x / p) log (x / p) + log p / p / 2 - log √π / p`
  -- for `x = (p + 1) / 2`, and each summand converges.
  have hB : Tendsto B atTop (𝓝 (-(1 + Real.log 2) / 2)) := by
    have h := ((((Real.tendsto_log_Gamma_div_sub_log_atTop.comp hx).mul hxp).add
      (hxp.mul (hxp.log (by norm_num)))).add (hlog.div_const 2)).sub
      (tendsto_const_nhds (x := Real.log √π) |>.mul tendsto_inv_atTop_zero)
    convert h.congr' (f₂ := B) ?_ using 2
    · rw [one_div, Real.log_inv]
      ring
    filter_upwards [eventually_gt_atTop 0] with p hp
    have hx0 : 0 < (p + 1) / 2 := by positivity
    simp only [hB_def, Function.comp_apply]
    rw [Real.log_div (Real.Gamma_pos_of_pos hx0).ne' (by positivity),
      Real.log_div hx0.ne' hp.ne']
    field_simp
    ring
  have hlim := tendsto_const_nhds (x := √(2 * (v : ℝ))) |>.mul
    ((Real.continuous_exp.tendsto _).comp hB)
  convert hlim.congr' (f₂ := fun p : ℝ ↦
      (eLpNorm id (ENNReal.ofReal p) (gaussianReal 0 v)).toReal / √p) ?_ using 2
  · -- `√(2 v) exp (-(1 + log 2) / 2) = √(2 v) / √(2 e) = √(v / e)`.
    rw [Real.exp_half, ← Real.sqrt_mul (by positivity)]
    congr 1
    simp only [Real.exp_neg, Real.exp_add, Real.exp_log two_pos]
    field_simp
  filter_upwards [eventually_gt_atTop 0] with p hp
  have hΓ : 0 < Real.Gamma ((p + 1) / 2) / √π :=
    div_pos (Real.Gamma_pos_of_pos (by positivity)) (by positivity)
  rw [eLpNorm_id_gaussianReal v (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (by positivity)]
  simp only [hB_def, Function.comp_apply, Real.exp_sub, Real.sqrt_eq_rpow p,
    Real.rpow_def_of_pos hΓ, Real.rpow_def_of_pos hp]
  ring_nf

/-- The `Lᵖ` norm of a real Gaussian is finite, for `p < ∞`. -/
theorem eLpNorm_id_gaussianReal_lt_top (m : ℝ) (v : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    eLpNorm id p (gaussianReal m v) < ∞ :=
  (memLp_id_gaussianReal' p hp).eLpNorm_lt_top

/-- The `Lᵖ` norm of a real Gaussian of variance `v ≠ 0` is nonzero, for `p ≠ 0`. -/
theorem eLpNorm_id_gaussianReal_ne_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) : eLpNorm id p (gaussianReal m v) ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := m) hv
  rw [Ne, eLpNorm_eq_zero_iff hp₀]
  intro h
  have hcompl : gaussianReal m v {0}ᶜ = 0 := ae_iff.1 h
  have huniv := measure_union_le (μ := gaussianReal m v) {0} {0}ᶜ
  simp [hcompl] at huniv

/-- The `Lᵖ` norm of a real Gaussian of variance `v ≠ 0` is positive, for `0 < p < ∞`. -/
theorem toReal_eLpNorm_id_gaussianReal_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) : 0 < (eLpNorm id p (gaussianReal m v)).toReal :=
  ENNReal.toReal_pos (eLpNorm_id_gaussianReal_ne_zero m hv hp₀)
    (eLpNorm_id_gaussianReal_lt_top m v hp).ne

/-- The `Lᵖ` norm of a standard proper complex Gaussian, for `0 < p < ∞`, is
`Γ (1 + p / 2) ^ (1 / p)`. -/
theorem eLpNorm_id_properComplexGaussianScalar {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm id p properComplexGaussianScalar =
      ENNReal.ofReal (Real.Gamma (1 + p.toReal / 2) ^ p.toReal⁻¹) := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [(memLp_id_properComplexGaussianScalar p hp).eLpNorm_eq_integral_rpow_norm hp₀ hp]
  simp only [id]
  rw [integral_norm_rpow_properComplexGaussianScalar (by linarith)]

/-- For `0 < p < ∞`, a standard proper complex Gaussian has positive finite `Lᵖ` norm. -/
theorem toReal_eLpNorm_id_properComplexGaussianScalar_pos {p : ℝ≥0∞} (hp₀ : p ≠ 0)
    (hp : p ≠ ∞) : 0 < (eLpNorm id p properComplexGaussianScalar).toReal := by
  rw [eLpNorm_id_properComplexGaussianScalar hp₀ hp, ENNReal.toReal_ofReal (by positivity)]
  have : 0 < Real.Gamma (1 + p.toReal / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- For `0 < p < ∞`, a standard proper complex Gaussian has nonzero `Lᵖ` norm. -/
theorem eLpNorm_id_properComplexGaussianScalar_ne_zero {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm id p properComplexGaussianScalar ≠ 0 :=
  (ENNReal.toReal_pos_iff.1 (toReal_eLpNorm_id_properComplexGaussianScalar_pos hp₀ hp)).1.ne'

/-- For `p < ∞`, a standard proper complex Gaussian has finite `Lᵖ` norm. -/
theorem eLpNorm_id_properComplexGaussianScalar_ne_top {p : ℝ≥0∞} (hp : p ≠ ∞) :
    eLpNorm id p properComplexGaussianScalar ≠ ∞ := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · exact (eLpNorm_exponent_zero aestronglyMeasurable_id).trans_ne ENNReal.zero_ne_top
  · exact (ENNReal.toReal_pos_iff.1
      (toReal_eLpNorm_id_properComplexGaussianScalar_pos hp₀ hp)).2.ne

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

open TauCeti.Probability

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι}

/-- The `Lᵖ` norm, for every exponent, of a real linear combination of independent centered real
Gaussians with a common variance `v` is `√(∑ i ∈ s, a i ^ 2)` times the `Lᵖ` norm of
`gaussianReal 0 v`. -/
theorem eLpNorm_sum_mul_gaussianReal {X : ι → Ω → ℝ} {v : ℝ≥0}
    (hInd : iIndepFun (s.restrict X) P) (hLaw : ∀ i ∈ s, HasLaw (X i) (gaussianReal 0 v) P)
    (a : ι → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, a i * X i ω) p P =
      ENNReal.ofReal √(∑ i ∈ s, a i ^ 2) * eLpNorm id p (gaussianReal 0 v) := by
  have hsum : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h := hInd.hasLaw_sum_mul_gaussianReal hLaw a
  have hlaw : gaussianReal (∑ i ∈ s, a i * 0) (∑ i ∈ s, v * ‖a i‖₊ ^ 2) =
      (gaussianReal 0 v).map (√(∑ i ∈ s, a i ^ 2) * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt hsum, Finset.mul_sum, mul_comm]
  rw [hlaw] at h
  rw [h.eLpNorm_eq_enorm_mul_of_map_mul, Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]

/-- The `Lᵖ` norm, for every exponent, of a complex linear combination of independent standard
proper complex Gaussians is `√(∑ i ∈ s, ‖a i‖ ^ 2)` times the `Lᵖ` norm of
`properComplexGaussianScalar`. -/
theorem eLpNorm_sum_mul_properComplexGaussianScalar {X : ι → Ω → ℂ}
    (hInd : iIndepFun (s.restrict X) P)
    (hLaw : ∀ i ∈ s, HasLaw (X i) properComplexGaussianScalar P) (a : ι → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, a i * X i ω) p P =
      ENNReal.ofReal √(∑ i ∈ s, ‖a i‖ ^ 2) * eLpNorm id p properComplexGaussianScalar := by
  rw [(hInd.hasLaw_sum_mul_properComplexGaussianScalar hLaw a).eLpNorm_eq_enorm_mul_of_map_mul,
    ← eNorm_norm, Complex.norm_real, eNorm_norm, Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

/-! ### Gaussian families in `Lᵖ` -/

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}

/-- In `Lᵖ`, a real linear combination of independent centered real Gaussians with a common
variance `v` has norm `‖γ‖ₚ * √(∑ i ∈ s, a i ^ 2)`, where `‖γ‖ₚ` is the `Lᵖ` norm of
`gaussianReal 0 v`. -/
theorem norm_sum_smul_gaussianReal {v : ℝ≥0} (g : ι → Lp ℝ p P)
    (hInd : iIndepFun (fun i ↦ (g i : Ω → ℝ)) P)
    (hLaw : ∀ i, HasLaw (g i) (gaussianReal 0 v) P) (s : Finset ι) (a : ι → ℝ) :
    ‖∑ i ∈ s, a i • g i‖ = (eLpNorm id p (gaussianReal 0 v)).toReal * √(∑ i ∈ s, a i ^ 2) := by
  rw [Lp.norm_sum_smul_eq_toReal_eLpNorm]
  simp only [smul_eq_mul]
  rw [(hInd.restrict s).eLpNorm_sum_mul_gaussianReal (fun i _ ↦ hLaw i) a p, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), mul_comm]

/-- In `Lᵖ`, a complex linear combination of independent standard proper complex Gaussians has
norm `‖γ‖ₚ * √(∑ i ∈ s, ‖a i‖ ^ 2)`, where `‖γ‖ₚ` is the `Lᵖ` norm of
`properComplexGaussianScalar`. -/
theorem norm_sum_smul_properComplexGaussianScalar (g : ι → Lp ℂ p P)
    (hInd : iIndepFun (fun i ↦ (g i : Ω → ℂ)) P)
    (hLaw : ∀ i, HasLaw (g i) properComplexGaussianScalar P) (s : Finset ι) (a : ι → ℂ) :
    ‖∑ i ∈ s, a i • g i‖ =
      (eLpNorm id p properComplexGaussianScalar).toReal * √(∑ i ∈ s, ‖a i‖ ^ 2) := by
  rw [Lp.norm_sum_smul_eq_toReal_eLpNorm]
  simp only [smul_eq_mul]
  rw [(hInd.restrict s).eLpNorm_sum_mul_properComplexGaussianScalar (fun i _ ↦ hLaw i) a p,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), mul_comm]

/-- **The real Gaussian span is isometric to `ℓ²`.** Let `1 ≤ p < ∞` and let `g` be an
independent family in `Lᵖ` of centered real Gaussians with common variance `v ≠ 0`, and let
`c = ‖γ‖ₚ` be the `Lᵖ` norm of `gaussianReal 0 v`. Then sending the `i`-th unit vector to
`c⁻¹ • g i` extends to a linear isometry from `ℓ²(ι, ℝ)` onto the closed linear span of `g`. -/
theorem exists_linearIsometry_lpTwo_gaussianReal [Fact (1 ≤ p)] [DecidableEq ι] (hp : p ≠ ∞)
    {v : ℝ≥0} (hv : v ≠ 0)
    (g : ι → Lp ℝ p P) (hInd : iIndepFun (fun i ↦ (g i : Ω → ℝ)) P)
    (hLaw : ∀ i, HasLaw (g i) (gaussianReal 0 v) P) :
    ∃ J : lp (fun _ : ι ↦ ℝ) 2 →ₗᵢ[ℝ] Lp ℝ p P,
      (∀ i, J (lp.single 2 i 1) = (eLpNorm id p (gaussianReal 0 v)).toReal⁻¹ • g i) ∧
        Set.range J = closure (Submodule.span ℝ (Set.range g)) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hc := toReal_eLpNorm_id_gaussianReal_pos 0 hv hp₀ hp
  -- Over `ℝ`, `‖a i‖ ^ 2 = a i ^ 2`, and `RCLike.ofReal` is the identity, so the unit-vector
  -- clause of the general statement is the stated one.
  exact exists_linearIsometry_lp_of_norm_sum_smul (𝕜 := ℝ) g hc fun s a ↦ by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]
    exact norm_sum_smul_gaussianReal g hInd hLaw s a

/-- **The complex Gaussian span is isometric to `ℓ²`.** Let `1 ≤ p < ∞` and let `g` be an
independent family in `Lᵖ` of standard proper complex Gaussians, and let `c = ‖γ‖ₚ` be the `Lᵖ`
norm of `properComplexGaussianScalar`. Then sending the `i`-th unit vector to `c⁻¹ • g i`
extends to a linear isometry from `ℓ²(ι, ℂ)` onto the closed linear span of `g`. -/
theorem exists_linearIsometry_lpTwo_properComplexGaussianScalar [Fact (1 ≤ p)] [DecidableEq ι]
    (hp : p ≠ ∞)
    (g : ι → Lp ℂ p P) (hInd : iIndepFun (fun i ↦ (g i : Ω → ℂ)) P)
    (hLaw : ∀ i, HasLaw (g i) properComplexGaussianScalar P) :
    ∃ J : lp (fun _ : ι ↦ ℂ) 2 →ₗᵢ[ℂ] Lp ℂ p P,
      (∀ i, J (lp.single 2 i 1) =
        ((eLpNorm id p properComplexGaussianScalar).toReal⁻¹ : ℂ) • g i) ∧
        Set.range J = closure (Submodule.span ℂ (Set.range g)) := by
  have hc := toReal_eLpNorm_id_properComplexGaussianScalar_pos
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  -- `RCLike.ofReal` on `ℂ` is the coercion `ℝ → ℂ`, so the general statement applies verbatim.
  exact exists_linearIsometry_lp_of_norm_sum_smul (𝕜 := ℂ) g hc fun s a ↦ by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow]
    exact norm_sum_smul_properComplexGaussianScalar g hInd hLaw s a

end TauCeti.Probability
