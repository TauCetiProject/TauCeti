/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.Contour.Residue.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.VerticalStrip.Line.Basic
import TauCeti.Analysis.Complex.VerticalStrip.Line.Integral
import TauCeti.Analysis.Contour.Residue.VerticalLineShift
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.MellinTransform.Beta
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Norm bounds, contour shifts, slit-plane holomorphy, the Perron cutoff, and Mellin inversion

Mathlib's `mellinInv σ f y` is `(1 / 2π) ∫ y^{-(σ + i t)} • f(σ + i t) dt`. For `y > 0`, the factor
`t ↦ y^{-(σ + i t)}` is continuous of constant norm `y^{-σ}`. Hence the integrand is integrable
whenever `f` is integrable on the vertical line `Re s = σ`, and the norm of `mellinInv σ f y` is at
most `(y^{-σ} / 2π) ∫ ‖f(σ + i t)‖ dt`.

When `f : ℂ → ℂ` is analytic in a strip `σ₀ ≤ Re z ≤ σ₁` off a finite set `S` of points of the open
strip `σ₀ < Re z < σ₁`, which may be isolated singularities of any kind, is integrable on both
boundary lines, and decays on horizontal segments at heights `±T`, applying
`TauCeti.Contour.integral_vertical_sub_eq_two_pi_mul_sum_residue`
to `z ↦ x^{-z} f(z)` shifts the Mellin inversion contour across `S`:

`mellinInv σ₁ f x = mellinInv σ₀ f x + ∑_{s ∈ S} Res_s (z ↦ x^{-z} f(z))`.

This file evaluates the inverse Mellin transform of the order-`j` Perron kernel's reciprocal
rising factorial using the Beta-cutoff transform `TauCeti.hasMellin_max_one_sub_pow_div_factorial`.
For `j = 1` it recovers the cutoff for sums smoothed by `1 - n/x`, as in the
Prime Number Theorem and more project by Alex Kontorovich, Terence Tao and contributors,
`PrimeNumberTheoremAnd/PerronFormula.lean` (`Perron.formulaLtOne`, `Perron.formulaGtOne`).

The vertical-line bound generalizes the first-order estimates
`Perron.vertIntBound` and `Perron.vertIntBoundLeft` in the same PNT+ development. Its two endpoint
margins preserve unequal coefficients and give Cauchy-integral control of outward real lines.

Mathlib's `mellinInv_mellin_eq` recovers a function on `(0, ∞)` from its Mellin transform. The
opposite order also holds: if `G` is integrable and continuous on the line `Re s = σ` and the
Mellin transform of `mellinInv σ G` converges absolutely at `σ`, that transform is `G` on the line.
Both reduce to Fourier inversion through Mathlib's `mellin_eq_fourier` and
`mellinInv_eq_fourierInv`.

The all-order height profile generalizes the first-order uniform estimates in the same PNT+
file, which credits Lawrence Wu for its uniform little-o arguments. Here the denominator uses
Mathlib's Pochhammer polynomial and its leading-monomial asymptotics. The profile supplies the
horizontal-tail estimates for Landau's iterated Perron formula.

When the vertical profile `g y = f(σ + i y)` satisfies an exponential decay bound
`‖g y‖ ≤ C (1 + |y|) ^ R e^{-α |y|}` almost everywhere — such as the `α = π` or `α = 2π` decay
produced by Stirling's formula for balanced ratios of Gamma factors in Mellin–Barnes integrals —
the principal power `w ^ (±(σ + i y))` extends the integral from `(0, ∞)` to the sector
`{w : ℂ | w ∈ Complex.slitPlane ∧ |arg w| < α}` (which equals all of `Complex.slitPlane` when
`π ≤ α`): at each point `w₀` of that sector, `|arg w|` stays strictly below `α` on a neighborhood
in `slitPlane`, leaving positive exponential margin for integrability and differentiation under
the integral sign.

## Main results

* `Complex.VerticalIntegrable.integrable_cpow_smul`: the integrand of `mellinInv σ f y` is
  integrable for `y > 0` when `VerticalIntegrable f σ`.
* `Complex.VerticalIntegrable.integrable_two_pi_mul`: a vertical-line integrable function stays
  integrable after the reparametrization `y ↦ 2πy` of the line.
* `Complex.verticalIntegrable_inv_sub_pow`: `(s - c)^{-m}` is integrable on the vertical line
  `Re s = σ` for `m ≥ 2` and `σ ≠ Re c`.
* `TauCeti.mellinInv_congr_ae`: the Mellin inverse depends only on the integrand almost everywhere
  on the vertical line of integration.
* `TauCeti.mellinInv_add`: for `x ≥ 0`, the Mellin inverse is additive on functions integrable on
  the vertical line.
* `TauCeti.inv_smul_mellinInv_inv_eq_integral` gives the reciprocal-argument integral with
  kernel `ζ^{z-1}`.
* `TauCeti.mellinInv_zero`: `mellinInv σ f 0 = 0`.
* `TauCeti.norm_mellinInv_le`: `‖mellinInv σ f x‖ ≤ (x^{-σ} / 2π) ∫ ‖f(σ + i t)‖ dt` for `x ≥ 0`.
* `TauCeti.mellinInv_sub_mellinInv_eq_sum_residue`: shifting `mellinInv` from `σ₁` to `σ₀` for
  `x ≥ 0` when the horizontal segment integrals tend to `0`.
* `TauCeti.mellinInv_eq_mellinInv_add_sum_residue_of_norm_le`: shifting `mellinInv` for `x ≥ 0`
  under a uniform norm decay bound on horizontal segments.
* `TauCeti.mellinInv_inv_ascPochhammer`: the inverse Mellin transform of the reciprocal rising
  factorial is the normalized cutoff on every positive vertical line.
* `TauCeti.mellinInv_isLittleO_nhdsGT_zero`, `TauCeti.mellinInv_isLittleO_atTop`: the
  Riemann–Lebesgue estimates `mellinInv σ G x = o(x^{-σ})` as `x → 0+` (DLMF 2.5.7) and as
  `x → +∞`, both from `TauCeti.mellinInv_isLittleO_of_tendsto_log`. Mathlib writes
  `mellinInv σ G x` as `x^{-σ}` times a Fourier transform of `G` on the line `Re z = σ`,
  evaluated at `log x`, and the Riemann–Lebesgue lemma applies to it.
* `TauCeti.integrable_and_integral_norm_cpow_div_ascPochhammer_le`: absolute convergence and a
  full-line L¹ bound for all-order Perron kernels, with separate first/last-factor margins.
* `TauCeti.integrable_cpow_div_ascPochhammer` and `TauCeti.integral_cpow_div_ascPochhammer`:
  absolute convergence and evaluation of the Perron kernel for every order `j ≥ 1` on
  a positive vertical line; the value is `2π` times the normalized cutoff at `x⁻¹`, zero at `x = 1`.
* `TauCeti.isTheta_cpow_div_ascPochhammer`: the all-order Perron kernel decays as
  `|t|⁻(j+1)` uniformly on every bounded set of real parts.
* `TauCeti.integrable_cpow_smul_of_norm_le_exp_neg_mul_abs`,
  `TauCeti.integrable_cpow_neg_smul_of_norm_le_exp_neg_mul_abs`: integrability on `ℝ` of
  `y ↦ w ^ (±(σ + i y)) • g y` whenever `|arg w| < α` and
  `‖g y‖ = O((1 + |y|) ^ R e^{-α |y|})` almost everywhere.
* `TauCeti.hasDerivAt_integral_cpow_smul`, `TauCeti.hasDerivAt_integral_cpow_neg_smul`:
  differentiation under the integral sign at any `w₀ ∈ Complex.slitPlane` with `|arg w₀| < α`.
* `TauCeti.differentiableOn_integral_cpow_smul`, `TauCeti.analyticOnNhd_integral_cpow_smul`,
  `TauCeti.differentiableOn_integral_cpow_neg_smul`,
  `TauCeti.analyticOnNhd_integral_cpow_neg_smul`: complex differentiability and holomorphy on
  `{w : ℂ | w ∈ Complex.slitPlane ∧ |arg w| < α}`.
* `TauCeti.verticalIntegrable_of_norm_le`: integrability on a vertical line from pointwise
  continuity and an integrable majorant.
* `TauCeti.continuousOn_mellinInv`: the Mellin inverse on an integrable line is continuous on
  `(0, ∞)`.
* `ContinuousLinearMap.map_mellinInv`: a continuous linear map commutes with the Mellin inverse
  on an integrable line.
* `TauCeti.mellin_mellinInv_eq`: Mellin inversion in the order opposite to Mathlib's
  `mellinInv_mellin_eq`, recovering `G` on the line `Re s = σ` from its Mellin inverse.
* `TauCeti.integral_cpow_add_mul_eq_mellinInv`,
  `TauCeti.mellinInv_isBigO_of_integral_cpow_add_mul_isBigO`: the Mellin–Barnes integral
  `(2πi)⁻¹ ∫_{(σ)} Z^{s + c} G(s) ds` is `Z^c` times `mellinInv σ G` at `Z⁻¹`, so its growth as
  `Z → ∞` bounds `mellinInv σ G` at `0+`.

## References

* E. C. Titchmarsh, *The Theory of Functions*, §9.5.
* H. Iwaniec, E. Kowalski, *Analytic Number Theory*, §5.9.

The Riemann–Lebesgue estimates follow the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/AsymptoticApproximations/Mellin/Transforms.lean`.
-/

public section

open Real Set MeasureTheory Filter Asymptotics
open scoped Interval Topology
open Complex hiding exp continuous_exp

namespace Complex

/-- If `f` is integrable on the vertical line `Re s = σ`, then so is the integrand
`t ↦ y^{-(σ + i t)} • f(σ + i t)` of the Mellin inversion integral `mellinInv σ f y`, for
`y > 0`. -/
theorem VerticalIntegrable.integrable_cpow_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {σ : ℝ} (hf : VerticalIntegrable f σ) {y : ℝ} (hy : 0 < y) :
    Integrable fun t : ℝ ↦ (y : ℂ) ^ (-(σ + t * I)) • f (σ + t * I) := by
  -- `t ↦ y^{-(σ + i t)}` is continuous of constant norm `y^{-σ}`
  refine hf.bdd_smul (y ^ (-σ)) ?_ (Eventually.of_forall fun t ↦ ?_)
  · exact (Continuous.const_cpow (by fun_prop)
      (Or.inl (ofReal_ne_zero.mpr hy.ne'))).aestronglyMeasurable
  · rw [norm_cpow_eq_rpow_re_of_pos hy]
    simp

/-- A function integrable on the vertical line `Re s = σ` stays integrable after the linear
reparametrization `y ↦ 2πy` of the line used by Mathlib's Mellin–Fourier dictionary. -/
theorem VerticalIntegrable.integrable_two_pi_mul {E : Type*} [NormedAddCommGroup E]
    {G : ℂ → E} {σ : ℝ} (hG : VerticalIntegrable G σ) :
    Integrable fun y : ℝ ↦ G (σ + 2 * π * y * I) :=
  (hG.comp_mul_left' (by positivity : (2 * π : ℝ) ≠ 0)).congr
    (Eventually.of_forall fun y ↦ by simp [mul_assoc])

/-- For `m ≥ 2` and `σ ≠ Re c`, the function `s ↦ (s - c)^{-m}` is integrable on the vertical
line `Re s = σ`. -/
theorem verticalIntegrable_inv_sub_pow {c : ℂ} {m : ℕ} (hm : 2 ≤ m) {σ : ℝ} (hσ : σ ≠ c.re) :
    VerticalIntegrable (fun s : ℂ ↦ ((s - c) ^ m)⁻¹) σ := by
  have hσ' : σ - c.re ≠ 0 := sub_ne_zero.mpr hσ
  have hshift (y : ℝ) : (σ : ℂ) + y * I - c = ((σ - c.re : ℝ) : ℂ) + ((y - c.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hne (y : ℝ) : (σ : ℂ) + y * I - c ≠ 0 := fun h ↦ hσ' (by simpa using congrArg re h)
  have hint := (integrable_norm_add_mul_I_rpow_neg (a := (m : ℝ)) (by exact_mod_cast hm)
    hσ').comp_sub_right c.im
  refine hint.mono' ?_ (.of_forall fun y ↦ ?_)
  · exact ((by fun_prop : Continuous fun y : ℝ ↦ ((σ : ℂ) + y * I - c) ^ m).inv₀
      fun y ↦ pow_ne_zero _ (hne y)).aestronglyMeasurable
  · dsimp only
    rw [hshift, norm_inv, norm_pow, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]

end Complex

namespace TauCeti

/-- Functions that agree almost everywhere on `Re s = σ` have the same inverse Mellin transform
along that line. -/
theorem mellinInv_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {σ x : ℝ} (h : ∀ᵐ t : ℝ, f (σ + t * I) = g (σ + t * I)) :
    mellinInv σ f x = mellinInv σ g x := by
  simp only [mellinInv]
  congr 1
  exact integral_congr_ae (h.mono fun _ ht ↦ congrArg (_ • ·) ht)

/-- At `x = 0`, `mellinInv σ f 0 = 0` for every `σ` and `f`, since `0^{-(σ + i y)} = 0` for every
`y ≠ 0`. -/
@[simp]
theorem mellinInv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : ℝ) (f : ℂ → E) : mellinInv σ f 0 = 0 := by
  have hae : (fun y : ℝ ↦ ((0 : ℝ) : ℂ) ^ (-(σ + y * I)) • f (σ + y * I)) =ᵐ[volume]
      fun _ ↦ (0 : E) := by
    filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬ y ≠ 0} = 0)] with y hy
    have hne : -(σ + y * I) ≠ 0 := fun h ↦ hy (by simpa using congrArg im h)
    rw [ofReal_zero, zero_cpow hne, zero_smul]
  rw [mellinInv, integral_congr_ae hae, integral_zero, smul_zero]

/-- For `x ≥ 0`, the Mellin inverse on `Re s = σ` is additive on functions integrable on that
line. -/
theorem mellinInv_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {σ x : ℝ} (hf : VerticalIntegrable f σ) (hg : VerticalIntegrable g σ)
    (hx : 0 ≤ x) :
    mellinInv σ (fun z ↦ f z + g z) x = mellinInv σ f x + mellinInv σ g x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  simp only [mellinInv, smul_add]
  rw [integral_add (hf.integrable_cpow_smul hx) (hg.integrable_cpow_smul hx), smul_add]

/-- For `ζ > 0`, `ζ⁻¹ (ζ⁻¹)^{-z} = ζ^{z-1}`. -/
theorem _root_.Complex.ofReal_inv_mul_inv_cpow_neg {ζ : ℝ} (hζ : 0 < ζ) (z : ℂ) :
    (ζ : ℂ)⁻¹ * ((ζ⁻¹ : ℝ) : ℂ) ^ (-z) = (ζ : ℂ) ^ (z - 1) := by
  rw [ofReal_inv, inv_cpow_ofReal_nonneg hζ.le, cpow_neg, inv_inv,
    cpow_sub _ _ (ofReal_ne_zero.mpr hζ.ne'), cpow_one, div_eq_inv_mul]

/-- For `ζ ≥ 0`, the inverse Mellin integral at the reciprocal argument has kernel
`ζ^{z-1}`. -/
theorem inv_smul_mellinInv_inv_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (G : ℂ → E) (q : ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    (ζ : ℂ)⁻¹ • mellinInv q G ζ⁻¹ =
      (2 * π : ℂ)⁻¹ • ∫ y : ℝ, (ζ : ℂ) ^ (q + y * I - 1) • G (q + y * I) := by
  rcases hζ.eq_or_lt with rfl | hζ
  · have hae : (fun y : ℝ ↦ ((0 : ℝ) : ℂ) ^ (q + y * I - 1) • G (q + y * I)) =ᵐ[volume]
        fun _ ↦ (0 : E) := by
      filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬ y ≠ 0} = 0)] with y hy
      have hne : (q : ℂ) + y * I - 1 ≠ 0 := fun h ↦ hy (by simpa using congrArg im h)
      rw [ofReal_zero, zero_cpow hne, zero_smul]
    rw [integral_congr_ae hae]
    simp
  rw [mellinInv, smul_comm, ← integral_smul]
  simp only [← mul_smul, ofReal_inv_mul_inv_cpow_neg hζ, one_div]
  rw [← Complex.coe_smul, ofReal_inv, ofReal_mul, ofReal_ofNat]

/-- A continuous linear map commutes with the inverse Mellin transform along a line on which the
function is integrable. -/
theorem _root_.ContinuousLinearMap.map_mellinInv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℂ → E} {σ x : ℝ} (hf : VerticalIntegrable f σ) (hx : 0 < x) :
    L (mellinInv σ f x) = mellinInv σ (fun z ↦ L (f z)) x := by
  simp only [mellinInv]
  rw [L.map_smul_of_tower, ← L.integral_comp_comm (hf.integrable_cpow_smul hx)]
  simp_rw [L.map_smul]

/-- For `x ≥ 0`, the Mellin inverse on `Re s = σ` satisfies
`‖mellinInv σ f x‖ ≤ (x^{-σ} / 2π) ∫ ‖f(σ + i t)‖ dt`. No integrability assumption on `f` is needed,
as non-integrable integrands have Bochner integral `0`. -/
theorem norm_mellinInv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : ℝ) (f : ℂ → E) {x : ℝ} (hx : 0 ≤ x) :
    ‖mellinInv σ f x‖ ≤ x ^ (-σ) / (2 * π) * ∫ t : ℝ, ‖f (σ + t * I)‖ := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [mellinInv_zero, norm_zero]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg le_rfl _) (by positivity))
      (integral_nonneg fun _ ↦ norm_nonneg _)
  rw [mellinInv, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hnorm (t : ℝ) :
      ‖(x : ℂ) ^ (-(σ + t * I)) • f (σ + t * I)‖ = x ^ (-σ) * ‖f (σ + t * I)‖ := by
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hx]
    simp
  calc (1 / (2 * π)) * ‖∫ y : ℝ, (x : ℂ) ^ (-(σ + y * I)) • f (σ + y * I)‖
      ≤ (1 / (2 * π)) * ∫ y : ℝ, ‖(x : ℂ) ^ (-(σ + y * I)) • f (σ + y * I)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = x ^ (-σ) / (2 * π) * ∫ t : ℝ, ‖f (σ + t * I)‖ := by
        simp_rw [hnorm, integral_const_mul]
        ring

/-- **Shifting a Mellin inversion contour across singularities.** Let `σ₀ ≤ σ₁` and `x ≥ 0`.
Suppose `f` is analytic on `σ₀ ≤ Re z ≤ σ₁` away from a finite set `S` contained in
`σ₀ < Re z < σ₁`, and vertically integrable on `Re z = σ₀` and `Re z = σ₁`. If the horizontal
segment integrals of `z ↦ x^{-z} f(z)` at heights `±T` tend to `0` as `T → +∞`, then
`mellinInv σ₁ f x - mellinInv σ₀ f x` equals the sum of the residues of `z ↦ x^{-z} f(z)` over
`S`. -/
theorem mellinInv_sub_mellinInv_eq_sum_residue
    {f : ℂ → ℂ} {S : Finset ℂ} {σ₀ σ₁ x : ℝ} (hσ : σ₀ ≤ σ₁) (hx : 0 ≤ x)
    (hf : ∀ z : ℂ, z.re ∈ Icc σ₀ σ₁ → z ∉ S → AnalyticAt ℂ f z)
    (hS : ∀ s ∈ S, s.re ∈ Ioo σ₀ σ₁)
    (hint₀ : VerticalIntegrable f σ₀) (hint₁ : VerticalIntegrable f σ₁)
    (hbot : Tendsto
      (fun T : ℝ ↦ ∫ u : ℝ in σ₀..σ₁, (x : ℂ) ^ (-((u : ℂ) - T * I)) * f (u - T * I))
      atTop (𝓝 0))
    (htop : Tendsto
      (fun T : ℝ ↦ ∫ u : ℝ in σ₀..σ₁, (x : ℂ) ^ (-((u : ℂ) + T * I)) * f (u + T * I))
      atTop (𝓝 0)) :
    mellinInv σ₁ f x - mellinInv σ₀ f x =
      ∑ s ∈ S, Contour.residue (fun z ↦ (x : ℂ) ^ (-z) * f z) s := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hx_slit : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hx
  have hcpow (z : ℂ) : AnalyticAt ℂ (fun w : ℂ ↦ (x : ℂ) ^ (-w)) z :=
    analyticAt_const.cpow (by fun_prop) hx_slit
  have hbot' : Tendsto
      (fun T : ℝ ↦ ∫ u : ℝ in σ₀..σ₁, (x : ℂ) ^ (-((u : ℂ) + T * I)) * f (u + T * I))
      atBot (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_neg, neg_mul, sub_neg_eq_add] using
      hbot.comp tendsto_neg_atBot_atTop
  have hshift := Contour.integral_vertical_sub_eq_two_pi_mul_sum_residue
    (fun z ↦ (x : ℂ) ^ (-z) * f z) hσ S hS
    (fun z hz ↦ ((hcpow z).mul (hf z hz.1 hz.2)).continuousAt.continuousWithinAt)
    (fun z hz ↦ ((hcpow z).mul
      (hf z (Ioo_subset_Icc_self hz.1) hz.2)).differentiableAt.differentiableWithinAt)
    (by simpa only [smul_eq_mul] using hint₁.integrable_cpow_smul hx)
    (by simpa only [smul_eq_mul] using hint₀.integrable_cpow_smul hx)
    htop hbot'
  rw [mellinInv, mellinInv, ← smul_sub, real_smul]
  simp only [smul_eq_mul, hshift]
  push_cast
  field_simp [pi_ne_zero]

/-- **Shifting a Mellin inversion contour under uniform horizontal decay.** If `‖f(u ± i T)‖ ≤ B T`
on `u ∈ [σ₀, σ₁]` eventually as `T → +∞` with `B T → 0`, then for `x ≥ 0` the horizontal segment
integrals vanish and
`mellinInv σ₁ f x = mellinInv σ₀ f x + ∑ s ∈ S, residue (fun z ↦ x^{-z} f z) s`. -/
theorem mellinInv_eq_mellinInv_add_sum_residue_of_norm_le
    {f : ℂ → ℂ} {S : Finset ℂ} {σ₀ σ₁ x : ℝ} {B : ℝ → ℝ} (hσ : σ₀ ≤ σ₁) (hx : 0 ≤ x)
    (hf : ∀ z : ℂ, z.re ∈ Icc σ₀ σ₁ → z ∉ S → AnalyticAt ℂ f z)
    (hS : ∀ s ∈ S, s.re ∈ Ioo σ₀ σ₁)
    (hint₀ : VerticalIntegrable f σ₀) (hint₁ : VerticalIntegrable f σ₁)
    (hB : Tendsto B atTop (𝓝 0))
    (hbound : ∀ᶠ (T : ℝ) in atTop, ∀ u ∈ Icc σ₀ σ₁,
      ‖f ((u : ℂ) + T * I)‖ ≤ B T ∧ ‖f ((u : ℂ) - T * I)‖ ≤ B T) :
    mellinInv σ₁ f x =
      mellinInv σ₀ f x + ∑ s ∈ S, Contour.residue (fun z ↦ (x : ℂ) ^ (-z) * f z) s := by
  set M : ℝ := max (x ^ (-σ₀)) (x ^ (-σ₁))
  have hM0 : 0 ≤ M := le_max_of_le_left (Real.rpow_nonneg hx _)
  have hcpow {z : ℂ} (hre : z.re ∈ Icc σ₀ σ₁) (him : z.im ≠ 0) : ‖(x : ℂ) ^ (-z)‖ ≤ M := by
    rcases hx.eq_or_lt with rfl | hx
    · have hne : -z ≠ 0 := fun h ↦ him (by simpa using congrArg im h)
      simpa [zero_cpow hne] using hM0
    · rw [norm_cpow_eq_rpow_re_of_pos hx, neg_re]
      rcases le_or_gt 1 x with hx1 | hx1
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hre.1)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le (neg_le_neg hre.2)).trans
          (le_max_right _ _)
  have hseg {s : ℝ → ℂ} (hre : ∀ T u : ℝ, ((u : ℂ) + s T).re = u)
      (him : ∀ᶠ T in atTop, ∀ u : ℝ, ((u : ℂ) + s T).im ≠ 0)
      (hg : ∀ᶠ T in atTop, ∀ u ∈ Icc σ₀ σ₁, ‖f ((u : ℂ) + s T)‖ ≤ B T) :
      Tendsto (fun T : ℝ ↦ ∫ u : ℝ in σ₀..σ₁,
        (x : ℂ) ^ (-((u : ℂ) + s T)) * f ((u : ℂ) + s T)) atTop (𝓝 0) :=
    intervalIntegral.tendsto_integral_nhds_zero_of_ae_norm_le (by simpa using hB.const_mul M) <|
      (him.and hg).mono fun T ⟨hTim, hTB⟩ ↦ Eventually.of_forall fun u hu ↦ by
        have hu' : u ∈ Icc σ₀ σ₁ := Ioc_subset_Icc_self (by rwa [uIoc_of_le hσ] at hu)
        rw [norm_mul]
        exact mul_le_mul (hcpow (by simpa [hre T u] using hu') (hTim u)) (hTB u hu')
          (norm_nonneg _) hM0
  rw [← sub_eq_iff_eq_add']
  refine mellinInv_sub_mellinInv_eq_sum_residue hσ hx hf hS hint₀ hint₁ ?_ ?_
  · simpa only [sub_eq_add_neg] using hseg (s := fun T ↦ -(T * I)) (by simp)
      ((eventually_ne_atTop (0 : ℝ)).mono fun T hT u ↦ by simpa using hT)
      (hbound.mono fun T hT u hu ↦ (hT u hu).2)
  · exact hseg (s := fun T ↦ T * I) (by simp)
      ((eventually_ne_atTop (0 : ℝ)).mono fun T hT u ↦ by simpa using hT)
      (hbound.mono fun T hT u hu ↦ (hT u hu).1)

/-- The all-order Perron kernel is integrable and its full-line L¹ norm is bounded by the
mixed square-root majorant determined by its first and last factors.

The positive margins `a` and `b` bound `|c|` and `|c + j|` from below. Every intermediate real
factor has absolute value at least one, so discarding those factors only increases the bound.
The real part `c` may be positive or negative. For `j = 1` the intermediate condition is empty,
and every line away from `0` and `-1` admits such margins. Zero input is included.

Keeping both margins separate preserves unequal majorants; taking their minimum gives a
scaled Cauchy majorant useful when the vertical line moves outwards. -/
theorem integrable_and_integral_norm_cpow_div_ascPochhammer_le
    (j : ℕ) (hj : 1 ≤ j) {x c a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hac : a ≤ |c|) (hbc : b ≤ |c + j|)
    (hmid : ∀ k : ℕ, 0 < k → k < j → 1 ≤ |c + k|) :
    Integrable (fun t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + t * I) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) ∧
    (∫ t : ℝ, ‖(x : ℂ) ^ ((c : ℂ) + t * I) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)‖) ≤
      x ^ c * ∫ t : ℝ, 1 /
        (Real.sqrt (a ^ 2 + t ^ 2) * Real.sqrt (b ^ 2 + t ^ 2)) := by
  have hc : c ≠ 0 := abs_pos.mp (ha.trans_le hac)
  have hden (t : ℝ) : Real.sqrt (a ^ 2 + t ^ 2) * Real.sqrt (b ^ 2 + t ^ 2) ≤
      ‖(ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)‖ :=
    (mul_le_mul (Complex.sqrt_sq_add_sq_le_norm_add_mul_I ha.le hac)
      (Complex.sqrt_sq_add_sq_le_norm_add_mul_I hb.le hbc)
      (Real.sqrt_nonneg _) (norm_nonneg _)).trans
        (norm_endpoints_le_norm_ascPochhammer_eval j hj c t hmid)
  have hne (t : ℝ) : (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) ≠ 0 := by
    apply norm_pos_iff.mp
    exact lt_of_lt_of_le (by positivity) (hden t)
  rcases hx.eq_or_lt with rfl | hx
  · have hz (t : ℝ) : (c : ℂ) + t * I ≠ 0 := by
      intro h
      exact hc (by simpa using congrArg Complex.re h)
    simp only [Complex.ofReal_zero, Complex.zero_cpow (hz _), zero_div, norm_zero,
      integral_zero, Real.zero_rpow hc, zero_mul]
    exact ⟨integrable_zero ℝ ℂ volume, le_rfl⟩
  have hmajor := (integrable_one_div_sqrt_mul_sqrt_iff.2 ⟨ha.ne', hb.ne'⟩).const_mul (x ^ c)
  have hcont : Continuous (fun t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + t * I) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) :=
    (Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hx.ne'))).div
      ((Polynomial.continuous _).comp (by fun_prop)) hne
  have hpoint (t : ℝ) : ‖(x : ℂ) ^ ((c : ℂ) + t * I) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)‖ ≤
      x ^ c * (1 / (Real.sqrt (a ^ 2 + t ^ 2) * Real.sqrt (b ^ 2 + t ^ 2))) := by
    rw [norm_div, norm_cpow_eq_rpow_re_of_pos hx]
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (by positivity) (hden t)
  have hint := hmajor.mono' hcont.aestronglyMeasurable (Eventually.of_forall hpoint)
  refine ⟨hint, ?_⟩
  simpa only [integral_const_mul] using
    integral_mono hint.norm hmajor hpoint

/-- The order-`j` Perron kernel is absolutely integrable on each positive vertical line
for a nonnegative real base and `j ≥ 1`. -/
theorem integrable_cpow_div_ascPochhammer (j : ℕ) (hj : 1 ≤ j) {c x : ℝ}
    (hc : 0 < c) (hx : 0 ≤ x) :
    Integrable (fun t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + t * I) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) := by
  refine (integrable_and_integral_norm_cpow_div_ascPochhammer_le j hj hx hc
    (by positivity : 0 < c + (j : ℝ)) (le_abs_self c) (le_abs_self _) ?_).1
  intro k hk _
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact (by linarith : 1 ≤ c + (k : ℝ)).trans (le_abs_self _)

/-- For `j ≥ 1`, the inverse Mellin transform of `1 / (s(s+1)⋯(s+j))` on
`Re s = c > 0` is the continuous cutoff `(max (1 - x) 0)^j / j!` at `x > 0`. -/
theorem mellinInv_inv_ascPochhammer (j : ℕ) (hj : 1 ≤ j) {c x : ℝ}
    (hc : 0 < c) (hx : 0 < x) :
    mellinInv c (fun s : ℂ ↦ ((ascPochhammer ℂ (j + 1)).eval s)⁻¹) x =
      ((max (1 - x) 0 : ℝ) : ℂ) ^ j / (j.factorial : ℂ) := by
  let f : ℝ → ℂ := fun u ↦ ((max (1 - u) 0 : ℝ) : ℂ) ^ j / (j.factorial : ℂ)
  have hm (t : ℝ) : mellin f ((c : ℂ) + t * I) =
      ((ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I))⁻¹ :=
    (hasMellin_max_one_sub_pow_div_factorial j hj (by simpa using hc)).2
  have hv : VerticalIntegrable (mellin f) c := by
    simpa only [VerticalIntegrable, hm, ofReal_one, one_cpow, one_div] using
      integrable_cpow_div_ascPochhammer j hj (x := 1) hc zero_le_one
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have h := mellinInv_mellin_eq c f hx
    (hasMellin_max_one_sub_pow_div_factorial j hj (by simpa using hc)).1 hv hf.continuousAt
  simpa only [mellinInv, hm] using h

/-- Splitting off the two endpoints of the Pochhammer denominator expresses the kernel
as a difference of two lower-order kernels, one shifted by `1`. -/
theorem cpow_div_ascPochhammer_succ (n : ℕ) (hn : 0 < n) (x : ℂ) {s : ℂ}
    (hs : 0 < s.re) :
    x ^ s / (ascPochhammer ℂ (n + 1)).eval s = (n : ℂ)⁻¹ *
      (x ^ s / (ascPochhammer ℂ n).eval s -
        x⁻¹ * (x ^ (s + 1) / (ascPochhammer ℂ n).eval (s + 1))) := by
  by_cases hx : x = 0
  · subst x
    have hs₁ : 0 < (s + 1).re := by
      rw [add_re, one_re]
      positivity
    simp [zero_cpow (ne_zero_of_re_pos hs), zero_cpow (ne_zero_of_re_pos hs₁)]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hD : (ascPochhammer ℂ (n + 1)).eval s ≠ 0 := by
    intro h
    obtain ⟨k, _, hk⟩ := (ascPochhammer_eval_eq_zero_iff _ _).mp h
    have hkRe : (k : ℝ) = -s.re := by simpa using congrArg Complex.re hk
    have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith only [hkRe, hk₀, hs]
  have hright : x ^ s / (ascPochhammer ℂ n).eval s =
      x ^ s * (s + n) / (ascPochhammer ℂ (n + 1)).eval s := by
    apply (eq_div_iff hD).mpr
    have hA := left_ne_zero_of_mul (ascPochhammer_succ_eval n s ▸ hD)
    rw [ascPochhammer_succ_eval, ← mul_assoc, div_mul_cancel₀ _ hA]
  have hleftEval : (ascPochhammer ℂ (n + 1)).eval s =
      s * (ascPochhammer ℂ n).eval (s + 1) := by
    simp only [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
  have hleft : x ^ s / (ascPochhammer ℂ n).eval (s + 1) =
      x ^ s * s / (ascPochhammer ℂ (n + 1)).eval s := by
    apply (eq_div_iff hD).mpr
    have hB := right_ne_zero_of_mul (hleftEval ▸ hD)
    rw [hleftEval, mul_comm s, ← mul_assoc, div_mul_cancel₀ _ hB]
  have hShift : x⁻¹ * (x ^ (s + 1) / (ascPochhammer ℂ n).eval (s + 1)) =
      x ^ s / (ascPochhammer ℂ n).eval (s + 1) := by
    rw [cpow_add_one_of_ne_zero hx, mul_comm (x ^ s) x, ← mul_div_assoc,
      inv_mul_cancel_left₀ hx]
  have hnum : x ^ s * (s + n) - x ^ s * s = (n : ℂ) * x ^ s := by ring
  rw [hShift, hright, hleft, ← sub_div, hnum]
  rw [← mul_div_assoc, inv_mul_cancel_left₀ hnC]

/-- The order-`j` Perron kernel has size `|t|⁻ᵈ`, where `d = j + 1`, uniformly when its real
part ranges over a bounded set. The Pochhammer denominator is `s(s + 1)⋯(s + j)`.

Empty and nonclosed sets of real parts are allowed, including real parts through the poles.
The estimate holds in both height directions. At `j = 0` it gives decay of order `|t|⁻¹`,
which does not imply absolute convergence of the vertical integral. -/
theorem isTheta_cpow_div_ascPochhammer (j : ℕ) {x : ℝ} (hx : 0 < x)
    {K : Set ℝ} (hK : Bornology.IsBounded K) :
    (fun q : ℝ × ℝ ↦ (x : ℂ) ^ ((q.1 : ℂ) + q.2 * I) /
      (ascPochhammer ℂ (j + 1)).eval ((q.1 : ℂ) + q.2 * I))
      =Θ[𝓟 K ×ˢ (atBot ⊔ atTop)] ((fun t : ℝ ↦ 1 / t ^ (j + 1)) ∘ Prod.snd) := by
  set l : Filter (ℝ × ℝ) := 𝓟 (closure K) ×ˢ (atBot ⊔ atTop) with hl
  have hc : ∀ c : ℂ, (fun _ : ℝ × ℝ ↦ c) =o[l] Prod.snd := by
    intro c
    rw [hl, Filter.prod_sup, isLittleO_sup]
    exact ⟨(isLittleO_const_id_atBot c).comp_tendsto tendsto_snd,
      (isLittleO_const_id_atTop c).comp_tendsto tendsto_snd⟩
  have hs : (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + q.2 * I) =Θ[l] Prod.snd := by
    refine IsLittleO.add_isTheta ?_ (IsTheta.of_norm_eventuallyEq_norm (by simp))
    exact ((continuous_ofReal.continuousOn.isBigO_principal hK.isCompact_closure
      (by norm_num : ‖(1 : ℂ)‖ ≠ 0)).comp_tendsto tendsto_fst).trans_isLittleO (hc 1)
  have hesc : Tendsto (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + q.2 * I) l
      (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    apply hs.tendsto_norm_atTop_iff.mpr
    rw [hl, Filter.prod_sup, tendsto_sup]
    exact ⟨tendsto_abs_atBot_atTop.comp tendsto_snd,
      tendsto_abs_atTop_atTop.comp tendsto_snd⟩
  have hp := ((ascPochhammer ℂ (j + 1)).isEquivalent_cobounded_leading_monomial
    |>.comp_tendsto hesc).isTheta
  simp only [(monic_ascPochhammer ℂ (j + 1)).leadingCoeff, ascPochhammer_natDegree,
    one_mul, Function.comp_def] at hp
  have hn : (fun q : ℝ × ℝ ↦ (x : ℂ) ^ ((q.1 : ℂ) + q.2 * I)) =Θ[l]
      (fun _ ↦ (1 : ℝ)) := by
    apply isTheta_norm_left.mp
    have hcont : ContinuousOn (fun σ : ℝ ↦ |x| ^ σ) (closure K) :=
      continuousOn_const.rpow continuousOn_id fun _ _ ↦ Or.inl (ne_of_gt (abs_pos.mpr hx.ne'))
    simpa [norm_cpow_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), arg_ofReal_of_nonneg hx.le] using!
      (hcont.isTheta_principal hK.isCompact_closure (by norm_num : ‖(1 : ℝ)‖ ≠ 0)
        (fun _ _ ↦ ne_of_gt (rpow_pos_of_pos (abs_pos.mpr hx.ne') _))).comp_tendsto
          tendsto_fst
  exact (hn.div (hp.trans (hs.pow (j + 1)))).mono
    (Filter.prod_mono (Filter.principal_mono.mpr subset_closure) le_rfl)

private lemma neg_contour_eq (σ y : ℝ) :
    ((-σ : ℝ) : ℂ) + (-y : ℝ) * I = -((σ : ℂ) + y * I) := by
  push_cast; ring

/-- Reflecting the integration variable `y ↦ -y` preserves integrability along a vertical
contour while matching `-(σ + i y)` with `(-σ) + i (-y)`. -/
theorem integrable_neg_add_mul_I_iff {E : Type*} [NormedAddCommGroup E]
    (F : ℂ → ℝ → E) (σ : ℝ) :
    Integrable (fun y : ℝ ↦ F (-((σ : ℂ) + y * I)) y) ↔
      Integrable (fun y : ℝ ↦ F (((-σ : ℝ) : ℂ) + y * I) (-y)) := by
  have hneg (y : ℝ) : -((σ : ℂ) + (-y : ℝ) * I) = ((-σ : ℝ) : ℂ) + y * I := by push_cast; ring
  exact ⟨fun h ↦ h.comp_neg.congr (Eventually.of_forall fun y ↦ by simp only [hneg]),
    fun h ↦ h.comp_neg.congr (Eventually.of_forall fun y ↦ by simp only [neg_contour_eq, neg_neg])⟩

/-- Reflecting the integration variable `y ↦ -y` in a vertical contour integral maps
`-(σ + i y)` to `(-σ) + i y`: `∫ y, F (-(σ + i y)) y = ∫ y, F ((-σ) + i y) (-y)`. -/
theorem integral_neg_add_mul_I {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℂ → ℝ → E) (σ : ℝ) :
    ∫ y : ℝ, F (-((σ : ℂ) + y * I)) y = ∫ y : ℝ, F (((-σ : ℝ) : ℂ) + y * I) (-y) := by
  conv_rhs => rw [← integral_neg_eq_self]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [neg_contour_eq, neg_neg])

/-- If `g : ℝ → E` is strongly measurable and satisfies
`‖g y‖ ≤ C (1 + |y|) ^ R e^{-α |y|}` almost everywhere, then `y ↦ w ^ (σ + i y) • g y` is
integrable on `ℝ` for every `σ : ℝ` and every `w : ℂ` with `|arg w| < α`. -/
theorem integrable_cpow_smul_of_norm_le_exp_neg_mul_abs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℝ → E} {α : ℝ} (hg_meas : AEStronglyMeasurable g)
    (hg_bound : ∃ C R : ℝ, ∀ᵐ y : ℝ, ‖g y‖ ≤ C * (1 + |y|) ^ R * Real.exp (-α * |y|))
    (σ : ℝ) {w : ℂ} (harg : |w.arg| < α) :
    Integrable fun y : ℝ ↦ w ^ ((σ : ℂ) + y * I) • g y := by
  rcases eq_or_ne w 0 with rfl | hw
  · refine (integrable_zero ℝ E volume).congr ?_
    have hne : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with y hy
    have hs : (σ : ℂ) + y * I ≠ 0 := fun h ↦ hy (by simpa using congrArg Complex.im h)
    simp [Complex.zero_cpow hs]
  obtain ⟨C, R, hg⟩ := hg_bound
  set δ : ℝ := α - |w.arg|
  have hδ : 0 < δ := sub_pos.2 harg
  refine ((integrable_one_add_abs_rpow_mul_exp_neg_mul_abs R hδ).const_mul
    (‖w‖ ^ σ * C)).mono'
    ((Continuous.const_cpow (by fun_prop) (Or.inl hw)).aestronglyMeasurable.smul hg_meas) ?_
  filter_upwards [hg] with y hgy
  have hpow :
      ‖w ^ ((σ : ℂ) + y * I)‖ ≤ ‖w‖ ^ σ * (1 + |y|) ^ (0 : ℝ) * Real.exp (|w.arg| * |y|) := by
    simpa using Complex.norm_cpow_le_rpow_mul_exp_abs_arg_mul_abs_im w ((σ : ℂ) + y * I)
  have hrate : (|w.arg| + -α) * |y| = -(δ * |y|) := by dsimp [δ]; ring
  rw [norm_smul]
  refine (mul_le_mul_one_add_abs_rpow_mul_exp (norm_nonneg _) (norm_nonneg _) hpow hgy).trans_eq ?_
  rw [zero_add, hrate, mul_assoc]

/-- Negated-exponent companion to `TauCeti.integrable_cpow_smul_of_norm_le_exp_neg_mul_abs`:
`y ↦ w ^ (-(σ + i y)) • g y` is integrable on `ℝ` whenever `|arg w| < α`. -/
theorem integrable_cpow_neg_smul_of_norm_le_exp_neg_mul_abs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℝ → E} {α : ℝ} (hg_meas : AEStronglyMeasurable g)
    (hg_bound : ∃ C R : ℝ, ∀ᵐ y : ℝ, ‖g y‖ ≤ C * (1 + |y|) ^ R * Real.exp (-α * |y|))
    (σ : ℝ) {w : ℂ} (harg : |w.arg| < α) :
    Integrable fun y : ℝ ↦ w ^ (-((σ : ℂ) + y * I)) • g y := by
  obtain ⟨C, R, hg⟩ := hg_bound
  exact (integrable_neg_add_mul_I_iff (fun s y ↦ w ^ s • g y) σ).mpr
    (integrable_cpow_smul_of_norm_le_exp_neg_mul_abs
      (hg_meas.comp_quasiMeasurePreserving
        (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving)
      ⟨C, R, ae_norm_neg_le_one_add_abs_rpow_mul_exp_neg_mul_abs hg⟩ (-σ) harg)

/-- **Differentiation under a Mellin–Barnes integral.** If `g : ℝ → E` is strongly measurable and
satisfies `‖g y‖ ≤ C (1 + |y|) ^ R e^{-α |y|}` almost everywhere, then
`w ↦ ∫ y : ℝ, w ^ (σ + i y) • g y` has complex derivative
`∫ y : ℝ, ((σ + i y) * w₀ ^ (σ + i y - 1)) • g y` at every `w₀ ∈ Complex.slitPlane` with
`|arg w₀| < α`. -/
theorem hasDerivAt_integral_cpow_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℝ → E} {α : ℝ} (hg_meas : AEStronglyMeasurable g)
    (hg_bound : ∃ C R : ℝ, ∀ᵐ y : ℝ, ‖g y‖ ≤ C * (1 + |y|) ^ R * Real.exp (-α * |y|))
    (σ : ℝ) {w₀ : ℂ} (hw₀ : w₀ ∈ slitPlane) (harg : |w₀.arg| < α) :
    HasDerivAt (fun w : ℂ ↦ ∫ y : ℝ, w ^ ((σ : ℂ) + y * I) • g y)
      (∫ y : ℝ, (((σ : ℂ) + y * I) * w₀ ^ ((σ : ℂ) + y * I - 1)) • g y) w₀ := by
  obtain ⟨C, R, hg⟩ := hg_bound
  obtain ⟨U, hU, r₀, r₁, α', hr₀, hα', hU_bounds⟩ :=
    Complex.exists_mem_nhds_slitPlane_norm_and_arg_lt hw₀ harg
  set δ : ℝ := α - α'
  have hδ : 0 < δ := sub_pos.2 hα'
  set M₁ : ℝ := max (r₀ ^ (σ - 1)) (r₁ ^ (σ - 1))
  set S : ℝ := max |σ| 1
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (fun y : ℝ ↦ w ^ ((σ : ℂ) + y * I) • g y) :=
    Filter.eventually_of_mem hU fun w hw ↦
      (Continuous.const_cpow (by fun_prop)
        (Or.inl (slitPlane_ne_zero (hU_bounds w hw).1))).aestronglyMeasurable.smul hg_meas
  have hF'_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ (((σ : ℂ) + y * I) * w₀ ^ ((σ : ℂ) + y * I - 1)) • g y) :=
    ((Continuous.mul (by fun_prop) (Continuous.const_cpow (by fun_prop)
      (Or.inl (slitPlane_ne_zero hw₀)))).aestronglyMeasurable).smul hg_meas
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (y : ℝ) ↦ w ^ ((σ : ℂ) + y * I) • g y)
    (F' := fun (w : ℂ) (y : ℝ) ↦ (((σ : ℂ) + y * I) * w ^ ((σ : ℂ) + y * I - 1)) • g y)
    (bound := fun y : ℝ ↦ S * M₁ * C * ((1 + |y|) ^ (R + 1) * Real.exp (-(δ * |y|))))
    hU hF_meas (integrable_cpow_smul_of_norm_le_exp_neg_mul_abs hg_meas ⟨C, R, hg⟩ σ harg)
    hF'_meas ?_ ((integrable_one_add_abs_rpow_mul_exp_neg_mul_abs (R + 1) hδ).const_mul _) ?_).2
  · filter_upwards [hg] with y hgy w hw
    obtain ⟨_, hw_lo, hw_hi, hw_arg⟩ := hU_bounds w hw
    exact Complex.norm_cpow_deriv_smul_le hr₀ hw_lo hw_hi hw_arg hgy
  · exact Eventually.of_forall fun y w hw ↦
      (Complex.hasStrictDerivAt_cpow_const (hU_bounds w hw).1).hasDerivAt.smul_const (g y)

/-- Negated-exponent companion to `TauCeti.hasDerivAt_integral_cpow_smul`:
`w ↦ ∫ y : ℝ, w ^ (-(σ + i y)) • g y` has complex derivative
`∫ y : ℝ, (-(σ + i y) * w₀ ^ (-(σ + i y) - 1)) • g y` at every `w₀ ∈ Complex.slitPlane` with
`|arg w₀| < α`. -/
theorem hasDerivAt_integral_cpow_neg_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℝ → E} {α : ℝ} (hg_meas : AEStronglyMeasurable g)
    (hg_bound : ∃ C R : ℝ, ∀ᵐ y : ℝ, ‖g y‖ ≤ C * (1 + |y|) ^ R * Real.exp (-α * |y|))
    (σ : ℝ) {w₀ : ℂ} (hw₀ : w₀ ∈ slitPlane) (harg : |w₀.arg| < α) :
    HasDerivAt (fun w : ℂ ↦ ∫ y : ℝ, w ^ (-((σ : ℂ) + y * I)) • g y)
      (∫ y : ℝ, (-((σ : ℂ) + y * I) * w₀ ^ (-((σ : ℂ) + y * I) - 1)) • g y) w₀ := by
  obtain ⟨C, R, hg⟩ := hg_bound
  have h := hasDerivAt_integral_cpow_smul
    (hg_meas.comp_quasiMeasurePreserving
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving)
    ⟨C, R, ae_norm_neg_le_one_add_abs_rpow_mul_exp_neg_mul_abs hg⟩ (-σ) hw₀ harg
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · exact integral_neg_add_mul_I (fun s y ↦ w ^ s • g y) σ
  · exact (integral_neg_add_mul_I (fun s y ↦ (s * w₀ ^ (s - 1)) • g y) σ).symm

/-- If `g : ℝ → E` is strongly measurable and satisfies
`‖g y‖ ≤ C (1 + |y|) ^ R e^{-α |y|}` almost everywhere, then `w ↦ ∫ y : ℝ, w ^ (σ + i y) • g y`
is complex differentiable on `{w : ℂ | w ∈ Complex.slitPlane ∧ |arg w| < α}`. -/
theorem differentiableOn_integral_cpow_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℝ → E} {α : ℝ} (hg_meas : AEStronglyMeasurable g)
    (hg_bound : ∃ C R : ℝ, ∀ᵐ y : ℝ, ‖g y‖ ≤ C * (1 + |y|) ^ R * Real.exp (-α * |y|)) (σ : ℝ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∫ y : ℝ, w ^ ((σ : ℂ) + y * I) • g y)
      {w : ℂ | w ∈ slitPlane ∧ |w.arg| < α} :=
  fun _ hw ↦ (hasDerivAt_integral_cpow_smul hg_meas hg_bound σ
    hw.1 hw.2).differentiableAt.differentiableWithinAt

/-- If `g : ℝ → E` is strongly measurable and satisfies
`‖g y‖ ≤ C (1 + |y|) ^ R e^{-α |y|}` almost everywhere, then `w ↦ ∫ y : ℝ, w ^ (σ + i y) • g y`
is holomorphic on `{w : ℂ | w ∈ Complex.slitPlane ∧ |arg w| < α}`. -/
theorem analyticOnNhd_integral_cpow_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {g : ℝ → E} {α : ℝ} (hg_meas : AEStronglyMeasurable g)
    (hg_bound : ∃ C R : ℝ, ∀ᵐ y : ℝ, ‖g y‖ ≤ C * (1 + |y|) ^ R * Real.exp (-α * |y|)) (σ : ℝ) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ∫ y : ℝ, w ^ ((σ : ℂ) + y * I) • g y)
      {w : ℂ | w ∈ slitPlane ∧ |w.arg| < α} :=
  (differentiableOn_integral_cpow_smul hg_meas hg_bound σ).analyticOnNhd
    (isOpen_slitPlane_inter_abs_arg_lt α)

/-- Negated-exponent companion to `TauCeti.differentiableOn_integral_cpow_smul`:
`w ↦ ∫ y : ℝ, w ^ (-(σ + i y)) • g y` is complex differentiable on
`{w : ℂ | w ∈ Complex.slitPlane ∧ |arg w| < α}`. -/
theorem differentiableOn_integral_cpow_neg_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℝ → E} {α : ℝ} (hg_meas : AEStronglyMeasurable g)
    (hg_bound : ∃ C R : ℝ, ∀ᵐ y : ℝ, ‖g y‖ ≤ C * (1 + |y|) ^ R * Real.exp (-α * |y|)) (σ : ℝ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∫ y : ℝ, w ^ (-((σ : ℂ) + y * I)) • g y)
      {w : ℂ | w ∈ slitPlane ∧ |w.arg| < α} :=
  fun _ hw ↦ (hasDerivAt_integral_cpow_neg_smul hg_meas hg_bound σ
    hw.1 hw.2).differentiableAt.differentiableWithinAt

/-- Negated-exponent companion to `TauCeti.analyticOnNhd_integral_cpow_smul`:
`w ↦ ∫ y : ℝ, w ^ (-(σ + i y)) • g y` is holomorphic on
`{w : ℂ | w ∈ Complex.slitPlane ∧ |arg w| < α}`. -/
theorem analyticOnNhd_integral_cpow_neg_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {g : ℝ → E} {α : ℝ} (hg_meas : AEStronglyMeasurable g)
    (hg_bound : ∃ C R : ℝ, ∀ᵐ y : ℝ, ‖g y‖ ≤ C * (1 + |y|) ^ R * Real.exp (-α * |y|)) (σ : ℝ) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ∫ y : ℝ, w ^ (-((σ : ℂ) + y * I)) • g y)
      {w : ℂ | w ∈ slitPlane ∧ |w.arg| < α} :=
  (differentiableOn_integral_cpow_neg_smul hg_meas hg_bound σ).analyticOnNhd
    (isOpen_slitPlane_inter_abs_arg_lt α)

section RiemannLebesgue

open scoped FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The Riemann–Lebesgue estimate for Mellin inversion.** Along any filter on which `x > 0`
eventually and `log x` leaves every compact set, `mellinInv σ G x = o(x^{-σ})`. No hypothesis on
`G` is needed: if `G` is not integrable on the line `Re z = σ`, then `mellinInv σ G x = 0` for
every `x > 0`, so the estimate holds trivially. -/
theorem mellinInv_isLittleO_of_tendsto_log (G : ℂ → E) (σ : ℝ) {l : Filter ℝ}
    (hpos : ∀ᶠ x in l, 0 < x) (hlog : Tendsto Real.log l (cocompact ℝ)) :
    (fun x => mellinInv σ G x) =o[l] fun x => x ^ (-σ) := by
  set g : ℝ → E := fun y => G (σ + 2 * π * y * I)
  have hu : Tendsto (fun x => 𝓕 g (Real.log x)) l (𝓝 0) :=
    (Real.zero_at_infty_fourier g).comp hlog
  have heq : (fun x => mellinInv σ G x) =ᶠ[l]
      fun x => ((x ^ (-σ) : ℝ) : ℂ) • 𝓕 g (Real.log x) := by
    filter_upwards [hpos] with x hx
    rw [mellinInv_eq_fourierInv σ G hx, Real.fourierInv_eq_fourier_neg, neg_neg, ofReal_cpow hx.le,
      ofReal_neg]
  have h : (fun x => mellinInv σ G x) =o[l] fun x => ((x ^ (-σ) : ℝ) : ℂ) := by
    refine IsLittleO.congr' ?_ heq.symm EventuallyEq.rfl
    simpa using (isBigO_refl (fun x : ℝ => ((x ^ (-σ) : ℝ) : ℂ)) l).smul_isLittleO
      ((isLittleO_one_iff ℂ).2 hu)
  refine isLittleO_norm_right.mp ?_
  simpa only [norm_real] using isLittleO_norm_right.mpr h

/-- DLMF 2.5.7: `mellinInv σ G x = o(x^{-σ})` as `x → 0+`. -/
theorem mellinInv_isLittleO_nhdsGT_zero (G : ℂ → E) (σ : ℝ) :
    (fun x => mellinInv σ G x) =o[𝓝[>] 0] fun x => x ^ (-σ) :=
  mellinInv_isLittleO_of_tendsto_log G σ self_mem_nhdsWithin
    (Real.tendsto_log_nhdsGT_zero.mono_right atBot_le_cocompact)

/-- `mellinInv σ G x = o(x^{-σ})` as `x → +∞`, the estimate after a shift of the line of Mellin
inversion to the right. -/
theorem mellinInv_isLittleO_atTop (G : ℂ → E) (σ : ℝ) :
    (fun x => mellinInv σ G x) =o[atTop] fun x => x ^ (-σ) :=
  mellinInv_isLittleO_of_tendsto_log G σ (eventually_gt_atTop 0)
    (Real.tendsto_log_atTop.mono_right atTop_le_cocompact)

end RiemannLebesgue

section MellinOfMellinInv

open scoped FourierTransform

/-- A function continuous at every point of the vertical line `re s = σ` and dominated there by an
integrable function of `im s` is integrable on that line. -/
theorem verticalIntegrable_of_norm_le {E : Type*} [NormedAddCommGroup E] {G : ℂ → E}
    {φ : ℝ → ℝ} {σ : ℝ} (hG : ∀ s : ℂ, s.re = σ → ContinuousAt G s) (hφ : Integrable φ)
    (hGφ : ∀ s : ℂ, s.re = σ → ‖G s‖ ≤ φ s.im) : VerticalIntegrable G σ :=
  hφ.mono' (continuous_comp_ofReal_add_mul_I fun _ => hG _ (by simp)).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by simpa using hGφ (σ + t * I) (by simp))

/-- The Mellin inverse of a function integrable on a vertical line is continuous on `(0, ∞)`. -/
theorem continuousOn_mellinInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : ℂ → E} {σ : ℝ} (hG : VerticalIntegrable G σ) :
    ContinuousOn (mellinInv σ G) (Ioi 0) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have hfi := (hG.integrable_two_pi_mul).continuous_fourierInv
  refine ContinuousAt.congr ?_ (eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦
    (mellinInv_eq_fourierInv σ G hy).symm)
  refine ContinuousAt.smul ?_ (hfi.continuousAt.comp (Real.continuousAt_log hx.ne').neg)
  exact continuous_ofReal.continuousAt.cpow continuousAt_const (ofReal_mem_slitPlane.2 hx)

/-- **Mellin inversion, the other way round.** If `G` is integrable on the vertical line
`re s = σ`, continuous along it at `s`, and the Mellin transform of its Mellin inverse converges
absolutely at `σ`, then that Mellin transform recovers `G` at `s`. Mathlib's
`mellinInv_mellin_eq` is the inversion in the opposite order. -/
theorem mellin_mellinInv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {σ : ℝ} {G : ℂ → E} {s : ℂ} (hs : s.re = σ)
    (hG : VerticalIntegrable G σ) (hGs : ContinuousAt (fun t : ℝ ↦ G (σ + t * I)) s.im)
    (hconv : MellinConvergent (mellinInv σ G) σ) :
    mellin (mellinInv σ G) s = G s := by
  set g : ℝ → E := fun y ↦ G (σ + 2 * π * y * I)
  have hg : Integrable g := hG.integrable_two_pi_mul
  -- On a logarithmic scale, the Mellin inverse is the Fourier transform of `g`.
  have hkey (x : ℝ) : 𝓕 g x = Real.exp (σ * x) • mellinInv σ G (Real.exp x) := by
    rw [mellinInv_eq_fourierInv σ G (Real.exp_pos x)]
    simp [g, Real.fourierInv_eq_fourier_neg, -ofReal_exp, ← ofReal_neg, ofReal_exp_cpow_smul,
      smul_smul, ← Real.exp_add]
  have hFg : Integrable (𝓕 g) := by
    refine ((integrable_comp_exp _).2 hconv).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [hkey, ← ofReal_one, ← ofReal_sub, ofReal_exp_cpow_smul, smul_smul, ← Real.exp_add]
    ring_nf
  have hgc : ContinuousAt g (s.im / (2 * π)) := by
    have : g = (fun t : ℝ ↦ G (σ + t * I)) ∘ fun y ↦ 2 * π * y := by
      funext y; simp [g, mul_assoc]
    rw [this]
    exact hGs.comp_of_eq (by fun_prop) (by field_simp)
  calc mellin (mellinInv σ G) s = 𝓕 (𝓕⁻ g) (s.im / (2 * π)) := by
        rw [mellin_eq_fourier]
        refine congrArg (fun f : ℝ → E ↦ 𝓕 f (s.im / (2 * π))) (funext fun u ↦ ?_)
        rw [Real.fourierInv_eq_fourier_neg, hkey, hs]
        ring_nf
    _ = g (s.im / (2 * π)) := hg.fourier_fourierInv_eq hFg hgc
    _ = G s := by
        have h2π : (2 * π : ℂ) * ((s.im / (2 * π) : ℝ) : ℂ) = s.im := by
          push_cast
          field_simp
        simp only [g, h2π, ← hs, re_add_im]

/-- The Mellin–Barnes integral `(2πi)⁻¹ ∫_{re s = σ} Z^{s + c} G(s) ds`, written as an integral
over `im s`, is `Z^c` times the Mellin inverse of `G` on the line `re s = σ` at `Z⁻¹`, for
`Z > 0`. -/
theorem integral_cpow_add_mul_eq_mellinInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : ℂ → E) (σ c : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    (2 * π)⁻¹ • ∫ t : ℝ, (Z : ℂ) ^ ((σ : ℂ) + t * I + c) • G (σ + t * I) =
      (Z : ℂ) ^ (c : ℂ) • mellinInv σ G Z⁻¹ := by
  have harg : (Z : ℂ).arg ≠ π := by simp [arg_ofReal_of_nonneg hZ.le, Real.pi_ne_zero.symm]
  have hpt (t : ℝ) : (Z : ℂ) ^ ((σ : ℂ) + t * I + c) • G (σ + t * I) =
      (Z : ℂ) ^ (c : ℂ) • ((((Z⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I))) • G (σ + t * I)) := by
    simp [smul_smul, cpow_add _ _ (ofReal_ne_zero.2 hZ.ne'), inv_cpow _ _ harg, cpow_neg,
      mul_comm]
  simp_rw [hpt, integral_smul, mellinInv, one_div]
  rw [smul_comm]

/-- Growth of a Mellin–Barnes integral at infinity bounds its Mellin inverse at `0`: if
`(2πi)⁻¹ ∫_{re s = σ} Z^{s + c} G(s) ds = O(Z^{θ + c})` as `Z → ∞`, then the Mellin inverse of `G`
on the line `re s = σ` is `O(x^{-θ})` as `x → 0+`. -/
theorem mellinInv_isBigO_of_integral_cpow_add_mul_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {G : ℂ → E} {σ c θ : ℝ}
    (h : (fun Z : ℝ ↦ (2 * π)⁻¹ • ∫ t : ℝ, (Z : ℂ) ^ ((σ : ℂ) + t * I + c) • G (σ + t * I))
      =O[atTop] fun Z ↦ Z ^ (θ + c)) :
    mellinInv σ G =O[𝓝[>] 0] fun x ↦ x ^ (-θ) := by
  have hc : (fun x : ℝ ↦ (x : ℂ) ^ (c : ℂ)) =O[𝓝[>] 0] fun x ↦ x ^ c :=
    IsBigO.of_bound 1 (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ by
      rw [norm_cpow_eq_rpow_re_of_pos hx, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
      simp)
  refine ((hc.smul (h.comp_tendsto tendsto_inv_nhdsGT_zero)).congr' ?_ ?_)
  · filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Function.comp_apply]
    rw [integral_cpow_add_mul_eq_mellinInv G σ c (inv_pos.2 hx), inv_inv, smul_smul,
      ofReal_cpow_mul_ofReal_inv_cpow hx, one_smul]
  · filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Function.comp_apply, smul_eq_mul]
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
    ring_nf

end MellinOfMellinInv

/-- On a positive vertical line the integral of the order-`j` Perron kernel is
`2π` times the cutoff `max (1 - x⁻¹) 0 ^ j / j!` for `j ≥ 1` and `x ≥ 0`,
where the cutoff at `x = 0` is taken to be zero.
See Kedlaya, *Notes on analytic number theory*, Exercise 1.6.6. -/
theorem integral_cpow_div_ascPochhammer (j : ℕ) (hj : 1 ≤ j) {c x : ℝ}
    (hc : 0 < c) (hx : 0 ≤ x) :
    (∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + t * I) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) =
      ((2 * π : ℝ) : ℂ) *
        (if x = 0 then 0 else ((max (1 - x⁻¹) 0 ^ j / j.factorial : ℝ) : ℂ)) := by
  rcases hx.eq_or_lt with rfl | hx
  · have hs (t : ℝ) : (c : ℂ) + t * I ≠ 0 :=
      ne_zero_of_re_pos (by simpa using hc)
    rw [ite_eq_left (rfl : (0 : ℝ) = 0)]
    simp only [ofReal_zero, zero_cpow (hs _), zero_div, integral_zero, mul_zero]
  rw [ite_eq_right hx.ne', ofReal_div, ofReal_pow, ofReal_natCast]
  have h := integral_cpow_add_mul_eq_mellinInv
    (fun s : ℂ ↦ ((ascPochhammer ℂ (j + 1)).eval s)⁻¹) c 0 hx
  rw [mellinInv_inv_ascPochhammer j hj hc (inv_pos.mpr hx)] at h
  have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero pi_ne_zero
  apply (inv_mul_eq_iff_eq_mul₀ hπ).mp
  simpa only [ofReal_zero, add_zero, cpow_zero, Complex.real_smul, ofReal_inv, one_mul,
    smul_eq_mul, ← div_eq_mul_inv] using h

end TauCeti
