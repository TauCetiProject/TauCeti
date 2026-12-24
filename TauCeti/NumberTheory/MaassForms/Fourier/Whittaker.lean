/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MaassForms.Fourier.Mode
public import TauCeti.NumberTheory.MaassForms.SpectralParameter
import TauCeti.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.HermiteHadamard
import TauCeti.Analysis.SpecialFunctions.Bessel.K.SolutionSpace
import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.K
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Topology.LimUnder

/-!
# The Fourier–Whittaker expansion of a Maass form

Let `f` be a Maass form of level `N`, nebentypus `χ` and eigenvalue `λ`, let `σ ∈ SL₂(ℤ)`, and let
`w = cuspWidthGamma0 N σ` be the width of the cusp `σ ∞`. Write `e(t) = exp(2πit)`. The *allowed
frequencies* at that cusp are the real numbers `ν` with `e(ν) = cuspMultiplier χ σ`; they form a
coset `ν₀ + ℤ`, and are the integers at a regular cusp. At an allowed frequency `ν` the Fourier mode
`g_ν` of `f` (`TauCeti.MaassForms.fourierModeAt`) solves `g_ν'' = ((2πν/w)² - λ/y²) g_ν`. This file
proves that at an allowed frequency `ν ≠ 0` it is the decaying solution,

`g_ν(y) = 2 a(ν) √y K_μ(2π|ν|y/w)`, `μ² = 1/4 - λ`,

where `μ = besselOrder λ` is `i r` for `λ = 1/4 + r²` and real for an exceptional eigenvalue, and
defines the **Fourier coefficients** `a(ν)` of `f`. The Fourier expansion of `f` becomes the
**Fourier–Whittaker expansion**

`f(σ(x + iy)) = c(y) + 2 √y ∑_{ν ≠ 0} a(ν) K_μ(2π|ν|y/w) e(νx/w)`,

where `ν` runs over the allowed frequencies, and the constant term `c` occurs only at a regular
cusp. For a cusp form there is no constant term.

## Why the modes decay

Since the translates of the cusp strip `{0 ≤ x < w, y > w}` by `Γ₀(N)` are pairwise disjoint, the
integral of `|f|² dx dy / y²` over it is at most the integral over a fundamental domain, which is
finite. By the Cauchy–Schwarz inequality over a period, `∫_w^∞ |g_ν(y)|² y⁻² dy < ∞`. Let `ν ≠ 0` be
an allowed frequency. For large `y` the coefficient `(2πν/w)² - λ/y²` is nonnegative, so `|g_ν|²` is
convex there, and a convex function integrable against `y⁻²` is `O(y²)`. Hence `g_ν(y) = O(y)`,
which excludes the exponentially growing solutions of the equation.

## The coefficients

The coefficient `a(ν)` is defined without reference to Bessel functions, as the limit of
`√(|ν|/w) e^{2π|ν|y/w} g_ν(y)` as `y → ∞`. At an allowed frequency the limit exists, since
`K_μ(u) ~ √(π/(2u)) e^{-u}`, and it is additive in `f`. At `∞`, where the allowed frequencies are
the integers, the reflection `z ↦ -conj z` exchanges the coefficients of index `n` and `-n`, and the
coefficients of `z ↦ f (d z)` are `√d a(n / d)` for `d ∣ n`, and `0` otherwise.

## Main definitions

* `TauCeti.MaassForms.fourierCoefficientAt N σ f ν`: the Fourier coefficient at the cusp `σ ∞`.
* `TauCeti.MaassForms.fourierCoefficient f n`: the `n`-th Fourier coefficient at the cusp `∞`.

## Main results

* `TauCeti.MaassForms.IsMaassForm.integrableOn_norm_sq_fourierModeAt_div_sq`: every mode of a Maass
  form is square-integrable at infinity against `dy / y²`.
* `TauCeti.MaassForms.IsMaassForm.fourierModeAt_eq`: the modes at the nonzero allowed frequencies,
  with `TauCeti.MaassForms.fourierCoefficientAt_eq_of_eventually_eq` for the uniqueness of the
  coefficient.
* `TauCeti.MaassForms.IsMaassForm.tendsto_fourierCoefficientAt`: the limit formula for the
  coefficients at the allowed frequencies.
* `TauCeti.MaassForms.IsMaassForm.hasSum_fourierCoefficientAt`: the expansion of a Maass form at any
  cusp, with the special cases
  `TauCeti.MaassForms.IsMaassForm.hasSum_fourierCoefficientAt_of_isRegularCusp`,
  `TauCeti.MaassForms.IsMaassForm.hasSum_fourierCoefficientAt_of_constantTerm_eq_zero` and
  `TauCeti.MaassForms.IsMaassCuspForm.hasSum_fourierCoefficientAt` of a regular cusp, of a cusp
  without constant term, and of a cusp form.
* `TauCeti.MaassForms.IsMaassForm.fourierModeAt_one_eq`,
  `TauCeti.MaassForms.fourierCoefficient_eq_of_eventually_eq`,
  `TauCeti.MaassForms.IsMaassForm.tendsto_fourierCoefficient`: the modes, the uniqueness of the
  coefficients and their limit formula at `∞`.
* `TauCeti.MaassForms.IsMaassForm.hasSum_fourierCoefficient`,
  `TauCeti.MaassForms.IsMaassCuspForm.hasSum_fourierCoefficient`: the expansion at `∞`.
* `TauCeti.MaassForms.IsAutomorphic.fourierCoefficient_reflection`,
  `TauCeti.MaassForms.IsMaassForm.fourierCoefficient_comp_scaleGL_smul`: the coefficients of the
  reflection and of a dilate.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Graduate Studies in Mathematics
  **53**, AMS, 2002, Chapter 1 and §3.4 (the Fourier expansion of an automorphic form).
* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*, Ann. of
  Math. **184** (2016), §5, (5.6)–(5.7) (the normalization `2 √y a(n) K_{ir}(2π|n|y)`).
-/

public noncomputable section

open Complex UpperHalfPlane CongruenceSubgroup MeasureTheory Set Filter Topology Asymptotics
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Real InnerProductSpace

namespace TauCeti.MaassForms

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {σ : SL(2, ℤ)} {f g : ℍ → ℂ} {lam ν y : ℝ}

/-! ### Square-integrability in the cusp -/

/-- The square of a mode is at most the mean of `|f|²` over a period, by the Cauchy–Schwarz
inequality. -/
private theorem enorm_fourierModeAt_sq_le [NeZero N] (σ : SL(2, ℤ)) (f : ℍ → ℂ) (ν y : ℝ) :
    ‖fourierModeAt N σ f ν y‖ₑ ^ 2 ≤ ENNReal.ofReal (cuspWidthGamma0 N σ : ℝ)⁻¹ *
      ∫⁻ x in Ico (0 : ℝ) (cuspWidthGamma0 N σ), ‖f (σ • pt x y)‖ₑ ^ 2 := by
  set w : ℝ := (cuspWidthGamma0 N σ : ℝ) with hw
  have hw0 : 0 < w := Nat.cast_pos.mpr (cuspWidthGamma0_pos N σ)
  have hcs := MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero (S := univ)
    (μ := volume.restrict (Ioc 0 w))
    (g := fun x : ℝ ↦ cexp (-(2 * π * I * ν * x / w)) * f (σ • pt x y)) (by simp)
  have hexp (x : ℝ) : ‖cexp (-(2 * π * I * ν * x / w)) * f (σ • pt x y)‖ₑ =
      ‖f (σ • pt x y)‖ₑ := by
    have : -(2 * π * I * ν * x / w) = ((-(2 * π * ν * x / w) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [eNorm_mul, ← ofReal_norm, this, norm_exp_ofReal_mul_I, ENNReal.ofReal_one, one_mul]
  simp only [hexp, Measure.restrict_univ, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero] at hcs
  rw [fourierModeAt_def, ← ofReal_natCast, ← hw, intervalIntegral.integral_of_le hw0.le,
    eNorm_mul, mul_pow, restrict_Ico_eq_restrict_Ioc]
  refine (mul_le_mul_right hcs _).trans_eq ?_
  rw [← mul_assoc]
  congr 1
  rw [← ofReal_inv, ← ofReal_norm, norm_real, Real.norm_of_nonneg (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- **The modes of a Maass form are square-integrable at infinity**: for every frequency `ν`,
`∫_w^∞ |g_ν(y)|² y⁻² dy < ∞`, where `w` is the width of the cusp. -/
theorem IsMaassForm.integrableOn_norm_sq_fourierModeAt_div_sq [NeZero N]
    (hf : IsMaassForm N χ lam f) (σ : SL(2, ℤ)) (ν : ℝ) :
    IntegrableOn (fun y ↦ ‖fourierModeAt N σ f ν y‖ ^ 2 / y ^ 2)
      (Ioi (cuspWidthGamma0 N σ : ℝ)) := by
  set w : ℝ := (cuspWidthGamma0 N σ : ℝ)
  have hw0 : 0 < w := Nat.cast_pos.mpr (cuspWidthGamma0_pos N σ)
  have hcont : ContinuousOn (fun y ↦ ‖fourierModeAt N σ f ν y‖ ^ 2 / y ^ 2) (Ioi w) :=
    (((contDiffOn_fourierModeAt (fun z ↦ hf.isSmooth.contDiffAt 0 z) σ ν).continuousOn.mono
      (Ioi_subset_Ioi hw0.le)).norm.pow 2).div (by fun_prop)
      fun y hy ↦ pow_ne_zero 2 (hw0.trans hy).ne'
  refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
  have h := hf.isSquareIntegrable.lintegral_smul_pt_lt_top hf.isAutomorphic
    hf.continuous.aestronglyMeasurable σ
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := w⁻¹)) h)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y ↦ ?_
  rw [div_eq_inv_mul, eNorm_mul, eNorm_pow, eNorm_norm, ← ofReal_norm,
    Real.norm_of_nonneg (by positivity), mul_left_comm]
  gcongr
  exact enorm_fourierModeAt_sq_le σ f ν y

/-! ### The modes are Whittaker functions -/

/-- **The modes of nonzero frequency of a Maass form do not grow exponentially**: at a frequency
`ν ≠ 0` with `e(ν) = cuspMultiplier χ σ`, `g_ν(y) = O(y)` as `y → ∞`. -/
theorem IsMaassForm.isBigO_fourierModeAt [NeZero N] (hf : IsMaassForm N χ lam f)
    (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) (hν0 : ν ≠ 0) :
    fourierModeAt N σ f ν =O[atTop] fun y ↦ y := by
  set w : ℝ := (cuspWidthGamma0 N σ : ℝ) with hw
  have hw0 : 0 < w := Nat.cast_pos.mpr (cuspWidthGamma0_pos N σ)
  set G := fourierModeAt N σ f ν
  have hG : ContDiffOn ℝ 2 G (Ioi 0) :=
    contDiffOn_fourierModeAt (n := 2) (fun z ↦ hf.isSmooth.contDiffAt 2 z) σ ν
  have hG' : ContDiffOn ℝ 1 (deriv G) (Ioi 0) := hG.deriv_of_isOpen isOpen_Ioi (by norm_num)
  -- beyond some height the coefficient `(2πν/w)² - λ/y²` is nonnegative
  have hq : ∀ᶠ y : ℝ in atTop, 0 ≤ (2 * π * ν / w) ^ 2 - lam / y ^ 2 := by
    have h0 : Tendsto (fun y : ℝ ↦ lam / y ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have hpos : 0 < (2 * π * ν / w) ^ 2 := by positivity
    filter_upwards [h0.eventually_lt_const hpos] with y hy using (sub_pos.mpr hy).le
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hq
  set Y := max Y₀ w
  have hY : 0 < Y := hw0.trans_le (le_max_right _ _)
  have hsub : Ioi Y ⊆ Ioi 0 := Ioi_subset_Ioi hY.le
  have hconv : ConvexOn ℝ (Ici Y) fun y ↦ ‖G y‖ ^ 2 := by
    refine convexOn_norm_sq_of_hasDerivWithinAt2_nonneg (f' := deriv G) (f'' := deriv (deriv G))
      (convex_Ici Y) (hG.continuousOn.mono fun y hy ↦ hY.trans_le hy) ?_ ?_ ?_ <;>
      rw [interior_Ici] <;> intro y hy
    · exact ((hG.differentiableOn two_ne_zero).differentiableAt
        (Ioi_mem_nhds (hsub hy))).hasDerivAt.hasDerivWithinAt
    · exact ((hG'.differentiableOn one_ne_zero).differentiableAt
        (Ioi_mem_nhds (hsub hy))).hasDerivAt.hasDerivWithinAt
    · have hode := hf.deriv_deriv_fourierModeAt hν (hsub hy)
      have hsm : deriv (deriv G) y = ((2 * π * ν / w) ^ 2 - lam / y ^ 2 : ℝ) • G y := by
        rw [hode, real_smul, hw]
        push_cast
        rfl
      rw [hsm, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have := hY₀ y ((le_max_left _ _).trans (mem_Ioi.mp hy).le)
      positivity
  have h := hconv.isBigO_sq_of_integrableOn_div_sq
    ((hf.integrableOn_norm_sq_fourierModeAt_div_sq σ ν).mono_set
      (Ioi_subset_Ioi (le_max_right _ _)))
  exact ((h.congr_left fun y ↦ (norm_pow (G y) 2).symm).of_norm_left).of_pow two_ne_zero

/-- At a frequency `ν ≠ 0` with `e(ν) = cuspMultiplier χ σ`, the mode of a Maass form is a multiple
of `√y K_μ(2π|ν|y/w)`. -/
private theorem IsMaassForm.exists_fourierModeAt_eq [NeZero N] (hf : IsMaassForm N χ lam f)
    (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) (hν0 : ν ≠ 0) :
    ∃ α : ℂ, ∀ y : ℝ, 0 < y → fourierModeAt N σ f ν y =
      α * √y * positiveAxisBesselK (besselOrder lam) (2 * π * |ν| / cuspWidthGamma0 N σ * y) := by
  set w : ℝ := (cuspWidthGamma0 N σ : ℝ) with hw
  have hw0 : 0 < w := Nat.cast_pos.mpr (cuspWidthGamma0_pos N σ)
  have hc : 0 < 2 * π * |ν| / w := by positivity
  have hG : ContDiffOn ℝ 2 (fourierModeAt N σ f ν) (Ioi 0) :=
    contDiffOn_fourierModeAt (n := 2) (fun z ↦ hf.isSmooth.contDiffAt 2 z) σ ν
  have hG' : ContDiffOn ℝ 1 (deriv (fourierModeAt N σ f ν)) (Ioi 0) :=
    hG.deriv_of_isOpen isOpen_Ioi (by norm_num)
  refine exists_eqOn_mul_sqrt_mul_positiveAxisBesselK_of_deriv_deriv_eq_of_isBigO hc
    (hG.differentiableOn two_ne_zero) (hG'.differentiableOn one_ne_zero) (fun y hy ↦ ?_)
    (half_lt_self hc)
    ((hf.isBigO_fourierModeAt hν hν0).trans
      (by simpa using (isLittleO_pow_exp_pos_mul_atTop (k := 1) (half_pos hc)).isBigO))
  have habs : ((|ν| : ℝ) : ℂ) ^ 2 = (ν : ℂ) ^ 2 := by rw [← ofReal_pow, sq_abs, ofReal_pow]
  rw [hf.deriv_deriv_fourierModeAt hν hy, besselOrder_sq, ← ofReal_natCast, ← hw]
  push_cast
  rw [div_pow, div_pow, mul_pow _ ((|ν| : ℝ) : ℂ), habs]
  ring

/-! ### The Fourier coefficients -/

variable (N) in
/-- **The Fourier coefficient** `a(ν)` of `f` at the cusp `σ ∞`, for the real frequency `ν`: the
limit of `√(|ν|/w) e^{2π|ν|y/w} g_ν(y)` as `y → ∞`, where `g_ν = fourierModeAt N σ f ν` and `w` is
the width of the cusp. For a Maass form and an allowed frequency `ν` the limit exists
(`IsMaassForm.tendsto_fourierCoefficientAt`), and for `ν ≠ 0` it is the coefficient in
`g_ν(y) = 2 a(ν) √y K_μ(2π|ν|y/w)` (`IsMaassForm.fourierModeAt_eq`). If the limit does not exist,
the value is unspecified. At `ν = 0` it is `0`; the mode of frequency `0` is the constant term. -/
def fourierCoefficientAt (σ : SL(2, ℤ)) (f : ℍ → ℂ) (ν : ℝ) : ℂ :=
  limUnder atTop fun y : ℝ ↦ ((√(|ν| / cuspWidthGamma0 N σ) *
    Real.exp (2 * π * |ν| / cuspWidthGamma0 N σ * y) : ℝ) : ℂ) * fourierModeAt N σ f ν y

variable (N) in
theorem fourierCoefficientAt_def (σ : SL(2, ℤ)) (f : ℍ → ℂ) (ν : ℝ) :
    fourierCoefficientAt N σ f ν = limUnder atTop fun y : ℝ ↦
      ((√(|ν| / cuspWidthGamma0 N σ) *
        Real.exp (2 * π * |ν| / cuspWidthGamma0 N σ * y) : ℝ) : ℂ) * fourierModeAt N σ f ν y :=
  (rfl)

/-- The coefficient of frequency `0` is `0`. -/
@[simp]
theorem fourierCoefficientAt_zero_right (σ : SL(2, ℤ)) (f : ℍ → ℂ) :
    fourierCoefficientAt N σ f 0 = 0 := by
  rw [fourierCoefficientAt_def]
  simpa using (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop (α := ℝ))).limUnder_eq

@[simp]
theorem fourierCoefficientAt_zero_left (σ : SL(2, ℤ)) (ν : ℝ) :
    fourierCoefficientAt N σ 0 ν = 0 := by
  rw [fourierCoefficientAt_def]
  simpa using (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop (α := ℝ))).limUnder_eq

/-- The function `2 √y K_μ(2πty)` has coefficient `1`, by the leading asymptotic of `K_μ`. -/
private theorem tendsto_mul_sqrt_mul_positiveAxisBesselK (μ : ℂ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y : ℝ ↦ ((√t * Real.exp (2 * π * t * y) : ℝ) : ℂ) *
      (2 * √y * positiveAxisBesselK μ (2 * π * t * y))) atTop (𝓝 1) := by
  have hc : 0 < 2 * π * t := by positivity
  have hne : ∀ᶠ x : ℝ in atTop, ((√(π / (2 * x)) * Real.exp (-x) : ℝ) : ℂ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact ofReal_ne_zero.mpr (by positivity)
  have h := ((isEquivalent_iff_tendsto_one hne).mp (isEquivalent_positiveAxisBesselK μ)).comp
    (tendsto_id.const_mul_atTop hc)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hs : √(π / (2 * (2 * π * t * y))) * (2 * √t * √y) = 1 := by
    rw [show π / (2 * (2 * π * t * y)) = (2 * √t * √y)⁻¹ ^ 2 by
      rw [inv_pow, mul_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hy.le]
      field_simp, Real.sqrt_sq (by positivity), inv_mul_cancel₀ (by positivity)]
  have he : Real.exp (-(2 * π * t * y)) * Real.exp (2 * π * t * y) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hs0 : √(π / (2 * (2 * π * t * y))) ≠ 0 := left_ne_zero_of_mul_eq_one hs
  simp only [Function.comp_apply, Pi.div_apply, id]
  rw [div_eq_iff (ofReal_ne_zero.mpr (mul_ne_zero hs0 (Real.exp_pos _).ne'))]
  have hC : ((√(π / (2 * (2 * π * t * y))) * (2 * √t * √y) *
    (Real.exp (-(2 * π * t * y)) * Real.exp (2 * π * t * y)) : ℝ) : ℂ) = 1 := by
    rw [hs, he]; simp
  push_cast at hC ⊢
  linear_combination -(positiveAxisBesselK μ (2 * π * t * y)) * hC

/-- If the mode of frequency `ν ≠ 0` is `2 a √y K_μ(2π|ν|y/w)` for large `y`, the limit defining the
coefficient is `a`. -/
private theorem tendsto_fourierCoefficientAt_of_eq [NeZero N] {μ a : ℂ} (hν0 : ν ≠ 0)
    (h : ∀ᶠ y : ℝ in atTop, fourierModeAt N σ f ν y =
      2 * a * √y * positiveAxisBesselK μ (2 * π * |ν| / cuspWidthGamma0 N σ * y)) :
    Tendsto (fun y : ℝ ↦ ((√(|ν| / cuspWidthGamma0 N σ) *
      Real.exp (2 * π * |ν| / cuspWidthGamma0 N σ * y) : ℝ) : ℂ) * fourierModeAt N σ f ν y)
      atTop (𝓝 a) := by
  have hw0 : (0 : ℝ) < cuspWidthGamma0 N σ := Nat.cast_pos.mpr (cuspWidthGamma0_pos N σ)
  have ht := (tendsto_mul_sqrt_mul_positiveAxisBesselK μ
    (t := |ν| / cuspWidthGamma0 N σ) (by positivity)).const_mul a
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [h] with y hy
  rw [hy, mul_div_assoc]
  ring

/-- **Uniqueness of the coefficient**: if the mode of frequency `ν ≠ 0` is `2 a √y K_μ(2π|ν|y/w)`
for large `y`, for some order `μ`, then `a` is the Fourier coefficient. -/
theorem fourierCoefficientAt_eq_of_eventually_eq [NeZero N] {μ a : ℂ} (hν0 : ν ≠ 0)
    (h : ∀ᶠ y : ℝ in atTop, fourierModeAt N σ f ν y =
      2 * a * √y * positiveAxisBesselK μ (2 * π * |ν| / cuspWidthGamma0 N σ * y)) :
    fourierCoefficientAt N σ f ν = a :=
  (fourierCoefficientAt_def N σ f ν).trans (tendsto_fourierCoefficientAt_of_eq hν0 h).limUnder_eq

/-- **The modes of a Maass form are Whittaker functions.** For a Maass form `f` of eigenvalue `λ`
and a frequency `ν ≠ 0` with `e(ν) = cuspMultiplier χ σ`, the mode of `f` at the cusp `σ ∞` of width
`w` is `g_ν(y) = 2 a(ν) √y K_μ(2π|ν|y/w)`, where `μ = besselOrder λ`. -/
theorem IsMaassForm.fourierModeAt_eq [NeZero N] (hf : IsMaassForm N χ lam f)
    (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) (hν0 : ν ≠ 0) (hy : 0 < y) :
    fourierModeAt N σ f ν y = 2 * fourierCoefficientAt N σ f ν * √y *
      positiveAxisBesselK (besselOrder lam) (2 * π * |ν| / cuspWidthGamma0 N σ * y) := by
  obtain ⟨α, hα⟩ := hf.exists_fourierModeAt_eq hν hν0
  have h2 (y : ℝ) (hy : 0 < y) := (hα y hy).trans
    (by rw [mul_div_cancel₀ α two_ne_zero] : _ = 2 * (α / 2) * √y * _)
  rw [h2 y hy, fourierCoefficientAt_eq_of_eventually_eq hν0 ((eventually_gt_atTop 0).mono h2)]

/-- **The limit formula for the Fourier coefficients** of a Maass form: `a(ν) = lim_{y → ∞} √(|ν|/w)
e^{2π|ν|y/w} g_ν(y)`, for every `ν` with `e(ν) = cuspMultiplier χ σ`. -/
theorem IsMaassForm.tendsto_fourierCoefficientAt [NeZero N] (hf : IsMaassForm N χ lam f)
    (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) :
    Tendsto (fun y : ℝ ↦ ((√(|ν| / cuspWidthGamma0 N σ) *
      Real.exp (2 * π * |ν| / cuspWidthGamma0 N σ * y) : ℝ) : ℂ) * fourierModeAt N σ f ν y)
      atTop (𝓝 (fourierCoefficientAt N σ f ν)) := by
  rcases eq_or_ne ν 0 with rfl | hν0
  · simp
  · exact tendsto_fourierCoefficientAt_of_eq hν0
      ((eventually_gt_atTop 0).mono fun y hy ↦ hf.fourierModeAt_eq hν hν0 hy)

/-- The Fourier coefficients at a frequency `ν` with `e(ν) = cuspMultiplier χ σ` are additive on
Maass forms with the same nebentypus and eigenvalue. -/
theorem IsMaassForm.fourierCoefficientAt_add [NeZero N] (hf : IsMaassForm N χ lam f)
    (hg : IsMaassForm N χ lam g) (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) :
    fourierCoefficientAt N σ (f + g) ν =
      fourierCoefficientAt N σ f ν + fourierCoefficientAt N σ g ν := by
  refine tendsto_nhds_unique ((hf.add hg).tendsto_fourierCoefficientAt hν)
    (((hf.tendsto_fourierCoefficientAt hν).add (hg.tendsto_fourierCoefficientAt hν)).congr
      fun y ↦ ?_)
  rw [fourierModeAt_add hf.continuous hg.continuous, mul_add]

/-- The Fourier coefficients of a scalar multiple of a Maass form, at a frequency `ν` with
`e(ν) = cuspMultiplier χ σ`. -/
theorem IsMaassForm.fourierCoefficientAt_const_smul [NeZero N] (hf : IsMaassForm N χ lam f)
    (c : ℂ) (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) :
    fourierCoefficientAt N σ (c • f) ν = c * fourierCoefficientAt N σ f ν := by
  refine tendsto_nhds_unique ((hf.const_smul c).tendsto_fourierCoefficientAt hν)
    (((hf.tendsto_fourierCoefficientAt hν).const_mul c).congr fun y ↦ ?_)
  rw [fourierModeAt_const_smul, mul_left_comm]

/-! ### The expansion -/

/-- At a regular cusp the integers are allowed frequencies. -/
private theorem cexp_two_pi_mul_I_mul_intCast_eq_cuspMultiplier (hσ : IsRegularCusp χ σ) (n : ℤ) :
    cexp (2 * π * I * ((n : ℝ) : ℂ)) = cuspMultiplier χ σ := by
  rw [(isRegularCusp_iff χ σ).mp hσ, ofReal_intCast]
  exact exp_two_pi_mul_I_mul_eq_one_iff.mpr ⟨n, rfl⟩

open scoped Classical in
/-- **The Fourier–Whittaker expansion of a Maass form at any cusp**: for
`e(ν) = cuspMultiplier χ σ`,
`f(σ(x + iy)) - c(y) = 2 √y ∑_{n ∈ ℤ} a(ν + n) K_μ(2π|ν + n|y/w) e((ν + n)x/w)`,
where `c` is the constant term if the cusp `σ ∞` is regular, and `0` if it is irregular. A summand
with `ν + n = 0` is `0`. -/
theorem IsMaassForm.hasSum_fourierCoefficientAt [NeZero N] (hf : IsMaassForm N χ lam f)
    (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) (x : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℤ ↦ 2 * fourierCoefficientAt N σ f (ν + n) * √y *
      positiveAxisBesselK (besselOrder lam) (2 * π * |ν + n| / cuspWidthGamma0 N σ * y) *
        cexp (2 * π * I * (ν + n) * x / cuspWidthGamma0 N σ))
      (f (σ • pt x y) - if IsRegularCusp χ σ then constantTerm N σ f y else 0) := by
  have hνn (n : ℤ) : cexp (2 * π * I * ((ν + n : ℝ) : ℂ)) = cuspMultiplier χ σ := by
    rw [ofReal_add, ofReal_intCast, exp_two_pi_mul_I_mul_add_intCast, hν]
  have hsum := hf.hasSum_fourierModeAt hν x hy
  split_ifs with hσ
  · -- at a regular cusp `ν` is an integer `m`, and the mode at `n = -m` is the constant term
    obtain ⟨m, hm⟩ := exp_two_pi_mul_I_mul_eq_one_iff.mp (hν.trans ((isRegularCusp_iff χ σ).mp hσ))
    obtain rfl : ν = m := by exact_mod_cast hm
    refine (hsum.sub (hasSum_ite_eq (-m) (constantTerm N σ f y))).congr_fun fun n ↦ ?_
    rcases eq_or_ne n (-m) with rfl | hn
    · simp
    · have h0 : (m : ℝ) + n ≠ 0 := fun h ↦ hn (eq_neg_of_add_eq_zero_right (by exact_mod_cast h))
      rw [ite_eq_right hn, sub_zero, hf.fourierModeAt_eq (hνn n) h0 hy]
  · rw [sub_zero]
    refine hsum.congr_fun fun n ↦ ?_
    have h0 : ν + n ≠ 0 := fun h ↦ hσ ((isRegularCusp_iff χ σ).mpr (by simp [← hνn n, h]))
    rw [hf.fourierModeAt_eq (hνn n) h0 hy]

/-- **The Fourier–Whittaker expansion without constant term.** Let `f` be a Maass form and
`e(ν) = cuspMultiplier χ σ`. If the cusp `σ ∞` is irregular, or if the constant term of `f` there
vanishes at the height `y`, then
`f(σ(x + iy)) = 2 √y ∑_{n ∈ ℤ} a(ν + n) K_μ(2π|ν + n|y/w) e((ν + n)x/w)`. -/
theorem IsMaassForm.hasSum_fourierCoefficientAt_of_constantTerm_eq_zero [NeZero N]
    (hf : IsMaassForm N χ lam f) (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) (x : ℝ)
    (hy : 0 < y) (hc : IsRegularCusp χ σ → constantTerm N σ f y = 0) :
    HasSum (fun n : ℤ ↦ 2 * fourierCoefficientAt N σ f (ν + n) * √y *
      positiveAxisBesselK (besselOrder lam) (2 * π * |ν + n| / cuspWidthGamma0 N σ * y) *
        cexp (2 * π * I * (ν + n) * x / cuspWidthGamma0 N σ)) (f (σ • pt x y)) := by
  have h := hf.hasSum_fourierCoefficientAt hν x hy
  split_ifs at h with hσ
  · rwa [hc hσ, sub_zero] at h
  · rwa [sub_zero] at h

/-- **The Fourier–Whittaker expansion of a Maass form at a regular cusp**, with constant term `c`:
`f(σ(x + iy)) - c(y) = 2 √y ∑_{n ∈ ℤ} a(n) K_μ(2π|n|y/w) e(nx/w)`. The summand at `n = 0` is `0`. -/
theorem IsMaassForm.hasSum_fourierCoefficientAt_of_isRegularCusp [NeZero N]
    (hf : IsMaassForm N χ lam f) (hσ : IsRegularCusp χ σ) (x : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℤ ↦ 2 * fourierCoefficientAt N σ f n * √y *
      positiveAxisBesselK (besselOrder lam) (2 * π * |(n : ℝ)| / cuspWidthGamma0 N σ * y) *
        cexp (2 * π * I * n * x / cuspWidthGamma0 N σ))
      (f (σ • pt x y) - constantTerm N σ f y) := by
  have h := hf.hasSum_fourierCoefficientAt (ν := 0)
    (by simpa using cexp_two_pi_mul_I_mul_intCast_eq_cuspMultiplier hσ 0) x hy
  rw [ite_eq_left hσ] at h
  simpa using h

/-- **The Fourier–Whittaker expansion of a Maass cusp form at any cusp**: for
`e(ν) = cuspMultiplier χ σ`,
`f(σ(x + iy)) = 2 √y ∑_{n ∈ ℤ} a(ν + n) K_μ(2π|ν + n|y/w) e((ν + n)x/w)`. -/
theorem IsMaassCuspForm.hasSum_fourierCoefficientAt [NeZero N] (hf : IsMaassCuspForm N χ lam f)
    (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) (x : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℤ ↦ 2 * fourierCoefficientAt N σ f (ν + n) * √y *
      positiveAxisBesselK (besselOrder lam) (2 * π * |ν + n| / cuspWidthGamma0 N σ * y) *
        cexp (2 * π * I * (ν + n) * x / cuspWidthGamma0 N σ)) (f (σ • pt x y)) :=
  hf.toIsMaassForm.hasSum_fourierCoefficientAt_of_constantTerm_eq_zero hν x hy fun hσ ↦
    (isCuspidal_iff_constantTerm_eq_zero hf.isAutomorphic.apply_cuspGeneratorGamma0_smul).mp
      hf.isCuspidal σ hσ y hy

/-! ### The cusp `∞` -/

/-- **The `n`-th Fourier coefficient** `a(n)` of `f` at the cusp `∞`, in the normalization
`f(x + iy) = c(y) + 2 √y ∑_{n ≠ 0} a(n) K_μ(2π|n|y) e(nx)`. The width of `∞` is `1` at every
positive level, so the coefficient does not depend on a level (`fourierCoefficientAt_one`). -/
def fourierCoefficient (f : ℍ → ℂ) (n : ℤ) : ℂ :=
  fourierCoefficientAt 1 1 f n

/-- At every positive level the coefficients at the cusp `1 ∞ = ∞` are `fourierCoefficient f`. -/
@[simp]
theorem fourierCoefficientAt_one [NeZero N] (f : ℍ → ℂ) (n : ℤ) :
    fourierCoefficientAt N 1 f n = fourierCoefficient f n := by
  simp only [fourierCoefficient, fourierCoefficientAt_def, fourierModeAt_one, cuspWidthGamma0_one]

/-- The coefficient at `∞` as the limit of `√|n| e^{2π|n|y} ∫₀¹ f(x + iy) e(-nx) dx`. -/
theorem fourierCoefficient_eq_limUnder (f : ℍ → ℂ) (n : ℤ) :
    fourierCoefficient f n = limUnder atTop fun y : ℝ ↦
      ((√|(n : ℝ)| * Real.exp (2 * π * |(n : ℝ)| * y) : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * n * x)) * f (pt x y) := by
  simp only [fourierCoefficient, fourierCoefficientAt_def, fourierModeAt_one, cuspWidthGamma0_one,
    Nat.cast_one, div_one, ofReal_intCast]

@[simp]
theorem fourierCoefficient_zero_left (n : ℤ) : fourierCoefficient 0 n = 0 :=
  fourierCoefficientAt_zero_left 1 n

@[simp]
theorem fourierCoefficient_zero_right (f : ℍ → ℂ) : fourierCoefficient f 0 = 0 := by
  rw [fourierCoefficient, Int.cast_zero, fourierCoefficientAt_zero_right]

/-- **The limit formula for the Fourier coefficients at `∞`** of a Maass form:
`a(n) = lim_{y → ∞} √|n| e^{2π|n|y} ∫₀¹ f(x + iy) e(-nx) dx`, for every integer `n`. -/
theorem IsMaassForm.tendsto_fourierCoefficient [NeZero N] (hf : IsMaassForm N χ lam f) (n : ℤ) :
    Tendsto (fun y : ℝ ↦ ((√|(n : ℝ)| * Real.exp (2 * π * |(n : ℝ)| * y) : ℝ) : ℂ) *
      ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * n * x)) * f (pt x y))
      atTop (𝓝 (fourierCoefficient f n)) := by
  simpa only [fourierCoefficientAt_one, fourierModeAt_one, cuspWidthGamma0_one, Nat.cast_one,
    div_one, ofReal_intCast] using hf.tendsto_fourierCoefficientAt
      (cexp_two_pi_mul_I_mul_intCast_eq_cuspMultiplier (isRegularCusp_one_right χ) n)

/-- **The modes at `∞` of a Maass form are Whittaker functions**: for an integer `n ≠ 0`, the mode
of frequency `n` at `∞` of a Maass form of eigenvalue `λ` is `g_n(y) = 2 a(n) √y K_μ(2π|n|y)`,
where `μ = besselOrder λ`. -/
theorem IsMaassForm.fourierModeAt_one_eq [NeZero N] (hf : IsMaassForm N χ lam f) {n : ℤ}
    (hn : n ≠ 0) (hy : 0 < y) :
    fourierModeAt N 1 f n y = 2 * fourierCoefficient f n * √y *
      positiveAxisBesselK (besselOrder lam) (2 * π * |(n : ℝ)| * y) := by
  simpa using hf.fourierModeAt_eq
    (cexp_two_pi_mul_I_mul_intCast_eq_cuspMultiplier (isRegularCusp_one_right χ) n)
    (Int.cast_ne_zero.mpr hn) hy

/-- **Uniqueness of the coefficient at `∞`**: if the mode of frequency `n ≠ 0` at `∞` is
`2 a √y K_μ(2π|n|y)` for large `y`, for some order `μ`, then `a` is the `n`-th Fourier
coefficient. -/
theorem fourierCoefficient_eq_of_eventually_eq [NeZero N] {n : ℤ} {μ a : ℂ} (hn : n ≠ 0)
    (h : ∀ᶠ y : ℝ in atTop, fourierModeAt N 1 f n y =
      2 * a * √y * positiveAxisBesselK μ (2 * π * |(n : ℝ)| * y)) :
    fourierCoefficient f n = a := by
  rw [← fourierCoefficientAt_one (N := N)]
  exact fourierCoefficientAt_eq_of_eventually_eq (Int.cast_ne_zero.mpr hn) (by simpa using h)

/-- The coefficients at `∞` are additive on Maass forms with the same nebentypus and eigenvalue. -/
theorem IsMaassForm.fourierCoefficient_add [NeZero N] (hf : IsMaassForm N χ lam f)
    (hg : IsMaassForm N χ lam g) (n : ℤ) :
    fourierCoefficient (f + g) n = fourierCoefficient f n + fourierCoefficient g n := by
  simpa using hf.fourierCoefficientAt_add hg
    (cexp_two_pi_mul_I_mul_intCast_eq_cuspMultiplier (isRegularCusp_one_right χ) n)

/-- The coefficients at `∞` of a scalar multiple of a Maass form. -/
theorem IsMaassForm.fourierCoefficient_const_smul [NeZero N] (hf : IsMaassForm N χ lam f) (c : ℂ)
    (n : ℤ) : fourierCoefficient (c • f) n = c * fourierCoefficient f n := by
  simpa using hf.fourierCoefficientAt_const_smul c
    (cexp_two_pi_mul_I_mul_intCast_eq_cuspMultiplier (isRegularCusp_one_right χ) n)

/-- **The Fourier–Whittaker expansion of a Maass form at `∞`**, with constant term `c`:
`f(x + iy) - c(y) = 2 √y ∑_{n ∈ ℤ} a(n) K_μ(2π|n|y) e(nx)`. The summand at `n = 0` is `0`. -/
theorem IsMaassForm.hasSum_fourierCoefficient [NeZero N] (hf : IsMaassForm N χ lam f) (x : ℝ)
    (hy : 0 < y) :
    HasSum (fun n : ℤ ↦ 2 * fourierCoefficient f n * √y *
      positiveAxisBesselK (besselOrder lam) (2 * π * |(n : ℝ)| * y) * cexp (2 * π * I * n * x))
      (f (pt x y) - constantTerm N 1 f y) := by
  simpa using hf.hasSum_fourierCoefficientAt_of_isRegularCusp (isRegularCusp_one_right χ) x hy

/-- **The Fourier–Whittaker expansion of a Maass cusp form at `∞`**:
`f(x + iy) = 2 √y ∑_{n ∈ ℤ} a(n) K_μ(2π|n|y) e(nx)`. -/
theorem IsMaassCuspForm.hasSum_fourierCoefficient [NeZero N] (hf : IsMaassCuspForm N χ lam f)
    (x : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℤ ↦ 2 * fourierCoefficient f n * √y *
      positiveAxisBesselK (besselOrder lam) (2 * π * |(n : ℝ)| * y) * cexp (2 * π * I * n * x))
      (f (pt x y)) := by
  simpa using hf.hasSum_fourierCoefficientAt (σ := 1) (ν := 0) (by simp) x hy

/-! ### Reflection and dilation -/

/-- **The reflection reverses the Fourier coefficients**: `z ↦ f (-conj z)` has `n`-th coefficient
`a(-n)`. -/
theorem IsAutomorphic.fourierCoefficient_reflection (hf : IsAutomorphic N χ f) (n : ℤ) :
    fourierCoefficient (MaassForms.reflection f) n = fourierCoefficient f (-n) := by
  rw [fourierCoefficient_eq_limUnder, fourierCoefficient_eq_limUnder]
  refine Filter.limUnder_congr ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hJ (x : ℝ) : J • pt x y = pt (-x) y := by
    ext1
    rw [coe_J_smul, coe_pt x hy, coe_pt (-x) hy]
    simp [add_comm]
  set k : ℝ → ℂ := fun x ↦ cexp (2 * π * I * n * x) * f (pt x y)
  have hk : Function.Periodic k 1 := by
    refine Function.Periodic.mul (fun x ↦ ?_) (hf.periodic_pt y)
    rw [show 2 * π * I * n * ((x + 1 : ℝ) : ℂ) = 2 * π * I * (n * x + n) by push_cast; ring,
      exp_two_pi_mul_I_mul_add_intCast, ← mul_assoc]
  rw [Int.cast_neg, abs_neg]
  congr 1
  calc ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * n * x)) * MaassForms.reflection f (pt x y)
      = ∫ x in (0 : ℝ)..1, k (-x) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp [k, hJ]
    _ = ∫ x in (0 : ℝ)..1, k x := hk.intervalIntegral_comp_neg
    _ = _ := intervalIntegral.integral_congr fun x _ ↦ by simp [k]

/-- The mode integral of a dilate `z ↦ f (d z)` at height `y`, after the substitution `x ↦ d x` and
the subdivision of `[0, d]` into `d` periods. -/
private theorem IsAutomorphic.integral_comp_scaleGL_smul_eq_geom_sum (hf : IsAutomorphic N χ f)
    (d : ℕ) [NeZero d] (n : ℤ) (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * n * x)) * f (scaleGL d • pt x y) =
      (d : ℂ)⁻¹ * ((∑ j ∈ Finset.range d, cexp (-(2 * π * I * n / d)) ^ j) *
        ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * n * x / d)) * f (pt x (d * y))) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hdy : 0 < d * y := mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) hy
  set k : ℝ → ℂ := fun x ↦ cexp (-(2 * π * I * n * x / d)) * f (pt x (d * y))
  have hper (x : ℝ) : f (pt (x + 1) (d * y)) = f (pt x (d * y)) := hf.periodic_pt (d * y) x
  have hk (x : ℝ) : k (x + 1) = cexp (-(2 * π * I * n / d)) • k x := by
    simp only [k, hper x, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hpt (x : ℝ) : scaleGL d • pt x y = pt (d * x) (d * y) := by
    ext1
    rw [coe_scaleGL_smul, coe_pt x hy, coe_pt _ hdy]
    push_cast
    ring
  have h := intervalIntegral.integral_add_nsmul_eq_geom_sum_smul hk 0 d
  rw [zero_add, zero_add, nsmul_one, smul_eq_mul] at h
  have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) k hd
  rw [mul_zero, mul_one, real_smul, ofReal_inv, ofReal_natCast] at h2
  rw [← h, ← h2]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [k, hpt]
  congr 2
  push_cast
  field_simp

/-- The mode of a dilate `z ↦ f (d z)` of frequency `n` at height `y` is the mode of `f` of
frequency `n / d` at height `d y`, and vanishes when `d ∤ n`. -/
private theorem IsAutomorphic.integral_comp_scaleGL_smul (hf : IsAutomorphic N χ f) (d : ℕ)
    [NeZero d] (n : ℤ) (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * n * x)) * f (scaleGL d • pt x y) =
      if (d : ℤ) ∣ n then
        ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * (n / d : ℤ) * x)) * f (pt x (d * y)) else 0 := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [hf.integral_comp_scaleGL_smul_eq_geom_sum d n hy,
    show -(2 * π * I * n / d) = 2 * π * I * (-(n / d) : ℂ) by ring]
  split_ifs with hdn
  · obtain ⟨m, rfl⟩ := hdn
    have hz : cexp (2 * π * I * (-(((d * m : ℤ) : ℂ) / d))) = 1 :=
      exp_two_pi_mul_I_mul_eq_one_iff.mpr ⟨-m, by push_cast; field_simp⟩
    rw [hz, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (NeZero.ne d))]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel_left₀ hdC]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 2
    push_cast
    field_simp
  · have hz : cexp (2 * π * I * (-((n : ℂ) / d))) ≠ 1 := by
      rw [Ne, exp_two_pi_mul_I_mul_eq_one_iff]
      rintro ⟨m, hm⟩
      refine hdn ⟨-m, ?_⟩
      have : (n : ℂ) = d * -m := by
        rw [← hm]
        field_simp
      exact_mod_cast this
    have hpow : cexp (2 * π * I * (-((n : ℂ) / d))) ^ d = 1 := by
      rw [exp_two_pi_mul_I_mul_pow, mul_assoc]
      exact exp_two_pi_mul_I_mul_eq_one_iff.mpr ⟨-n, by push_cast; field_simp⟩
    rw [geom_sum_eq hz, hpow]
    simp

/-- **The Fourier coefficients of a dilate**: for a Maass form `f` with coefficients `a(n)`, the
`n`-th coefficient of `z ↦ f (d z)` is `√d a(n / d)` if `d ∣ n`, and `0` otherwise. -/
theorem IsMaassForm.fourierCoefficient_comp_scaleGL_smul [NeZero N] (hf : IsMaassForm N χ lam f)
    (d : ℕ) [NeZero d] (n : ℤ) :
    fourierCoefficient (fun z ↦ f (scaleGL d • z)) n =
      if (d : ℤ) ∣ n then √d * fourierCoefficient f (n / d) else 0 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [fourierCoefficient_eq_limUnder]
  refine Tendsto.limUnder_eq ?_
  split_ifs with hdn
  · refine (((hf.tendsto_fourierCoefficient (n / d)).comp
      (tendsto_id.const_mul_atTop hd)).const_mul (√d : ℂ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [hf.isAutomorphic.integral_comp_scaleGL_smul d n hy, ite_eq_left hdn]
    obtain ⟨m, rfl⟩ := hdn
    rw [Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (NeZero.ne d))]
    simp only [Function.comp_apply, id]
    rw [← mul_assoc, ← ofReal_mul, ← mul_assoc, ← Real.sqrt_mul hd.le, Int.cast_mul,
      Int.cast_natCast, abs_mul, abs_of_pos hd,
      show 2 * π * |(m : ℝ)| * (d * y) = 2 * π * (d * |(m : ℝ)|) * y by ring]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [hf.isAutomorphic.integral_comp_scaleGL_smul d n hy, ite_eq_right hdn, mul_zero]

end TauCeti.MaassForms
