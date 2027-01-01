/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Riemann--Lebesgue for Fourier coefficients, sine and cosine modulation and along a vertical line

The Fourier coefficients of any function on the circle `AddCircle T` tend to `0` as the frequency
`n → ±∞`, that is, along the cofinite filter on `ℤ`. This is Mathlib's Riemann--Lebesgue lemma on
`ℝ` applied to the restriction of the function to a period interval. As there, no hypothesis on
the function is needed: if it is not integrable, every coefficient is `0`. The same holds for the
coefficients `fourierCoeffOn` of a function on an interval `[a, b]`.

Testing a function on the vertical line `Re s = c` against a Dirichlet series produces the
oscillating factor `x ^ (i t)`, which is the Fourier character of frequency `-(2π)⁻¹ log x` in
the variable `t`. Letting `x → ∞` therefore pushes the frequency out of every compact set, and the
Riemann--Lebesgue lemma makes the integral vanish: this is Mathlib's
`Real.tendsto_integral_cpow_mul_I_smul_atTop`.

The same factor has modulus `1` and is continuous in `t`, so it multiplies an integrable function
into an integrable one, also after multiplying by a bounded continuous function such as the
simple-pole factor `1 / (σ + i t - 1)` for `σ > 1`.

## Main declarations

* `TauCeti.tendsto_fourierCoeff_cofinite`, `TauCeti.tendsto_fourierCoeffOn_cofinite`: the Fourier
  coefficients of any function on the circle, or on an interval, tend to `0` as `n → ±∞`.
* `TauCeti.tendsto_integral_exp_sum_mul_I_smul_cocompact`,
  `TauCeti.tendsto_integral_exp_sum_int_mul_I_smul_cofinite`: the Fourier integrals
  `∫ e^{i ∑ᵢ ξᵢxᵢ} f(x) dx` of any function on `ℝ^ι` tend to `0` as `ξ → ∞` in `ℝ^ι`, or in
  `ℤ^ι`.
* `TauCeti.tendsto_intervalIntegral_exp_mul_I_smul_cocompact`: Fourier integrals over an oriented
  interval tend to `0` as the absolute value of the real frequency tends to infinity.
* `MeasureTheory.Integrable.tendsto_integral_cos_mul_add_smul_atTop`: cosine-modulated integrals
  tend to zero as the real frequency tends to positive infinity, also with a frequency-dependent
  complex phase of bounded imaginary part.
* `MeasureTheory.IntegrableOn.mul_cos_mul_add_sub_div` and
  `MeasureTheory.IntegrableOn.tendsto_setIntegral_Ioi_mul_cos_mul_add_sub_div`: absolute
  convergence and decay for the shifted cosine kernel on the positive half-line.
* `IntervalIntegrable.tendsto_integral_sin_mul_smul_atTop`: sine-modulated integrals over an
  oriented interval tend to zero as the real frequency tends to positive infinity.
* `MeasureTheory.Integrable.tendsto_integral_sin_smul_atTop`: sine-modulated integrals
  tend to zero as the real frequency tends to positive infinity. In both, the function takes values
  in a real normed space.
* `MeasureTheory.Integrable.tendsto_integral_mul_sin_atTop`: the same for a real function and
  the frequency written as a factor, `∫ g(u) sin (T u) du → 0`.

* `TauCeti.continuous_cpow_mul_I`, `TauCeti.norm_cpow_mul_I`: the factor `x ^ (t * I)` is
  continuous in `t` and has modulus `1`.
* `TauCeti.integrable_mul_cpow_mul_I`: the kernel `psi t * x ^ (t I)` is integrable when
  `psi` is.
* `TauCeti.integrable_inv_sub_one_mul_mul_cpow`: the simple-pole integrand
  `1 / (σ + t I - 1) * psi t * x ^ (t I)` is integrable when `psi` is.
-/

public section

open Complex Filter MeasureTheory Set
open scoped FourierTransform Real Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Riemann--Lebesgue for Fourier coefficients**: the Fourier coefficients of any function on
`AddCircle T` tend to `0` as `n → ±∞`. If `f` is not integrable, every coefficient is `0`. -/
theorem tendsto_fourierCoeff_cofinite {T : ℝ} [hT : Fact (0 < T)] (f : AddCircle T → E) :
    Tendsto (AddCircle.fourierCoeff f) cofinite (𝓝 0) := by
  have hfreq : Tendsto (fun n : ℤ ↦ (n : ℝ) * T⁻¹) cofinite (cocompact ℝ) :=
    ((Homeomorph.mulRight₀ T⁻¹ (inv_ne_zero hT.out.ne')).isClosedEmbedding.tendsto_cocompact).comp
      Int.tendsto_coe_cofinite
  have h := ((Real.tendsto_integral_exp_smul_cocompact
    ((Ioc 0 T).indicator fun x : ℝ ↦ f x)).comp hfreq).const_smul (1 / T)
  rw [smul_zero] at h
  refine h.congr fun n ↦ ?_
  rw [AddCircle.fourierCoeff_eq_intervalIntegral f n 0, zero_add,
    intervalIntegral.integral_of_le hT.out.le, ← integral_indicator measurableSet_Ioc]
  rw [indicator_smul]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, AddCircle.fourier_coe_apply]
  congr 2
  push_cast
  field_simp

/-- **Riemann--Lebesgue for Fourier coefficients on an interval**: the Fourier coefficients
`fourierCoeffOn hab f n` of any function `f` on `[a, b]` tend to `0` as `n → ±∞`. -/
theorem tendsto_fourierCoeffOn_cofinite {a b : ℝ} (hab : a < b) (f : ℝ → E) :
    Tendsto (AddCircle.fourierCoeffOn hab f) cofinite (𝓝 0) := by
  -- `fourierCoeffOn` is defined as the Fourier coefficient of the `(b - a)`-periodic lift of `f`.
  have := Fact.mk (sub_pos.2 hab)
  exact tendsto_fourierCoeff_cofinite _

/-- The oscillating factor `t ↦ x ^ (t * I)` is continuous for `x > 0`. -/
theorem continuous_cpow_mul_I {x : ℝ} (hx : 0 < x) : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
  continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [hx])

/-- The oscillating factor `x ^ (t * I)` has modulus `1` for `x > 0`. -/
@[simp]
theorem norm_cpow_mul_I {x : ℝ} (hx : 0 < x) (t : ℝ) : ‖(x : ℂ) ^ (t * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- The kernel `t ↦ psi t * x ^ (t * I)` is integrable once `psi` is, since `x ^ (t * I)` has
modulus `1`. -/
theorem integrable_mul_cpow_mul_I {psi : ℝ → ℂ} {x : ℝ} (hpsi : Integrable psi) (hx : 0 < x) :
    Integrable fun t : ℝ ↦ psi t * x ^ (t * I) :=
  hpsi.mul_bdd (continuous_cpow_mul_I hx).aestronglyMeasurable
    (.of_forall fun t ↦ (norm_cpow_mul_I hx t).le)

/-- The simple-pole integrand `1 / (s - 1) * psi * x ^ (i t)` on the line `Re s = sigma > 1` is
integrable once `psi` is: the pole factor is bounded by `(sigma - 1)⁻¹`. -/
theorem integrable_inv_sub_one_mul_mul_cpow {psi : ℝ → ℂ} {x sigma : ℝ} (hpsi : Integrable psi)
    (hx : 0 < x) (hsigma : 1 < sigma) :
    Integrable fun t : ℝ ↦ (1 / (sigma + t * I - 1)) * psi t * x ^ (t * I) := by
  have hdenom (t : ℝ) : (sigma : ℂ) + t * I - 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hpolebound (t : ℝ) :
      ‖1 / ((sigma : ℂ) + t * I - 1) * (x : ℂ) ^ (t * I)‖ ≤ (sigma - 1)⁻¹ := by
    rw [norm_mul, norm_cpow_mul_I hx, mul_one, norm_div, norm_one, one_div]
    refine inv_anti₀ (by linarith) ?_
    calc
      sigma - 1 = ((sigma : ℂ) + t * I - 1).re := by simp
      _ ≤ _ := re_le_norm _
  exact (hpsi.bdd_mul (f := fun t : ℝ ↦ 1 / ((sigma : ℂ) + t * I - 1) * (x : ℂ) ^ (t * I))
    ((continuous_const.div (by fun_prop) hdenom).mul
      (continuous_cpow_mul_I hx)).aestronglyMeasurable (.of_forall hpolebound)).congr
    (.of_forall fun t ↦ by ring)

/-- The linear map `x ↦ -(2π)⁻¹ ∑ᵢ xᵢ ⬝ᵢ` from `ℝ^ι` to its dual, sending `x` to the frequency
of the character `e^{i ∑ᵢ xᵢyᵢ}` in the normalization of `Real.fourierChar`. It is Mathlib's
`dotProductEquiv`, scaled by `-(2π)⁻¹`. -/
private noncomputable def charFreq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → ℝ) →ₗ[ℝ] StrongDual ℝ (ι → ℝ) :=
  -(2 * π)⁻¹ • (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (dotProductEquiv ℝ ι).toLinearMap)

private theorem charFreq_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι → ℝ) :
    charFreq ι x y = -(2 * π)⁻¹ * ∑ i, x i * y i := by
  simp [charFreq, dotProduct]

private theorem charFreq_injective (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Function.Injective (charFreq ι) :=
  (smul_right_injective (StrongDual ℝ (ι → ℝ)) (r := -(2 * π)⁻¹)
    (by simp [Real.pi_ne_zero])).comp
    (LinearMap.toContinuousLinearMap.injective.comp (dotProductEquiv ℝ ι).injective)

/-- **Riemann--Lebesgue on `ℝ^ι`**: the Fourier integrals `∫ e^{i ∑ᵢ ξᵢxᵢ} f(x) dx` of any
function `f` on `ℝ^ι`, for a finite index type `ι`, tend to `0` as the real frequency `ξ → ∞` in
`ℝ^ι`. If `f` is not integrable, every integral is `0`. -/
theorem tendsto_integral_exp_sum_mul_I_smul_cocompact {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → E) :
    Tendsto (fun ξ : ι → ℝ ↦ ∫ x, exp ((∑ i, ξ i * x i : ℝ) * I) • f x) (cocompact (ι → ℝ))
      (𝓝 0) := by
  classical
  refine ((tendsto_integral_exp_smul_cocompact f volume).comp
    ((charFreq ι).isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 (charFreq_injective ι))).tendsto_cocompact).congr
    fun ξ ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, charFreq_apply]
  congr 3
  field_simp

/-- **Riemann--Lebesgue on `ℝ^ι` along `ℤ^ι`**: the Fourier integrals `∫ e^{i ∑ᵢ dᵢxᵢ} f(x) dx`
of any function `f` on `ℝ^ι`, for a finite index type `ι`, tend to `0` as `d → ∞` in `ℤ^ι`. This
is `tendsto_integral_exp_sum_mul_I_smul_cocompact` restricted to the closed lattice `ℤ^ι`. -/
theorem tendsto_integral_exp_sum_int_mul_I_smul_cofinite {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → E) :
    Tendsto (fun d : ι → ℤ ↦ ∫ x, exp ((∑ i, d i * x i : ℝ) * I) • f x) cofinite (𝓝 0) := by
  rw [← cocompact_eq_cofinite]
  exact (tendsto_integral_exp_sum_mul_I_smul_cocompact f).comp
    (Topology.IsClosedEmbedding.piMap fun _ ↦ Int.isClosedEmbedding_coe_real).tendsto_cocompact

/-- The Fourier integral of `f` over an oriented interval tends to `0` as the absolute value
of the frequency tends to infinity. No integrability hypothesis is needed, as the Bochner
integral vanishes on nonintegrable functions. -/
theorem tendsto_intervalIntegral_exp_mul_I_smul_cocompact (f : ℝ → E) (u v : ℝ) :
    Tendsto (fun T : ℝ ↦ ∫ y in u..v, exp (I * y * T) • f y) (cocompact ℝ) (𝓝 0) := by
  let g : ℝ → E := (uIoc u v).indicator f
  have hfreq : Tendsto (fun T : ℝ ↦ -(T / (2 * π))) (cocompact ℝ) (cocompact ℝ) := by
    have hc : -((2 * π)⁻¹) ≠ 0 := neg_ne_zero.mpr (by positivity)
    simpa only [div_eq_mul_inv, mul_neg] using tendsto_cocompact_mul_right₀ hc
  have hset : Tendsto (fun T : ℝ ↦ ∫ y in uIoc u v, exp (I * y * T) • f y)
      (cocompact ℝ) (𝓝 0) := by
    refine ((Real.tendsto_integral_exp_smul_cocompact g).comp hfreq).congr fun T ↦ ?_
    rw [Function.comp_apply, ← integral_indicator measurableSet_uIoc]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ uIoc u v
    · simp only [g, indicator_of_mem hy, Circle.smul_def, Real.fourierChar_apply]
      have hphase : ((2 * π * -(y * -(T / (2 * π))) : ℝ) : ℂ) * I = I * y * T := by
        push_cast
        field
      rw [hphase]
    · simp only [g, indicator_of_notMem hy, smul_zero]
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simpa only [smul_zero] using hset.const_smul (if u ≤ v then 1 else -1 : ℝ)

end TauCeti

/-- The sine-modulated integral of an integrable function with values in a real normed space tends
to zero at positive infinite frequency. The codomain need not be complete. -/
theorem MeasureTheory.Integrable.tendsto_integral_sin_smul_atTop
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ → E} (hq : Integrable q) :
    Tendsto (fun T : ℝ ↦ ∫ u, Real.sin (2 * π * T * u) • q u) atTop (nhds 0) := by
  -- Translation by half a period reverses the sign of the sine, so the integral is at most the
  -- `L¹` distance from `q` to its translate, and the half period tends to `0`.
  have hc : Tendsto (fun T : ℝ ↦ (2 * T)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop two_pos)
  refine squeeze_zero_norm' ?_ (hq.tendsto_integral_norm_translate_sub hc)
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hi {f : ℝ → E} (hf : Integrable f) :
      Integrable fun u ↦ Real.sin (2 * π * T * u) • f u := by
    refine hf.bdd_smul 1 ?_ (.of_forall fun u ↦ Real.abs_sin_le_one _)
    fun_prop
  have hshift : ∫ u, Real.sin (2 * π * T * u) • q u =
      -∫ u, Real.sin (2 * π * T * u) • q (u - (2 * T)⁻¹) := by
    rw [← integral_sub_right_eq_self _ (2 * T)⁻¹, ← integral_neg]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [show 2 * π * T * (u - (2 * T)⁻¹) = 2 * π * T * u - π by field_simp, Real.sin_sub_pi,
      neg_smul]
  have htwo : (2 : ℝ) • ∫ u, Real.sin (2 * π * T * u) • q u =
      ∫ u, Real.sin (2 * π * T * u) • (q u - q (u - (2 * T)⁻¹)) := by
    simp_rw [smul_sub]
    rw [integral_sub (hi hq) (hi (hq.comp_sub_right _)), two_smul]
    nth_rw 2 [hshift]
    rw [sub_eq_add_neg]
  calc ‖∫ u, Real.sin (2 * π * T * u) • q u‖
      ≤ ‖(2 : ℝ) • ∫ u, Real.sin (2 * π * T * u) • q u‖ := by
        rw [norm_smul, Real.norm_two]
        linarith [norm_nonneg (∫ u, Real.sin (2 * π * T * u) • q u)]
    _ ≤ ∫ u, ‖q (u - (2 * T)⁻¹) - q (u - 0)‖ := by
        rw [htwo]
        refine norm_integral_le_of_norm_le ((hq.comp_sub_right _).sub (hq.comp_sub_right _)).norm
          (.of_forall fun u ↦ ?_)
        rw [norm_smul, sub_zero, norm_sub_rev (q (u - _))]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

/-- The sine-modulated integral of an integrable function over an oriented interval tends to zero as
the frequency tends to positive infinity. The function takes values in a real normed space, which
need not be complete. -/
theorem IntervalIntegrable.tendsto_integral_sin_mul_smul_atTop
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ → E} {a b : ℝ}
    (hq : IntervalIntegrable q volume a b) :
    Tendsto (fun T : ℝ ↦ ∫ u in a..b, Real.sin (T * u) • q u) atTop (nhds 0) := by
  have h := ((hq.def'.integrable_indicator measurableSet_uIoc).tendsto_integral_sin_smul_atTop.comp
    (tendsto_id.atTop_div_const Real.two_pi_pos)).const_smul (if a ≤ b then 1 else -1 : ℝ)
  rw [smul_zero] at h
  refine h.congr fun T ↦ ?_
  have hT (u : ℝ) : 2 * π * (id T / (2 * π)) * u = T * u := by
    simp only [id]
    field_simp
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, ← integral_indicator measurableSet_uIoc]
  simp only [Function.comp_apply, hT, indicator_smul]

/-- **Riemann--Lebesgue for real sine modulation**: for an integrable real function `g`, the
integral `∫ g(u) sin (T u) du` tends to zero as the frequency `T` tends to positive infinity. -/
theorem MeasureTheory.Integrable.tendsto_integral_mul_sin_atTop {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun T : ℝ ↦ ∫ u, g u * Real.sin (T * u)) atTop (nhds 0) := by
  refine (hg.tendsto_integral_sin_smul_atTop.comp
    (tendsto_id.atTop_div_const Real.two_pi_pos)).congr fun T ↦ ?_
  have hT (u : ℝ) : 2 * π * (id T / (2 * π)) * u = T * u := by
    simp only [id]
    field_simp
  simp only [Function.comp_apply, hT, smul_eq_mul, mul_comm (g _)]

/-- **Riemann--Lebesgue for cosine modulation with a complex phase**: if `f` is integrable and the
phases `β T` have imaginary parts bounded for large `T`, then `∫ cos (T u + β T) f(u) du` tends to
`0` as `T → ∞`. The real parts of the phases are arbitrary. -/
theorem MeasureTheory.Integrable.tendsto_integral_cos_mul_add_smul_atTop
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E}
    (hf : Integrable f) {β : ℝ → ℂ} (hβ : IsBoundedUnder (· ≤ ·) atTop fun T ↦ |(β T).im|) :
    Tendsto (fun T : ℝ ↦ ∫ u : ℝ, cos (T * u + β T) • f u) atTop (𝓝 0) := by
  -- The two exponentials of the cosine are Fourier integrals at the frequencies `∓T / (2π)`.
  have hF := Real.zero_at_infty_fourier f
  have hT := tendsto_id.atTop_div_const Real.two_pi_pos
  have hbdd {z : ℝ → ℂ} (hz : ∀ T, |(z T).re| = |(β T).im|) :
      IsBoundedUnder (· ≤ ·) atTop fun T ↦ ‖exp (z T)‖ := by
    obtain ⟨C, hC⟩ := hβ
    refine ⟨Real.exp C, ?_⟩
    rw [eventually_map] at hC ⊢
    filter_upwards [hC] with T h
    rw [norm_exp]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans ((hz T).trans_le h))
  have h₁ := (hbdd (z := fun T ↦ β T * I) fun T ↦ by simp).smul_tendsto_zero
    ((hF.mono_left atBot_le_cocompact).comp (tendsto_neg_atTop_atBot.comp hT))
  have h₂ := (hbdd (z := fun T ↦ -β T * I) fun T ↦ by simp).smul_tendsto_zero
    ((hF.mono_left atTop_le_cocompact).comp hT)
  have h := (h₁.add h₂).const_smul (1 / 2 : ℂ)
  rw [add_zero, smul_zero] at h
  refine h.congr fun T ↦ ?_
  have hint (c : ℂ) (w : ℝ) : Integrable fun u : ℝ ↦ c • exp (↑(-2 * π * u * w) * I) • f u :=
    (hf.bdd_smul 1 (by fun_prop) (.of_forall fun u ↦ (norm_exp_ofReal_mul_I _).le)).fun_smul c
  simp only [Function.comp_apply, id_eq, Real.fourier_real_eq_integral_exp_smul,
    ← MeasureTheory.integral_smul]
  rw [← integral_add (hint _ _) (hint _ _), ← MeasureTheory.integral_smul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  have h2π (w : ℝ) : -2 * π * u * (w / (2 * π)) = -(u * w) := by field_simp
  rw [mul_neg, h2π, smul_smul, smul_smul, ← add_smul, smul_smul, ← exp_add, ← exp_add,
    Complex.cos]
  congr 1
  push_cast
  ring_nf

namespace MeasureTheory.IntegrableOn

private theorem inv_add_mul_Ioi {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) {r₀ : ℝ}
    (hr₀ : 0 < r₀) : IntegrableOn (fun r : ℝ ↦ ((r : ℂ) + r₀)⁻¹ * g r) (Ioi 0) := by
  refine Integrable.bdd_mul (c := r₀⁻¹) hg
    (by fun_prop : Measurable fun r : ℝ ↦ ((r : ℂ) + r₀)⁻¹).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_)
  rw [← ofReal_add, norm_inv, norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr
  linarith

/-- The shifted cosine kernel preserves integrability on the positive half-line. -/
theorem mul_cos_mul_add_sub_div {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (c : ℂ) (K : ℝ) :
    IntegrableOn (fun r : ℝ ↦ g r * (cos (K * (r + r₀) - c) / (r + r₀))) (Ioi 0) := by
  have hcos (r : ℝ) : ‖cos (K * (r + r₀) - c)‖ ≤ Real.cosh c.im := by
    simpa only [ofReal_mul, ofReal_add] using norm_cos_ofReal_sub_le_cosh_im (K * (r + r₀)) c
  refine (Integrable.bdd_mul (hg.inv_add_mul_Ioi hr₀)
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall hcos)).congr (.of_forall fun r ↦ ?_)
  dsimp only
  ring

/-- The integral against the shifted cosine kernel tends to zero as the frequency grows. -/
theorem tendsto_setIntegral_Ioi_mul_cos_mul_add_sub_div {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioi 0)) {r₀ : ℝ} (hr₀ : 0 < r₀) (c : ℂ) :
    Tendsto (fun K : ℝ ↦ ∫ r in Ioi (0 : ℝ), g r * (cos (K * (r + r₀) - c) / (r + r₀))) atTop
      (𝓝 0) := by
  have hint := hg.inv_add_mul_Ioi hr₀
  have hphase : IsBoundedUnder (· ≤ ·) atTop fun K : ℝ ↦ |((K : ℂ) * r₀ - c).im| :=
    isBoundedUnder_of ⟨|c.im|, fun K ↦ by simp [← ofReal_mul]⟩
  refine ((hint.integrable_indicator measurableSet_Ioi
    ).tendsto_integral_cos_mul_add_smul_atTop hphase).congr fun K ↦ ?_
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  dsimp only
  rw [show (K : ℂ) * r + (K * r₀ - c) = K * (r + r₀) - c by ring]
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hr, indicator_of_mem hr, smul_eq_mul]
    ring
  · rw [indicator_of_notMem hr, indicator_of_notMem hr, smul_zero]

end MeasureTheory.IntegrableOn
