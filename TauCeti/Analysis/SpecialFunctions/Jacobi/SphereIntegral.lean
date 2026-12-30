/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds
import TauCeti.Analysis.SpecialFunctions.Jacobi.Elementary
import TauCeti.Analysis.SpecialFunctions.Jacobi.Uniqueness
import TauCeti.Probability.Distributions.Uniform.Sphere.IntegrationByParts
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# The Laplace integral of the Jacobi functions of real hyperbolic space

Let `η` be a unit vector of a `d`-dimensional real inner product space, `σ` the uniform law on its
unit sphere and `ρ = (d - 1) / 2`. For all complex `λ` and real `t`

`∫ (cosh t - sinh t ⟪η, x⟫)^{-(iλ + ρ)} dσ(x) = φ_λ^{(d/2 - 1, -1/2)}(t)`

(`TauCeti.integral_cosh_sub_sinh_mul_inner_cpow_uniformSphereMeasure`). For `d ≥ 2` this is, in the
polar angle, the Laplace-type integral
`Γ(d/2) / (√π Γ((d-1)/2)) ∫₀^π (cosh t - sinh t cos θ)^{-(iλ + ρ)} sin^{d-2} θ dθ`, and for `d = 1`
it is `cos λt = (e^{iλt} + e^{-iλt}) / 2`.

## Proof

Write `u(t)` for the left-hand side, `μ = iλ + ρ` and `p = cosh t - s sinh t` with `s = ⟪η, x⟫`.
Then `p'' = p` and `p² - p'² = 1 - s²`, and differentiation under the integral sign gives

`u'' + (d - 1) coth t u' + (λ² + ρ²) u
  = -(μ / sinh t) ∫ ((1 - s²) g'(s) - (d - 1) s g(s)) dσ(x)`, `g(s) = p^{-μ-1}`.

The right-hand side vanishes by integration by parts on the sphere. Since `u(0) = 1`, the
uniqueness of the regular solution of the Jacobi equation, valid for `d ≥ 2`, identifies `u`.

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, D. Reidel, 1984, §18.1,
  Example 1, pp. 611–613.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.3.2 (5)–(7), pp. 47–48.
-/

public section

open Complex MeasureTheory Metric Module Set TauCeti.Probability
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The base `p(t, x) = cosh t - sinh t ⟪η, x⟫` of the kernel. -/
private noncomputable def base (η : E) (t : ℝ) (x : sphere (0 : E) 1) : ℝ :=
  Real.cosh t - Real.sinh t * ⟪η, (x : E)⟫

/-- The derivative `p'(t, x) = sinh t - cosh t ⟪η, x⟫` of the base in `t`. -/
private noncomputable def base' (η : E) (t : ℝ) (x : sphere (0 : E) 1) : ℝ :=
  Real.sinh t - Real.cosh t * ⟪η, (x : E)⟫

/-- The first `t`-derivative of the kernel `p^{-μ}`. -/
private noncomputable def kernel₁ (η : E) (μ : ℂ) (t : ℝ) (x : sphere (0 : E) 1) : ℂ :=
  -μ * (base η t x : ℂ) ^ (-μ - 1) * base' η t x

/-- The second `t`-derivative of the kernel `p^{-μ}`. -/
private noncomputable def kernel₂ (η : E) (μ : ℂ) (t : ℝ) (x : sphere (0 : E) 1) : ℂ :=
  -μ * ((-μ - 1) * (base η t x : ℂ) ^ (-μ - 1 - 1) * base' η t x) * base' η t x +
    -μ * (base η t x : ℂ) ^ (-μ - 1) * base η t x

/-- The base `p(t, x)` is positive. -/
private theorem base_pos {η : E} (hη : ‖η‖ = 1) (t : ℝ) (x : sphere (0 : E) 1) :
    0 < base η t x :=
  sub_pos.mpr (Real.sinh_mul_lt_cosh (by simpa [hη] using abs_real_inner_le_norm η (x : E)) t)

/-- The `t`-derivative of `p` is `p'`. -/
private theorem hasDerivAt_base (η : E) (t : ℝ) (x : sphere (0 : E) 1) :
    HasDerivAt (base η · x) (base' η t x) t :=
  (Real.hasDerivAt_cosh t).sub ((Real.hasDerivAt_sinh t).mul_const _)

/-- The `t`-derivative of `p'` is `p`. -/
private theorem hasDerivAt_base' (η : E) (t : ℝ) (x : sphere (0 : E) 1) :
    HasDerivAt (base' η · x) (base η t x) t :=
  (Real.hasDerivAt_sinh t).sub ((Real.hasDerivAt_cosh t).mul_const _)

/-- `p` is jointly continuous. -/
private theorem continuous_base (η : E) :
    Continuous fun q : ℝ × sphere (0 : E) 1 ↦ (base η q.1 q.2 : ℂ) := by
  unfold base
  fun_prop

/-- `p'` is jointly continuous. -/
private theorem continuous_base' (η : E) :
    Continuous fun q : ℝ × sphere (0 : E) 1 ↦ (base' η q.1 q.2 : ℂ) := by
  unfold base'
  fun_prop

/-- The powers of `p` are jointly continuous. -/
private theorem continuous_base_cpow {η : E} (hη : ‖η‖ = 1) (a : ℂ) :
    Continuous fun q : ℝ × sphere (0 : E) 1 ↦ (base η q.1 q.2 : ℂ) ^ a :=
  (continuous_base η).cpow continuous_const
    fun q ↦ ofReal_mem_slitPlane.mpr (base_pos hη q.1 q.2)

/-- The powers of `p` are continuous in `x`. -/
private theorem continuous_base_cpow_left {η : E} (hη : ‖η‖ = 1) (a : ℂ) (t : ℝ) :
    Continuous fun x : sphere (0 : E) 1 ↦ (base η t x : ℂ) ^ a :=
  Continuous.uncurry_left (f := fun t x ↦ (base η t x : ℂ) ^ a) t (continuous_base_cpow hη a)

/-- The first derivative of the kernel is jointly continuous. -/
private theorem continuous_kernel₁ {η : E} (hη : ‖η‖ = 1) (μ : ℂ) :
    Continuous (Function.uncurry (kernel₁ η μ)) :=
  (continuous_const.mul (continuous_base_cpow hη _)).mul (continuous_base' η)

/-- The second derivative of the kernel is jointly continuous. -/
private theorem continuous_kernel₂ {η : E} (hη : ‖η‖ = 1) (μ : ℂ) :
    Continuous (Function.uncurry (kernel₂ η μ)) :=
  ((continuous_const.mul ((continuous_const.mul (continuous_base_cpow hη _)).mul
    (continuous_base' η))).mul (continuous_base' η)).add
      ((continuous_const.mul (continuous_base_cpow hη _)).mul (continuous_base η))

/-- The `t`-derivative of a power of `p`. For the exponent `-μ` it is `kernel₁ η μ`. -/
private theorem hasDerivAt_base_cpow {η : E} (hη : ‖η‖ = 1) (a : ℂ) (t : ℝ)
    (x : sphere (0 : E) 1) :
    HasDerivAt (fun t ↦ (base η t x : ℂ) ^ a) (a * (base η t x : ℂ) ^ (a - 1) * base' η t x) t := by
  have h := ((hasDerivAt_id (base η t x : ℂ)).cpow_const (c := a)
    (ofReal_mem_slitPlane.mpr (base_pos hη t x))).comp t (hasDerivAt_base η t x).ofReal_comp
  simpa [Function.comp_def] using h

/-- The `t`-derivative of `kernel₁` is `kernel₂`. -/
private theorem hasDerivAt_kernel₁ {η : E} (hη : ‖η‖ = 1) (μ : ℂ) (t : ℝ)
    (x : sphere (0 : E) 1) : HasDerivAt (kernel₁ η μ · x) (kernel₂ η μ t x) t :=
  ((hasDerivAt_base_cpow hη _ t x).const_mul _).mul
    (hasDerivAt_base' η t x).ofReal_comp

/-- The algebra behind the Jacobi equation for the kernel: `P` stands for `p^{-μ-2}`, `c` and `S`
for `cosh t` and `sinh t`, `s` for `⟪η, x⟫` and `R` for `λ² + ρ²`. -/
private theorem kernel_equation {d μ R p p' s c S P : ℂ} (hS : S ≠ 0)
    (hμ : μ * (μ - (d - 1)) = -R) (hp : p ^ 2 - p' ^ 2 = 1 - s ^ 2) (hs : c * p' + s = S * p) :
    -μ * ((-μ - 1) * P * p') * p' + -μ * (P * p) * p +
        (d - 1) * (c / S) * (-μ * (P * p) * p') + R * (P * p * p) =
      -(μ / S) * ((1 - s ^ 2) * ((-μ - 1) * P * -S) - (d - 1) * s * (P * p)) := by
  field_simp
  linear_combination (S * P * p ^ 2) * hμ - (S * μ * (μ + 1) * P) * hp -
    (μ * (d - 1) * P * p) * hs

/-- The Jacobi equation for the kernel, up to the integrand of the integration by parts. -/
private theorem kernel₂_add_eq {η : E} (hη : ‖η‖ = 1) {d μ R : ℂ} (hμ : μ * (μ - (d - 1)) = -R)
    {t : ℝ} (ht : 0 < t) (x : sphere (0 : E) 1) :
    kernel₂ η μ t x + (d - 1) * (Real.cosh t / Real.sinh t) * kernel₁ η μ t x +
        R * (base η t x : ℂ) ^ (-μ) =
      -(μ / Real.sinh t) * ((1 - (⟪η, (x : E)⟫ : ℂ) ^ 2) *
        ((-μ - 1) * (base η t x : ℂ) ^ (-μ - 1 - 1) * -(Real.sinh t : ℂ)) -
          (d - 1) * ⟪η, (x : E)⟫ * (base η t x : ℂ) ^ (-μ - 1)) := by
  have hS : (Real.sinh t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr ht).ne'
  have hcS : (Real.cosh t : ℂ) ^ 2 - (Real.sinh t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq t
  have h0 : (base η t x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (base_pos hη t x).ne'
  have hP (a : ℂ) : (base η t x : ℂ) ^ a = (base η t x : ℂ) ^ (a - 1) * base η t x := by
    rw [cpow_sub _ _ h0, cpow_one, div_mul_cancel₀ _ h0]
  have hp : (base η t x : ℂ) ^ 2 - (base' η t x : ℂ) ^ 2 = 1 - (⟪η, (x : E)⟫ : ℂ) ^ 2 := by
    simp only [base, base', ofReal_sub, ofReal_mul]
    linear_combination (1 - (⟪η, (x : E)⟫ : ℂ) ^ 2) * hcS
  have hs : (Real.cosh t : ℂ) * base' η t x + ⟪η, (x : E)⟫ = Real.sinh t * base η t x := by
    simp only [base, base', ofReal_sub, ofReal_mul]
    linear_combination -(⟪η, (x : E)⟫ : ℂ) * hcS
  rw [kernel₁, kernel₂, hP (-μ), hP (-μ - 1)]
  exact kernel_equation hS hμ hp hs

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The first two derivatives of `t ↦ ∫ p(t, x)^{-μ} dσ(x)`. -/
private theorem hasDerivAt_integral_kernel {η : E} (hη : ‖η‖ = 1) (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, (base η t x : ℂ) ^ (-μ) ∂uniformSphereMeasure E)
        (∫ x, kernel₁ η μ t x ∂uniformSphereMeasure E) t ∧
      HasDerivAt (deriv fun t ↦ ∫ x, (base η t x : ℂ) ^ (-μ) ∂uniformSphereMeasure E)
        (∫ x, kernel₂ η μ t x ∂uniformSphereMeasure E) t :=
  have hD (t : ℝ) : Continuous fun x ↦ (base η t x : ℂ) ^ (-μ) :=
    continuous_base_cpow_left hη _ t
  ⟨hasDerivAt_integral_of_compact_support Filter.univ_mem isCompact_univ (fun t _ ↦ hD t)
      (continuous_kernel₁ hη μ).continuousOn (fun t _ ↦ hasDerivAt_base_cpow hη _ t) (by simp),
    hasDerivAt_deriv_integral_of_compact_support Filter.univ_mem isCompact_univ (fun t _ ↦ hD t)
      (continuous_kernel₁ hη μ).continuousOn (continuous_kernel₂ hη μ).continuousOn
      (fun t _ ↦ hasDerivAt_base_cpow hη _ t) (fun t _ ↦ hasDerivAt_kernel₁ hη μ t) (by simp)⟩

/-- The integration by parts on the sphere for `g(s) = (cosh t - sinh t s)^{-μ-1}`. -/
private theorem integral_kernel_by_parts {η : E} (hη : ‖η‖ = 1) (μ : ℂ) (t : ℝ) :
    ∫ x : sphere (0 : E) 1, ((1 - (⟪η, (x : E)⟫ : ℂ) ^ 2) *
        ((-μ - 1) * (base η t x : ℂ) ^ (-μ - 1 - 1) * -(Real.sinh t : ℂ)) -
      ((finrank ℝ E : ℂ) - 1) * ⟪η, (x : E)⟫ * (base η t x : ℂ) ^ (-μ - 1))
        ∂uniformSphereMeasure E = 0 := by
  have hderiv (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ ((Real.cosh t - Real.sinh t * s : ℝ) : ℂ) ^ (-μ - 1))
        ((-μ - 1) * ((Real.cosh t - Real.sinh t * s : ℝ) : ℂ) ^ (-μ - 1 - 1) *
          (-(Real.sinh t : ℂ))) s := by
    have h := ((hasDerivAt_id ((Real.cosh t - Real.sinh t * s : ℝ) : ℂ)).cpow_const
      (c := -μ - 1) (ofReal_mem_slitPlane.mpr
        (sub_pos.mpr (Real.sinh_mul_lt_cosh (abs_le.mpr hs) t)))).comp s
          (((hasDerivAt_id s).const_mul (Real.sinh t)).const_sub (Real.cosh t)).ofReal_comp
    simpa [Function.comp_def] using h
  have h := integral_one_sub_inner_sq_smul_deriv_sub_uniformSphereMeasure hη
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
  simpa only [base, real_smul, ofReal_sub, ofReal_mul, ofReal_pow, ofReal_one, ofReal_natCast]
    using h

/-- The Jacobi equation for `u(t) = ∫ p(t, x)^{-μ} dσ(x)`, with `R = λ² + ρ²`. -/
private theorem integral_kernel_equation {η : E} (hη : ‖η‖ = 1) {μ R : ℂ}
    (hμ : μ * (μ - ((finrank ℝ E : ℂ) - 1)) = -R) {t : ℝ} (ht : 0 < t) :
    ∫ x, kernel₂ η μ t x ∂uniformSphereMeasure E +
      ((finrank ℝ E : ℂ) - 1) * (Real.cosh t / Real.sinh t) *
        ∫ x, kernel₁ η μ t x ∂uniformSphereMeasure E +
      R * ∫ x, (base η t x : ℂ) ^ (-μ) ∂uniformSphereMeasure E = 0 := by
  have hint {f : sphere (0 : E) 1 → ℂ} (hf : Continuous f) :
      Integrable f (uniformSphereMeasure E) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₀ : Integrable (fun x ↦ (base η t x : ℂ) ^ (-μ)) (uniformSphereMeasure E) :=
    hint (continuous_base_cpow_left hη _ t)
  have hi₁ : Integrable (fun x ↦ kernel₁ η μ t x) (uniformSphereMeasure E) :=
    hint ((continuous_kernel₁ hη μ).uncurry_left t)
  have hi₂ : Integrable (fun x ↦ kernel₂ η μ t x) (uniformSphereMeasure E) :=
    hint ((continuous_kernel₂ hη μ).uncurry_left t)
  have hi₃ : Integrable (fun x ↦ kernel₂ η μ t x +
      ((finrank ℝ E : ℂ) - 1) * (Real.cosh t / Real.sinh t) * kernel₁ η μ t x)
      (uniformSphereMeasure E) := hi₂.add (hi₁.const_mul _)
  have h := integral_congr_ae (μ := uniformSphereMeasure E)
    (.of_forall fun x ↦ kernel₂_add_eq hη hμ ht x)
  rwa [integral_const_mul, integral_kernel_by_parts hη μ t, mul_zero,
    integral_add hi₃ (hi₀.const_mul _),
    integral_add hi₂ (hi₁.const_mul _), integral_const_mul, integral_const_mul] at h

/-- The case of dimension one: the integral is the mean of `e^{iλt}` and `e^{-iλt}`. -/
private theorem integral_base_cpow_of_finrank_eq_one {η : E} (hη : ‖η‖ = 1)
    (hd : finrank ℝ E = 1) (lam : ℂ) (t : ℝ) :
    ∫ x, (base η t x : ℂ) ^ (-(I * lam)) ∂uniformSphereMeasure E = cos (lam * t) := by
  have hexp (r : ℝ) : ((Real.exp r : ℝ) : ℂ) ^ (-(I * lam)) = cexp (-(I * lam) * r) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos r).ne'),
      ← ofReal_log (Real.exp_pos r).le, Real.log_exp, mul_comm]
  let e : sphere (0 : E) 1 := ⟨η, by simp [hη]⟩
  have hself : ⟪η, η⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hη, one_pow]
  have h₁ : base η t e = Real.exp (-t) := by
    rw [base, hself, mul_one, Real.cosh_sub_sinh]
  have h₂ : base η t (-e) = Real.exp t := by
    rw [base, coe_neg_sphere, inner_neg_right, hself, mul_neg, mul_one, sub_neg_eq_add,
      Real.cosh_add_sinh]
  rw [uniformSphereMeasure_eq_of_finrank_eq_one hd e, integral_add_measure
    ((integrable_dirac (by finiteness)).smul_measure (by finiteness))
    ((integrable_dirac (by finiteness)).smul_measure (by finiteness)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, h₁, h₂, hexp, hexp, Complex.cos]
  simp [real_smul]
  ring_nf

/-- **The Laplace integral of the Jacobi functions of real hyperbolic space.** Let `η` be a unit
vector in dimension `d`, `σ` the uniform law on the unit sphere and `ρ = (d - 1) / 2`. For all
complex `λ` and real `t`, `∫ (cosh t - sinh t ⟪η, x⟫)^{-(iλ + ρ)} dσ(x) = φ_λ^{(d/2 - 1, -1/2)}(t)`.
-/
theorem integral_cosh_sub_sinh_mul_inner_cpow_uniformSphereMeasure {η : E} (hη : ‖η‖ = 1)
    (lam : ℂ) (t : ℝ) :
    ∫ x : sphere (0 : E) 1, ((Real.cosh t - Real.sinh t * ⟪η, (x : E)⟫ : ℝ) : ℂ) ^
        (-(I * lam + ((finrank ℝ E : ℂ) - 1) / 2)) ∂uniformSphereMeasure E =
      jacobiFunction ((finrank ℝ E : ℂ) / 2 - 1) (-1 / 2) lam t := by
  have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by simp [hη])
  have hd0 : 0 < finrank ℝ E := finrank_pos_iff_exists_ne_zero.mpr ⟨η, hη0⟩
  have : Nontrivial E := nontrivial_of_finrank_pos hd0
  rcases (show finrank ℝ E = 1 ∨ 2 ≤ finrank ℝ E by omega) with hd | hd
  · rw [hd, show ((1 : ℕ) : ℂ) / 2 - 1 = -1 / 2 by norm_num, jacobiFunction_cos,
      ← integral_base_cpow_of_finrank_eq_one hη hd]
    simp [base]
  -- both sides are even in `t`
  wlog ht : 0 ≤ t generalizing t
  · have h := this (-t) (by linarith)
    rw [jacobiFunction_neg] at h
    rw [← h, ← (LinearIsometryEquiv.neg ℝ).integral_comp_uniformSphereMeasure (fun x : E ↦
      ((Real.cosh t - Real.sinh t * ⟪η, x⟫ : ℝ) : ℂ) ^
        (-(I * lam + ((finrank ℝ E : ℂ) - 1) / 2)))]
    simp
  have hu := hasDerivAt_integral_kernel hη (I * lam + ((finrank ℝ E : ℂ) - 1) / 2)
  have hα : 0 ≤ ((finrank ℝ E : ℂ) / 2 - 1).re := by
    have : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
    simp
    linarith
  refine eq_jacobiFunction_of_jacobiOperator _ _ lam hα
    (fun t _ ↦ (hu t).1.differentiableAt.differentiableWithinAt)
    (fun t _ ↦ (hu t).2.differentiableAt.differentiableWithinAt)
    (hu 0).1.continuousAt.continuousWithinAt (by simp [base]) (fun t ht ↦ ?_) t ht
  have key := integral_kernel_equation hη (R := lam ^ 2 + (((finrank ℝ E : ℂ) - 1) / 2) ^ 2)
    (μ := I * lam + ((finrank ℝ E : ℂ) - 1) / 2) (by linear_combination lam ^ 2 * I_sq) ht
  rw [jacobiOperator_def, (hu t).2.deriv, (hu t).1.deriv, Real.coth_eq_cosh_div_sinh, ofReal_div]
  linear_combination key

end TauCeti
