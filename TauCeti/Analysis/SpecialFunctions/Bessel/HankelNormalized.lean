/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The normalized Bessel function and the normalized Hankel transform

Write `F(c; w) = ∑ₖ wᵏ / (k! Γ(c + k))` for the regularized function
`Complex.regularizedHGFun 0 {c}`. The normalized Bessel function
`𝔧_ν(z) = Γ(ν + 1) F(ν + 1; −(z/2)²)` is entire and even in `z`, it is `1` at `z = 0` when
`Γ(ν + 1) ≠ 0`, and `(z/2)^ν 𝔧_ν(z) = Γ(ν + 1) J_ν(z)`. At a negative integer `ν`, Mathlib's
`Γ(ν + 1)` is `0` and `𝔧_ν = 0`.

For real `ν`, the Hankel measure is `dm_ν(r) = r^{2ν+1} dr / (2^ν Γ(ν + 1))` on `(0, ∞)`, and the
normalized Hankel transform is `(T_ν f)(k) = ∫ 𝔧_ν(k r) f(r) dm_ν(r)`. For `ν > −1` and `k > 0` it
is `k^{−ν}` times the Hankel transform of order `ν` of `r ↦ r^ν f(r)`.

The triangle kernel `D_ν(x, y, z)` is, for the sides `x`, `y`, `z` of a nondegenerate triangle of
area `Δ`, `2^{3ν−1} Γ(ν + 1)² / (Γ(ν + 1/2) √π) · (x y z)^{−2ν} Δ^{2ν−1}`, and `0` otherwise. It is
the kernel of the translation and of the convolution that belong to the normalized transform.

## Main definitions

* `TauCeti.besselJNormalized`: the normalized Bessel function `𝔧_ν`.
* `TauCeti.hankelMeasure`: the measure `dm_ν`.
* `TauCeti.hankelTransformNormalized`: the normalized Hankel transform.
* `TauCeti.hankelTriangleKernel`: the triangle kernel `D_ν`.

## Main results

* `TauCeti.hasSum_besselJNormalized`, `TauCeti.besselJNormalized_neg`,
  `TauCeti.besselJNormalized_zero_right`: the power series, evenness and the value at `0`.
* `TauCeti.hasDerivAt_besselJNormalized`, `TauCeti.deriv_besselJNormalized`,
  `TauCeti.differentiable_besselJNormalized`: `𝔧_ν` is entire, with
  `𝔧_ν'(z) = −z/(2(ν + 1)) 𝔧_{ν+1}(z)`.
* `TauCeti.cpow_mul_besselJNormalized`, `TauCeti.besselJNormalized_eq_mul_besselJ`: the relation to
  `J_ν`, and `TauCeti.besselJNormalized_natCast_div_two_sub_one`: `𝔧_{n/2−1}` is the zonal Bessel
  function of `ℝⁿ`.
* `TauCeti.besselJNormalized_neg_one_half`, `TauCeti.besselJNormalized_one_half`:
  `𝔧_{−1/2}(z) = cos z` and `𝔧_{1/2}(z) = sin z / z`.
* `TauCeti.hankelMeasure_eq_zero`, `TauCeti.hankelMeasure_absolutelyContinuous`,
  `TauCeti.ae_hankelMeasure_pos`: the measure is zero where `Γ(ν + 1) ≤ 0`, and is always carried
  by `(0, ∞)`.
* `TauCeti.integral_hankelMeasure`, `TauCeti.integrable_hankelMeasure_iff`,
  `TauCeti.hankelMeasure_Ioc_zero`: for `ν > −1`, integrals and integrability as weighted integrals
  over `(0, ∞)`, and the mass of `(0, a]`.
* `TauCeti.hankelTransformNormalized_zero`, `TauCeti.hankelTransformNormalized_add`,
  `TauCeti.hankelTransformNormalized_smul`, `TauCeti.hankelTransformNormalized_congr_ae`,
  `TauCeti.hankelTransformNormalized_neg_right`, `TauCeti.hankelTransformNormalized_zero_right`:
  linearity, dependence on `f` up to null sets, evenness and the value at `0`.
* `TauCeti.hankelTransformNormalized_eq_cpow_mul_hankelTransform`: the relation to
  `TauCeti.hankelTransform`.
* `TauCeti.hankelTriangleKernel_comm`, `TauCeti.hankelTriangleKernel_comm_right`,
  `TauCeti.hankelTriangleKernel_nonneg`, `TauCeti.hankelTriangleKernel_pos_iff`: the triangle kernel
  is symmetric in its three arguments, nonnegative for `ν ≥ −1/2`, and for `ν > −1/2` positive
  exactly on nondegenerate triangles.
  Outside them it vanishes (`TauCeti.hankelTriangleKernel_of_not`).

## References

* S. K. Upadhyay and J. S. Maurya, *The Bessel Wavelet Transform*, Springer Nature Singapore, 2025,
  §4.2, pp. 66–67, (4.7) for the triangle kernel (with their `μ = ν + 1/2`).
* B. Braams, `lean-SFIT`, files `SFIT/Hankel/Basic/Convolution.lean` and
  `SFIT/Hankel/Convolution.lean`, <https://github.com/bjbraams/lean-SFIT>: the definitions, the
  bridge to the Hankel transform and the nonnegativity of the triangle kernel are adapted from
  there.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real ENNReal Nat

namespace TauCeti

/-! ### The normalized Bessel function -/

/-- The **normalized Bessel function** `𝔧_ν(z) = Γ(ν + 1) ∑ₖ (−(z/2)²)ᵏ / (k! Γ(ν + 1 + k))`. At a
negative integer `ν` it is `0`, because Mathlib's Gamma function vanishes at its poles. -/
def besselJNormalized (ν z : ℂ) : ℂ :=
  Gamma (ν + 1) * regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2)

/-- The normalized Bessel function in terms of the regularized function
`Complex.regularizedHGFun`. -/
theorem besselJNormalized_def (ν z : ℂ) :
    besselJNormalized ν z = Gamma (ν + 1) * regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2) := (rfl)

/-- The power series `𝔧_ν(z) = ∑ₖ (Γ(ν + 1) / (k! Γ(ν + 1 + k))) (−(z/2)²)ᵏ`, for all complex `ν`
and `z`. -/
theorem hasSum_besselJNormalized (ν z : ℂ) :
    HasSum (fun k : ℕ ↦ Gamma (ν + 1) / (k ! * Gamma (ν + 1 + k)) * (-(z / 2) ^ 2) ^ k)
      (besselJNormalized ν z) := by
  rw [besselJNormalized_def]
  refine ((hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp) _).mul_left _).congr_fun
    fun k ↦ ?_
  rw [regularizedHGFunCoeff_zero_singleton, div_eq_mul_inv, mul_assoc]

/-- `𝔧_ν(0) = 1` when `Γ(ν + 1) ≠ 0`, that is when `ν` is not a negative integer. -/
theorem besselJNormalized_zero_right {ν : ℂ} (hν : Gamma (ν + 1) ≠ 0) :
    besselJNormalized ν 0 = 1 := by
  simp [besselJNormalized_def, regularizedHGFunCoeff_zero_singleton, hν]

/-- The normalized Bessel function is even. -/
@[simp]
theorem besselJNormalized_neg (ν z : ℂ) : besselJNormalized ν (-z) = besselJNormalized ν z := by
  simp only [besselJNormalized_def, neg_div, neg_sq]

/-- The derivative `𝔧_ν'(z) = −z/(2(ν + 1)) 𝔧_{ν+1}(z)`. For `ν = −1` both sides are `0`. -/
theorem hasDerivAt_besselJNormalized (ν z : ℂ) :
    HasDerivAt (besselJNormalized ν) (-(z / (2 * (ν + 1))) * besselJNormalized (ν + 1) z) z := by
  have hfun : besselJNormalized ν =
      fun w ↦ Gamma (ν + 1) * regularizedHGFun 0 {ν + 1} (-4⁻¹ * w ^ 2) := by
    funext w
    rw [besselJNormalized_def]
    ring_nf
  rw [hfun]
  refine ((hasDerivAt_regularizedHGFun_zero_singleton_mul_sq (ν + 1) (-4⁻¹) z).const_mul
    (Gamma (ν + 1))).congr_deriv ?_
  rw [besselJNormalized_def, show -(z / 2) ^ 2 = -4⁻¹ * z ^ 2 by ring]
  rcases eq_or_ne (ν + 1) 0 with h | h
  · simp [h]
  · rw [Gamma_add_one _ h]
    field_simp
    ring

/-- The derivative of the normalized Bessel function, as a function. -/
theorem deriv_besselJNormalized (ν : ℂ) :
    deriv (besselJNormalized ν) =
      fun z ↦ -(z / (2 * (ν + 1))) * besselJNormalized (ν + 1) z :=
  funext fun z ↦ (hasDerivAt_besselJNormalized ν z).deriv

/-- The normalized Bessel function is entire. -/
@[fun_prop]
theorem differentiable_besselJNormalized (ν : ℂ) : Differentiable ℂ (besselJNormalized ν) :=
  fun z ↦ (hasDerivAt_besselJNormalized ν z).differentiableAt

/-- `(z/2)^ν 𝔧_ν(z) = Γ(ν + 1) J_ν(z)` for all complex `ν` and `z`, with the principal power. -/
theorem cpow_mul_besselJNormalized (ν z : ℂ) :
    (z / 2) ^ ν * besselJNormalized ν z = Gamma (ν + 1) * besselJ ν z := by
  rw [besselJNormalized_def, besselJ_def]
  ring

/-- `𝔧_ν(z) = Γ(ν + 1) (z/2)^{−ν} J_ν(z)` for `z ≠ 0`, with the principal power. -/
theorem besselJNormalized_eq_mul_besselJ (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJNormalized ν z = Gamma (ν + 1) * (z / 2) ^ (-ν) * besselJ ν z := by
  have h : (z / 2) ^ ν ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hz two_ne_zero))
  rw [mul_right_comm, ← cpow_mul_besselJNormalized, cpow_neg]
  field_simp

/-- At `ν = n/2 − 1` the normalized Bessel function is the zonal Bessel function of `ℝⁿ`:
`𝔧_{n/2−1}(λ r) = Ω_n(λ, r)`. -/
theorem besselJNormalized_natCast_div_two_sub_one (n : ℕ) (lam : ℂ) (r : ℝ) :
    besselJNormalized (n / 2 - 1) (lam * r) = besselZonal n lam r := by
  rw [besselJNormalized_def, besselZonal_eq_gamma_mul_regularizedHGFun, sub_add_cancel]
  ring_nf

/-- `𝔧_{−1/2}(z) = cos z`. -/
@[simp]
theorem besselJNormalized_neg_one_half (z : ℂ) : besselJNormalized (-2⁻¹) z = cos z := by
  rw [besselJNormalized_def, ← cosh_mul_I, ← Gamma_one_half_mul_regularizedHGFun_sq_div_four,
    mul_pow, I_sq]
  ring_nf

/-- `𝔧_{1/2}(z) = sin z / z` for `z ≠ 0`; the value at `0` is `1`, by
`TauCeti.besselJNormalized_zero_right`. -/
theorem besselJNormalized_one_half {z : ℂ} (hz : z ≠ 0) :
    besselJNormalized 2⁻¹ z = sin z / z := by
  have h := Gamma_one_half_mul_mul_regularizedHGFun_three_halves_sq_div_four (z * I)
  rw [sinh_mul_I, mul_pow, I_sq, show z ^ 2 * -1 / 4 = -(z / 2) ^ 2 by ring] at h
  rw [besselJNormalized_def, Gamma_add_one _ (by norm_num), eq_div_iff hz,
    show (2⁻¹ : ℂ) + 1 = 3 / 2 by norm_num, ← one_div]
  exact mul_right_cancel₀ I_ne_zero (by linear_combination h)

/-! ### The Hankel measure -/

/-- The **Hankel measure** `dm_ν(r) = r^{2ν+1} dr / (2^ν Γ(ν + 1))` on `(0, ∞)`. It is used for
`ν > −1`; where `Γ(ν + 1) ≤ 0` it is the zero measure. -/
def hankelMeasure (ν : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun r ↦
    ENNReal.ofReal (r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1)))

/-- The Hankel measure by its density on `(0, ∞)`. -/
theorem hankelMeasure_def (ν : ℝ) :
    hankelMeasure ν = (volume.restrict (Ioi 0)).withDensity fun r ↦
      ENNReal.ofReal (r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1))) := (rfl)

/-- The Hankel measure is the zero measure where `Γ(ν + 1) ≤ 0`. -/
theorem hankelMeasure_eq_zero {ν : ℝ} (hν : Real.Gamma (ν + 1) ≤ 0) : hankelMeasure ν = 0 := by
  rw [hankelMeasure_def, withDensity_eq_zero_iff (by fun_prop)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  exact ENNReal.ofReal_of_nonpos
    (div_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hν))

instance (ν : ℝ) : SigmaFinite (hankelMeasure ν) := by
  rw [hankelMeasure_def]
  infer_instance

/-- The Hankel measure is absolutely continuous with respect to Lebesgue measure on `(0, ∞)`. -/
theorem hankelMeasure_absolutelyContinuous (ν : ℝ) :
    hankelMeasure ν ≪ volume.restrict (Ioi 0) := by
  rw [hankelMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- The Hankel measure is carried by `(0, ∞)`. -/
theorem ae_hankelMeasure_pos (ν : ℝ) : ∀ᵐ r ∂hankelMeasure ν, 0 < r :=
  (hankelMeasure_absolutelyContinuous ν).ae_le (ae_restrict_mem measurableSet_Ioi)

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ℝ}

/-- The density of the Hankel measure is nonnegative at `r ≥ 0` for `ν > −1`. -/
private theorem hankelDensity_nonneg (hν : -1 < ν) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1)) := by
  have := Real.Gamma_pos_of_pos (neg_lt_iff_pos_add.mp hν)
  positivity

/-- Integration against the Hankel measure, for `ν > −1`:
`∫ f dm_ν = ∫₀^∞ (r^{2ν+1} / (2^ν Γ(ν + 1))) f(r) dr`. -/
theorem integral_hankelMeasure (hν : -1 < ν) (f : ℝ → E) :
    ∫ r, f r ∂hankelMeasure ν =
      ∫ r in Ioi 0, (r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1))) • f r := by
  rw [hankelMeasure_def, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  simp only [ENNReal.toReal_ofReal (hankelDensity_nonneg hν (le_of_lt hr))]

/-- For `ν > −1`, a function is integrable against the Hankel measure of order `ν` exactly when its
product with `r^{2ν+1}` is integrable on `(0, ∞)`. -/
theorem integrable_hankelMeasure_iff (hν : -1 < ν) {f : ℝ → E} :
    Integrable f (hankelMeasure ν) ↔ IntegrableOn (fun r ↦ r ^ (2 * ν + 1) • f r) (Ioi 0) := by
  have hc : (2 ^ ν * Real.Gamma (ν + 1))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (by positivity)
      (Real.Gamma_pos_of_pos (neg_lt_iff_pos_add.mp hν)).ne')
  rw [hankelMeasure_def, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← IntegrableOn]
  refine Iff.trans ?_ (integrable_smul_iff hc _)
  refine integrableOn_congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  simp only [ENNReal.toReal_ofReal (hankelDensity_nonneg hν (le_of_lt hr)), Pi.smul_apply,
    smul_smul]
  rw [div_eq_inv_mul]

/-- The mass of `(0, a]`: `m_ν((0, a]) = a^{2ν+2} / (2^{ν+1} Γ(ν + 2))` for `ν > −1` and
`a ≥ 0`. -/
theorem hankelMeasure_Ioc_zero (hν : -1 < ν) {a : ℝ} (ha : 0 ≤ a) :
    hankelMeasure ν (Ioc 0 a) =
      ENNReal.ofReal (a ^ (2 * ν + 2) / (2 ^ (ν + 1) * Real.Gamma (ν + 2))) := by
  have hν' : -1 < 2 * ν + 1 := by linarith
  have hν₁ : ν + 1 ≠ 0 := by linarith
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1)))
      (Ioc 0 a) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
      (intervalIntegral.intervalIntegrable_rpow' hν')).div_const _
  rw [hankelMeasure_def, withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict
    measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self, ← ofReal_integral_eq_lintegral_ofReal
    hint ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hankelDensity_nonneg hν hr.1.le),
    integral_div, ← intervalIntegral.integral_of_le ha, integral_rpow (.inl hν'),
    Real.zero_rpow (by linarith), sub_zero, div_div, show 2 * ν + 1 + 1 = 2 * ν + 2 by ring,
    show ν + 2 = ν + 1 + 1 by ring, Real.Gamma_add_one hν₁, Real.rpow_add_one two_ne_zero]
  congr 2
  ring

end Integral

/-! ### The normalized Hankel transform -/

/-- The **normalized Hankel transform** `(T_ν f)(k) = ∫ 𝔧_ν(k r) f(r) dm_ν(r)`. It is a Bochner
integral, so it is `0` where the integrand is not integrable. -/
def hankelTransformNormalized (ν : ℝ) (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ r, besselJNormalized ν (k * r) * f r ∂hankelMeasure ν

/-- The defining integral of the normalized Hankel transform. -/
theorem hankelTransformNormalized_def (ν : ℝ) (f : ℝ → ℂ) (k : ℝ) :
    hankelTransformNormalized ν f k =
      ∫ r, besselJNormalized ν (k * r) * f r ∂hankelMeasure ν := (rfl)

/-- The normalized Hankel transform of the zero function vanishes. -/
@[simp]
theorem hankelTransformNormalized_zero (ν k : ℝ) : hankelTransformNormalized ν 0 k = 0 := by
  simp [hankelTransformNormalized_def]

/-- The normalized Hankel transform is additive where the integrals of both functions converge
absolutely. -/
theorem hankelTransformNormalized_add {ν k : ℝ} {f g : ℝ → ℂ}
    (hf : Integrable (fun r : ℝ ↦ besselJNormalized ν (k * r) * f r) (hankelMeasure ν))
    (hg : Integrable (fun r : ℝ ↦ besselJNormalized ν (k * r) * g r) (hankelMeasure ν)) :
    hankelTransformNormalized ν (f + g) k =
      hankelTransformNormalized ν f k + hankelTransformNormalized ν g k := by
  simp only [hankelTransformNormalized_def, ← integral_add hf hg, Pi.add_apply, mul_add]

/-- The normalized Hankel transform of a scalar multiple. -/
@[simp]
theorem hankelTransformNormalized_smul (ν : ℝ) (c : ℂ) (f : ℝ → ℂ) (k : ℝ) :
    hankelTransformNormalized ν (c • f) k = c * hankelTransformNormalized ν f k := by
  simp only [hankelTransformNormalized_def, ← integral_const_mul, Pi.smul_apply, smul_eq_mul,
    mul_left_comm]

/-- Functions that agree almost everywhere for the Hankel measure have the same normalized Hankel
transform. -/
theorem hankelTransformNormalized_congr_ae {ν : ℝ} {f g : ℝ → ℂ} (h : f =ᵐ[hankelMeasure ν] g) :
    hankelTransformNormalized ν f = hankelTransformNormalized ν g := by
  funext k
  rw [hankelTransformNormalized_def, hankelTransformNormalized_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with r hr
  rw [hr]

/-- The normalized Hankel transform is an even function. -/
@[simp]
theorem hankelTransformNormalized_neg_right (ν : ℝ) (f : ℝ → ℂ) (k : ℝ) :
    hankelTransformNormalized ν f (-k) = hankelTransformNormalized ν f k := by
  simp only [hankelTransformNormalized_def, ofReal_neg, neg_mul, besselJNormalized_neg]

/-- The value at `0` of the normalized Hankel transform is the integral against the Hankel
measure. -/
@[simp]
theorem hankelTransformNormalized_zero_right (ν : ℝ) (f : ℝ → ℂ) :
    hankelTransformNormalized ν f 0 = ∫ r, f r ∂hankelMeasure ν := by
  rcases eq_or_ne (Real.Gamma (ν + 1)) 0 with h | h
  · simp [hankelTransformNormalized_def, hankelMeasure_eq_zero h.le]
  · have h' : Gamma ((ν : ℂ) + 1) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_add, Gamma_ofReal]
      exact ofReal_ne_zero.mpr h
    simp [hankelTransformNormalized_def, besselJNormalized_zero_right h']

/-- The kernel identity behind the relation of the two Hankel transforms: for `k, r > 0`,
`(r^{2ν+1} / (2^ν Γ(ν + 1))) 𝔧_ν(k r) = k^{−ν} r^ν J_ν(k r) r`, if `Γ(ν + 1) ≠ 0`. -/
private theorem hankelDensity_mul_besselJNormalized {ν k r : ℝ} (hν : Real.Gamma (ν + 1) ≠ 0)
    (hk : 0 < k) (hr : 0 < r) :
    ((r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1)) : ℝ) : ℂ) * besselJNormalized ν (k * r) =
      (k : ℂ) ^ (-(ν : ℂ)) * ((r : ℂ) ^ (ν : ℂ) * besselJ ν (k * r) * r) := by
  -- all powers have positive real bases: compute with real powers and cast the result
  have hreal : r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1)) *
      (Real.Gamma (ν + 1) * (k * r / 2) ^ (-ν)) = k ^ (-ν) * (r ^ ν * r) := by
    rw [Real.div_rpow (by positivity) zero_le_two, Real.mul_rpow hk.le hr.le,
      Real.rpow_neg zero_le_two, Real.rpow_neg hr.le, Real.rpow_add_one hr.ne', two_mul,
      Real.rpow_add hr]
    field_simp
  rw [besselJNormalized_eq_mul_besselJ _ (by exact_mod_cast (mul_pos hk hr).ne'),
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl, Gamma_ofReal,
    show (k : ℂ) * r / 2 = ((k * r / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_neg,
    ← ofReal_cpow (by positivity), ← ofReal_cpow hk.le, ← ofReal_cpow hr.le]
  have hcast := congrArg ((↑) : ℝ → ℂ) hreal
  simp only [ofReal_mul] at hcast
  linear_combination besselJ ν (k * r) * hcast

/-- **The normalized transform as a Hankel transform**: for `ν > −1` and `k > 0`,
`(T_ν f)(k) = k^{−ν} (H_ν (r^ν f))(k)`. No integrability is needed: the two integrands are
proportional on `(0, ∞)`. -/
theorem hankelTransformNormalized_eq_cpow_mul_hankelTransform {ν : ℝ} (hν : -1 < ν) (f : ℝ → ℂ)
    {k : ℝ} (hk : 0 < k) :
    hankelTransformNormalized ν f k =
      (k : ℂ) ^ (-(ν : ℂ)) * hankelTransform ν (fun r ↦ (r : ℂ) ^ (ν : ℂ) * f r) k := by
  have hΓ := (Real.Gamma_pos_of_pos (neg_lt_iff_pos_add.mp hν)).ne'
  rw [hankelTransformNormalized_def, integral_hankelMeasure hν, hankelTransform_def,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  simp only [real_smul]
  linear_combination f r * hankelDensity_mul_besselJNormalized hΓ hk hr

/-! ### The triangle kernel -/

/-- The **triangle kernel**
`D_ν(x, y, z) = 2^{3ν−1} Γ(ν + 1)² / (Γ(ν + 1/2) √π) · (x y z)^{−2ν} Δ^{2ν−1}` for
`|x − y| < z < x + y`, where `Δ` is the area of the triangle with sides `x`, `y`, `z` by Heron's
formula, and `0` otherwise. -/
def hankelTriangleKernel (ν x y z : ℝ) : ℝ :=
  if |x - y| < z ∧ z < x + y then
    2 ^ (3 * ν - 1) * Real.Gamma (ν + 1) ^ 2 / (Real.Gamma (ν + 1 / 2) * √π) *
      (x * y * z) ^ (-2 * ν) *
        (√((x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) / 4) ^ (2 * ν - 1)
  else 0

/-- The defining formula of the triangle kernel. -/
theorem hankelTriangleKernel_def (ν x y z : ℝ) :
    hankelTriangleKernel ν x y z =
      if |x - y| < z ∧ z < x + y then
        2 ^ (3 * ν - 1) * Real.Gamma (ν + 1) ^ 2 / (Real.Gamma (ν + 1 / 2) * √π) *
          (x * y * z) ^ (-2 * ν) *
            (√((x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) / 4) ^ (2 * ν - 1)
      else 0 := (rfl)

/-- The triangle kernel vanishes unless its arguments are the sides of a nondegenerate triangle. -/
theorem hankelTriangleKernel_of_not {x y z : ℝ} (ν : ℝ) (h : ¬(|x - y| < z ∧ z < x + y)) :
    hankelTriangleKernel ν x y z = 0 := by
  rw [hankelTriangleKernel_def, ite_eq_right h]

/-- The triangle kernel is symmetric in its first two arguments. -/
theorem hankelTriangleKernel_comm (ν x y z : ℝ) :
    hankelTriangleKernel ν x y z = hankelTriangleKernel ν y x z := by
  simp only [hankelTriangleKernel_def, abs_sub_comm x y, add_comm x y, mul_comm x y]
  congr 5
  ring

/-- The triangle kernel is symmetric in its last two arguments; with
`TauCeti.hankelTriangleKernel_comm` it is symmetric in all three. -/
theorem hankelTriangleKernel_comm_right (ν x y z : ℝ) :
    hankelTriangleKernel ν x y z = hankelTriangleKernel ν x z y := by
  have h : (|x - y| < z ∧ z < x + y) ↔ (|x - z| < y ∧ y < x + z) := by
    simp only [abs_lt]
    constructor <;> rintro ⟨⟨_, _⟩, _⟩ <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  simp only [hankelTriangleKernel_def, h, mul_right_comm x y z]
  congr 5
  ring

/-- For `ν ≥ −1/2` the triangle kernel is nonnegative. -/
theorem hankelTriangleKernel_nonneg {ν : ℝ} (hν : -1 / 2 ≤ ν) (x y z : ℝ) :
    0 ≤ hankelTriangleKernel ν x y z := by
  rw [hankelTriangleKernel_def]
  split_ifs with h
  · obtain ⟨⟨h₁, h₂⟩, _⟩ := And.imp_left abs_lt.mp h
    have hx : 0 < x := by linarith
    have hy : 0 < y := by linarith
    have hz : 0 < z := by linarith
    have := Real.Gamma_nonneg_of_nonneg (show 0 ≤ ν + 1 / 2 by linarith)
    positivity
  · exact le_rfl

/-- For `ν > −1/2` the triangle kernel is positive exactly when its arguments are the sides of a
nondegenerate triangle. -/
theorem hankelTriangleKernel_pos_iff {ν x y z : ℝ} (hν : -1 / 2 < ν) :
    0 < hankelTriangleKernel ν x y z ↔ |x - y| < z ∧ z < x + y := by
  refine ⟨fun h ↦ by_contra fun hn ↦ h.ne' (hankelTriangleKernel_of_not ν hn), fun h ↦ ?_⟩
  rw [hankelTriangleKernel_def, ite_eq_left h]
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := And.imp_left abs_lt.mp h
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have hx' : 0 < -x + y + z := by linarith
  have hy' : 0 < x - y + z := by linarith
  have := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
  have := Real.Gamma_pos_of_pos (show 0 < ν + 1 / 2 by linarith)
  positivity

end TauCeti
