/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Kernel

/-!
# The Calderón–Zygmund method-of-rotations kernel

In a real seminormed space `E` of dimension `n = Module.finrank ℝ E`, given `h : E → ℝ`,
`Ω : E → ℂ`, and `F : ℝ → ℂ`, the **method-of-rotations kernel** is

`methodOfRotationsKernel h Ω F x y =
  Ω (‖x - y‖⁻¹ • (x - y)) * F ((h x - h y) / ‖x - y‖) * ((‖x - y‖ ^ n : ℝ) : ℂ)⁻¹`.

In the Calderón–Zygmund method of rotations, passing to polar coordinates `y = x - r • θ`
(`r > 0`, `‖θ‖ = 1`) multiplies this kernel by the polar Jacobian `r ^ (n - 1)`, reducing the
radial factor `r ^ (-n)` to `r⁻¹` and yielding the 1-dimensional directional kernel
`Ω θ * F ((h x - h (x - r • θ)) / r) * r⁻¹` along each line through `x` in direction `θ`.
Under opposite parity of `(Ω, F)`, the antipodal rays `±θ` combine into a single 1-dimensional
principal-value operator over `r ∈ ℝ` (captured at the kernel level by
`methodOfRotationsKernel_sub_smul_of_ne_zero`). Averaging the `L²` bounds of these 1-dimensional
directional operators over the unit sphere bounds the `n`-dimensional singular integral operator on
the graph of `h`; the graph Riesz kernels (`methodOfRotationsKernel_riesz`) and, for `h = 0`, the
Riesz transform kernel `TauCeti.rieszKernel` (`methodOfRotationsKernel_zero_eq_inv_mul_rieszKernel`)
are the motivating examples.

## Main declarations

* `TauCeti.methodOfRotationsKernel`: the `n`-dimensional method-of-rotations kernel.
* `TauCeti.methodOfRotationsKernel_swap`: antisymmetry under opposite parity of `(Ω, F)`.
* `TauCeti.methodOfRotationsKernel_sub_smul`: evaluation along a positive ray `y = x - r • θ`.
* `TauCeti.methodOfRotationsKernel_sub_smul_of_neg`: evaluation along a negative ray
  `y = x - r • θ` under opposite parity of `(Ω, F)`.
* `TauCeti.methodOfRotationsKernel_sub_smul_of_ne_zero`: signed evaluation along a line
  `y = x - r • θ` for any `r ≠ 0` under opposite parity of `(Ω, F)`.
* `TauCeti.methodOfRotationsKernel_riesz`: specialization to the graph Riesz kernel associated
  to a linear functional `ℓ : E →ₗ[ℝ] ℝ`.
* `TauCeti.methodOfRotationsKernel_zero_eq_inv_mul_rieszKernel`: when `h = 0` on a real inner
  product space `E`, the Riesz specialization equals `(rieszConst E)⁻¹ * rieszKernel v (x - y)`.

## References

* A. P. Calderón and A. Zygmund, *On singular integrals*, Amer. J. Math. **78** (1956), 289–309.
* R. R. Coifman, A. McIntosh, and Y. Meyer, *L'intégrale de Cauchy définit un opérateur borné sur
  `L²` pour les courbes lipschitziennes*, Ann. of Math. (2) **116** (1982), 361–387.
-/

public section

namespace TauCeti

section Kernel

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **method-of-rotations kernel** in a real seminormed space `E` of dimension
`n = Module.finrank ℝ E`:
`Ω (‖x - y‖⁻¹ • (x - y)) * F ((h x - h y) / ‖x - y‖) * ((‖x - y‖ ^ n : ℝ) : ℂ)⁻¹`. -/
noncomputable def methodOfRotationsKernel (h : E → ℝ) (Ω : E → ℂ) (F : ℝ → ℂ) (x y : E) : ℂ :=
  Ω (‖x - y‖⁻¹ • (x - y)) * F ((h x - h y) / ‖x - y‖) *
    ((‖x - y‖ ^ Module.finrank ℝ E : ℝ) : ℂ)⁻¹

/-- Definitional unfolding of `methodOfRotationsKernel`. -/
theorem methodOfRotationsKernel_def (h : E → ℝ) (Ω : E → ℂ) (F : ℝ → ℂ) (x y : E) :
    methodOfRotationsKernel h Ω F x y =
      Ω (‖x - y‖⁻¹ • (x - y)) * F ((h x - h y) / ‖x - y‖) *
        ((‖x - y‖ ^ Module.finrank ℝ E : ℝ) : ℂ)⁻¹ :=
  (rfl)

/-- In a nontrivial finite-dimensional space, `methodOfRotationsKernel` vanishes on the diagonal. -/
@[simp]
theorem methodOfRotationsKernel_self [FiniteDimensional ℝ E] [Nontrivial E]
    (h : E → ℝ) (Ω : E → ℂ) (F : ℝ → ℂ) (x : E) :
    methodOfRotationsKernel h Ω F x x = 0 := by
  have hdim : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
  simp [methodOfRotationsKernel_def, zero_pow hdim]

/-- If `(Ω, F)` has opposite parity (`Ω (-θ) * F (-w) = -(Ω θ * F w)`), then
`methodOfRotationsKernel h Ω F` is antisymmetric in `(x, y)`. -/
theorem methodOfRotationsKernel_swap {Ω : E → ℂ} {F : ℝ → ℂ}
    (hpar : ∀ θ w, Ω (-θ) * F (-w) = -(Ω θ * F w)) (h : E → ℝ) (x y : E) :
    methodOfRotationsKernel h Ω F y x = -methodOfRotationsKernel h Ω F x y := by
  rw [methodOfRotationsKernel_def, methodOfRotationsKernel_def, norm_sub_rev y x,
    ← neg_sub x y, smul_neg, ← neg_sub (h x) (h y), neg_div, hpar, neg_mul]

/-- Evaluation of `methodOfRotationsKernel` along a positive ray `y = x - r • θ` with `0 < r`
and `‖θ‖ = 1`. -/
theorem methodOfRotationsKernel_sub_smul (h : E → ℝ) (Ω : E → ℂ) (F : ℝ → ℂ)
    (x : E) {θ : E} (hθ : ‖θ‖ = 1) {r : ℝ} (hr : 0 < r) :
    methodOfRotationsKernel h Ω F x (x - r • θ) =
      Ω θ * F ((h x - h (x - r • θ)) / r) * ((r ^ Module.finrank ℝ E : ℝ) : ℂ)⁻¹ := by
  have hnorm : ‖r • θ‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
  rw [methodOfRotationsKernel_def, sub_sub_cancel, hnorm, smul_smul, inv_mul_cancel₀ hr.ne',
    one_smul]

/-- Evaluation of `methodOfRotationsKernel` along a negative ray `y = x - r • θ` with `r < 0`
and `‖θ‖ = 1`, under opposite parity of `(Ω, F)`. -/
theorem methodOfRotationsKernel_sub_smul_of_neg {Ω : E → ℂ} {F : ℝ → ℂ}
    (hpar : ∀ θ w, Ω (-θ) * F (-w) = -(Ω θ * F w))
    (h : E → ℝ) (x : E) {θ : E} (hθ : ‖θ‖ = 1) {r : ℝ} (hr : r < 0) :
    methodOfRotationsKernel h Ω F x (x - r • θ) =
      -(Ω θ * F ((h x - h (x - r • θ)) / r) * (((-r) ^ Module.finrank ℝ E : ℝ) : ℂ)⁻¹) := by
  have hsub : x - r • θ = x - (-r) • (-θ) := by simp
  rw [hsub, methodOfRotationsKernel_sub_smul h Ω F x (by simpa using hθ) (neg_pos.2 hr),
    ← hsub, div_neg, hpar, neg_mul]

/-- Signed evaluation of `methodOfRotationsKernel` along a line `y = x - r • θ` for any
`r ≠ 0` and `‖θ‖ = 1`, under opposite parity of `(Ω, F)`:
`K(x, x - r • θ) = Ω θ * F ((h x - h (x - r • θ)) / r) * sgn(r) * |r| ^ (-n)`. -/
theorem methodOfRotationsKernel_sub_smul_of_ne_zero {Ω : E → ℂ} {F : ℝ → ℂ}
    (hpar : ∀ θ w, Ω (-θ) * F (-w) = -(Ω θ * F w))
    (h : E → ℝ) (x : E) {θ : E} (hθ : ‖θ‖ = 1) {r : ℝ} (hr : r ≠ 0) :
    methodOfRotationsKernel h Ω F x (x - r • θ) =
      Ω θ * F ((h x - h (x - r • θ)) / r) * (SignType.sign r : ℂ) *
        ((|r| ^ Module.finrank ℝ E : ℝ) : ℂ)⁻¹ := by
  rcases hr.lt_or_gt with hr | hr
  · rw [methodOfRotationsKernel_sub_smul_of_neg hpar h x hθ hr, sign_neg hr, abs_of_neg hr]
    simp [mul_assoc]
  · rw [methodOfRotationsKernel_sub_smul h Ω F x hθ hr, sign_pos hr, abs_of_pos hr]
    simp

end Kernel

section Riesz

private theorem sq_rpow_neg_add_one_div_two {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (a ^ 2) ^ (-(((n : ℝ) + 1) / 2)) = (a ^ (n + 1))⁻¹ := by
  have hexp : ((2 : ℕ) : ℝ) * -(((n : ℝ) + 1) / 2) = -(((n + 1 : ℕ) : ℝ)) := by push_cast; ring
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha, hexp, Real.rpow_neg ha, Real.rpow_natCast]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Graph Riesz kernel specialization:** for any linear functional `ℓ : E →ₗ[ℝ] ℝ` on a real
normed space `E` of dimension `n = Module.finrank ℝ E`, taking `Ω θ = (ℓ θ : ℂ)` (odd) and
`F q = (1 + q ^ 2) ^ (-(n + 1) / 2)` (even) recovers
`ℓ (x - y) * (‖x - y‖ ^ 2 + (h x - h y) ^ 2) ^ (-(n + 1) / 2)`. On `EuclideanSpace ℝ ι`
(`[Fintype ι]`), taking `ℓ = (EuclideanSpace.proj j).toLinearMap` gives the `j`-th graph Riesz
kernel component. -/
theorem methodOfRotationsKernel_riesz (h : E → ℝ) (ℓ : E →ₗ[ℝ] ℝ) (x y : E) :
    methodOfRotationsKernel h (fun θ ↦ (ℓ θ : ℂ))
        (fun q ↦ (((1 + q ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 1) / 2)) : ℝ) : ℂ)) x y =
      ((ℓ (x - y) : ℝ) : ℂ) *
        (((‖x - y‖ ^ 2 + (h x - h y) ^ 2) ^
          (-(((Module.finrank ℝ E : ℝ) + 1) / 2)) : ℝ) : ℂ) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [methodOfRotationsKernel_def]
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  rw [methodOfRotationsKernel_def, map_smul, smul_eq_mul]
  set n : ℕ := Module.finrank ℝ E
  have hreal : ‖x - y‖⁻¹ * ℓ (x - y) *
      (1 + ((h x - h y) / ‖x - y‖) ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * (‖x - y‖ ^ n)⁻¹ =
      ℓ (x - y) * (‖x - y‖ ^ 2 + (h x - h y) ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
    have hsum : 1 + ((h x - h y) / ‖x - y‖) ^ 2 =
        (‖x - y‖ ^ 2 + (h x - h y) ^ 2) * (‖x - y‖ ^ 2)⁻¹ := by
      rw [div_pow]; field_simp [hr.ne']
    have hpow_pos : 0 < ‖x - y‖ ^ 2 + (h x - h y) ^ 2 := by positivity
    have hrad : ((‖x - y‖ ^ 2)⁻¹) ^ (-(((n : ℝ) + 1) / 2)) = ‖x - y‖ ^ n * ‖x - y‖ := by
      rw [Real.inv_rpow (by positivity), sq_rpow_neg_add_one_div_two hr.le, inv_inv, pow_succ]
    rw [hsum, Real.mul_rpow hpow_pos.le (by positivity), hrad]
    field_simp [hr.ne']
  exact_mod_cast hreal

end Riesz

section RieszKernel

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `h = 0` on a real inner product space `E`, the Riesz specialization of
`methodOfRotationsKernel` in direction `v` is `(rieszConst E)⁻¹` times the Riesz transform
kernel `rieszKernel v (x - y)`. -/
theorem methodOfRotationsKernel_zero_eq_inv_mul_rieszKernel (v x y : E) :
    methodOfRotationsKernel 0 (fun θ ↦ (⟪θ, v⟫ : ℂ))
        (fun q ↦ (((1 + q ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 1) / 2)) : ℝ) : ℂ)) x y =
      (((rieszConst E)⁻¹ * rieszKernel v (x - y) : ℝ) : ℂ) := by
  have hriesz := methodOfRotationsKernel_riesz 0 ((innerₗ E).flip v) x y
  simp only [LinearMap.flip_apply, innerₗ_apply_apply, Pi.zero_apply, sub_self,
    zero_pow two_ne_zero, add_zero] at hriesz
  rw [hriesz]
  have hreal : ⟪x - y, v⟫ * (‖x - y‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 1) / 2)) =
      (rieszConst E)⁻¹ * rieszKernel v (x - y) := by
    rw [sq_rpow_neg_add_one_div_two (norm_nonneg _), rieszKernel_apply, div_eq_mul_inv]
    have hc : rieszConst E ≠ 0 := (rieszConst_pos E).ne'
    field_simp [hc]
  exact_mod_cast hreal

end RieszKernel

end TauCeti
