/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Calderón–Zygmund method-of-rotations kernel

In a real seminormed space `E` of dimension `n = Module.finrank ℝ E`, given `h : E → ℝ`,
`Ω : E → ℂ`, and `F : ℝ → ℂ`, the **method-of-rotations kernel** is

`methodOfRotationsKernel h Ω F x y =
  Ω (‖x - y‖⁻¹ • (x - y)) * F ((h x - h y) / ‖x - y‖) * ((‖x - y‖ ^ n : ℝ) : ℂ)⁻¹`.

This file defines `TauCeti.methodOfRotationsKernel` and establishes its basic algebraic and
geometric properties: vanishing on the diagonal, antisymmetry under opposite parity of `(Ω, F)`,
evaluation along rays `y = x - r • θ`, the 1-dimensional antipodal cancellation identity, and the
specialization to the `j`-th component of the Riesz kernel on a Lipschitz graph in `ℝ^{n+1}`.

## Main declarations

* `TauCeti.methodOfRotationsKernel`: the `n`-dimensional method-of-rotations kernel.
* `TauCeti.methodOfRotationsKernel_swap`: antisymmetry under opposite parity of `(Ω, F)`.
* `TauCeti.methodOfRotationsKernel_sub_smul`: evaluation along a positive ray `y = x - r • θ`.
* `TauCeti.methodOfRotations_neg_dir_eq_neg_radius`: 1-dimensional antipodal cancellation
  identity.
* `TauCeti.methodOfRotationsKernel_riesz`: specialization to the `j`-th graph Riesz kernel
  component `(x j - y j) * (‖x - y‖ ^ 2 + (h x - h y) ^ 2) ^ (-(n + 1) / 2)`.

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

/-- Evaluation of `methodOfRotationsKernel` along a ray `y = x - r • θ` with `0 < r` and
`‖θ‖ = 1`. -/
theorem methodOfRotationsKernel_sub_smul (h : E → ℝ) (Ω : E → ℂ) (F : ℝ → ℂ)
    (x : E) {θ : E} (hθ : ‖θ‖ = 1) {r : ℝ} (hr : 0 < r) :
    methodOfRotationsKernel h Ω F x (x - r • θ) =
      Ω θ * F ((h x - h (x - r • θ)) / r) * ((r ^ Module.finrank ℝ E : ℝ) : ℂ)⁻¹ := by
  have hnorm : ‖r • θ‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
  rw [methodOfRotationsKernel_def, sub_sub_cancel, hnorm, smul_smul, inv_mul_cancel₀ hr.ne',
    one_smul]

/-- **`j`-th graph Riesz kernel component on a Lipschitz graph in `ℝ^{n+1}`:**
taking `Ω θ = (θ j : ℂ)` (odd) and `F q = (1 + q ^ 2) ^ (-(n + 1) / 2)` (even) recovers
`(x j - y j) * (‖x - y‖ ^ 2 + (h x - h y) ^ 2) ^ (-(n + 1) / 2)`. -/
theorem methodOfRotationsKernel_riesz {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (j : Fin n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    methodOfRotationsKernel h (fun θ ↦ (θ j : ℂ))
        (fun q ↦ (((1 + q ^ 2) ^ (-(((n : ℝ) + 1) / 2)) : ℝ) : ℂ)) x y =
      ((x j - y j : ℝ) : ℂ) *
        (((‖x - y‖ ^ 2 + (h x - h y) ^ 2) ^ (-(((n : ℝ) + 1) / 2)) : ℝ) : ℂ) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [methodOfRotationsKernel_def]
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  rw [methodOfRotationsKernel_def, hdim]
  have hcoord : (‖x - y‖⁻¹ • (x - y)) j = ‖x - y‖⁻¹ * (x j - y j) := by
    simp [PiLp.smul_apply, PiLp.sub_apply]
  rw [hcoord]
  have hreal : ‖x - y‖⁻¹ * (x j - y j) *
      (1 + ((h x - h y) / ‖x - y‖) ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * (‖x - y‖ ^ n)⁻¹ =
      (x j - y j) * (‖x - y‖ ^ 2 + (h x - h y) ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
    have hsum : 1 + ((h x - h y) / ‖x - y‖) ^ 2 =
        (‖x - y‖ ^ 2 + (h x - h y) ^ 2) * (‖x - y‖ ^ 2)⁻¹ := by
      rw [div_pow]; field_simp [hr.ne']
    have hpow_pos : 0 < ‖x - y‖ ^ 2 + (h x - h y) ^ 2 := by positivity
    have hrad : ((‖x - y‖ ^ 2)⁻¹) ^ (-(((n : ℝ) + 1) / 2)) = ‖x - y‖ ^ n * ‖x - y‖ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hr.le,
        show ((2 : ℕ) : ℝ) * -(((n : ℝ) + 1) / 2) = -((n : ℝ) + 1) by push_cast; ring,
        Real.rpow_neg hr.le, inv_inv, Real.rpow_add hr, Real.rpow_natCast, Real.rpow_one]
    rw [hsum, Real.mul_rpow hpow_pos.le (by positivity), hrad]
    field_simp [hr.ne']
  exact_mod_cast hreal

end Kernel

section Parity

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Opposite-parity cancellation identity** for the 1D directional integrand: if
`Ω (-θ) * F (-w) = -(Ω θ * F w)`, then for `r : ℝ` the antipodal term at `(-θ, r)` equals
the negative-parameter term at `(θ, -r)`. -/
theorem methodOfRotations_neg_dir_eq_neg_radius {Ω : E → ℂ} {F : ℝ → ℂ}
    (hpar : ∀ θ w, Ω (-θ) * F (-w) = -(Ω θ * F w))
    (h : E → ℝ) (x θ : E) (r : ℝ) :
    Ω (-θ) * F ((h x - h (x - r • (-θ))) / r) * (r : ℂ)⁻¹ =
      Ω θ * F ((h x - h (x - (-r) • θ)) / (-r)) * ((-r : ℝ) : ℂ)⁻¹ := by
  have hpt : x - r • (-θ) = x - (-r) • θ := by simp [smul_neg, neg_smul]
  have hq : (h x - h (x - r • (-θ))) / r = -((h x - h (x - (-r) • θ)) / (-r)) := by
    rw [hpt, div_neg, neg_neg]
  rw [hq, hpar, Complex.ofReal_neg, inv_neg, neg_mul, mul_neg]

end Parity

end TauCeti
