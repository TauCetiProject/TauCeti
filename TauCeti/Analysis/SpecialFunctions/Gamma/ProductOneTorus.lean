/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.DiagonalHyperplane

/-!
# The Gamma integral over the product-one torus

For complex `aᵢ` with positive real parts and positive reals `xᵢ`, `i ∈ Fin (n + 1)`,

```text
(n + 1) ∫_{∏ rᵢ = 1} Γ(∑ᵢ aᵢ) (∑ᵢ xᵢ rᵢ)^(-∑ᵢ aᵢ) ∏ᵢ rᵢ^aᵢ ∏_{i < n} drᵢ / rᵢ
  = ∏ᵢ Γ(aᵢ) xᵢ^(-aᵢ).
```

The torus `∏ᵢ rᵢ = 1` in `(0, ∞)ⁿ⁺¹` is parametrized by the logarithms `y` of its first `n`
coordinates, `r = exp (Fin.snoc y (-∑ⱼ yⱼ))`, so its measure `∏_{i < n} drᵢ / rᵢ` is Lebesgue
measure in `y`.

Integrating a function of `∑ᵢ xᵢ rᵢ` over the torus turns a product of Gamma integrals into one
Gamma integral. This is the identity behind the fibre integration of Eisenstein–Kronecker series
over the unit torus of a number field: with `xᵢ = |λᵢ|²` and `rᵢ` the coefficients of a diagonal
Hermitian form, `∑ᵢ xᵢ rᵢ` is the form at `λ`.

## Main results

* `TauCeti.integral_cexp_mul_mul_cexp_neg_mul_exp`: `∫_ℝ e^{a c} exp(-x e^c) dc = Γ(a) x^(-a)`.
* `TauCeti.integral_Gamma_mul_cpow_mul_prod_cpow_exp_snoc`: the Gamma integral over the
  product-one torus displayed above.
* `TauCeti.integrable_Gamma_mul_cpow_mul_prod_cpow_exp_snoc`: its integrand is integrable.

## Implementation notes

In logarithmic coordinates `∏ᵢ Γ(aᵢ) xᵢ^(-aᵢ) = ∫_{ℝⁿ⁺¹} ∏ᵢ e^{aᵢ vᵢ} exp(-xᵢ e^{vᵢ}) dv` is a
product of one-dimensional Gamma integrals. Splitting `ℝⁿ⁺¹` into the sum-zero hyperplane and the
diagonal (`TauCeti.integral_eq_smul_integral_integral_const_add_snoc_neg_sum`) leaves along the
diagonal one more Gamma integral, in the variable `∑ᵢ xᵢ rᵢ`.
-/

public section

noncomputable section

open Complex MeasureTheory Finset

namespace TauCeti

/-- The integrand `e^{a c} exp(-x e^c)` is `e^c • g(e^c)` for the Gamma integrand
`g(t) = t^(a - 1) exp(-x t)`. -/
private theorem cexp_mul_mul_cexp_neg_mul_exp (a : ℂ) (x c : ℝ) :
    cexp (a * c) * cexp (-(x * Real.exp c)) =
      Real.exp c • (((Real.exp c : ℝ) : ℂ) ^ (a - 1) * cexp (-(x * (Real.exp c : ℝ)))) := by
  rw [ofReal_exp_cpow, real_smul, ← mul_assoc, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  ring_nf

/-- The function `c ↦ e^{a c} exp(-x e^c)` is integrable on `ℝ` when `Re a > 0` and `x > 0`. -/
theorem integrable_cexp_mul_mul_cexp_neg_mul_exp {a : ℂ} (ha : 0 < a.re) {x : ℝ} (hx : 0 < x) :
    Integrable fun c : ℝ ↦ cexp (a * c) * cexp (-(x * Real.exp c)) := by
  simp_rw [cexp_mul_mul_cexp_neg_mul_exp]
  refine (integrable_comp_exp fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * cexp (-(x * t))).2 ?_
  have h := (MellinConvergent.comp_mul_left (f := fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ))
    (s := a) hx).2 ?_
  · refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [ofReal_exp, mul_comm]
  · refine (GammaIntegral_convergent ha).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [mul_comm]

/-- **Gamma integral in logarithmic coordinates.** For `Re a > 0` and `x > 0`,
`∫_ℝ e^{a c} exp(-x e^c) dc = Γ(a) x^(-a)`. -/
theorem integral_cexp_mul_mul_cexp_neg_mul_exp {a : ℂ} (ha : 0 < a.re) {x : ℝ} (hx : 0 < x) :
    ∫ c : ℝ, cexp (a * c) * cexp (-(x * Real.exp c)) = Gamma a * (x : ℂ) ^ (-a) := by
  simp_rw [cexp_mul_mul_cexp_neg_mul_exp]
  rw [integral_comp_exp fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * cexp (-(x * t)),
    integral_cpow_mul_exp_neg_mul_Ioi ha hx, one_div,
    inv_cpow _ _ (by simp [arg_ofReal_of_nonneg hx.le, Real.pi_pos.ne]), ← cpow_neg, mul_comm]

variable {n : ℕ} {a : Fin (n + 1) → ℂ} {x : Fin (n + 1) → ℝ}

/-- Along the diagonal through `p`, the integrand `∏ᵢ e^{aᵢ vᵢ} exp(-xᵢ e^{vᵢ})` integrates to
`Γ(∑ᵢ aᵢ) (∑ᵢ xᵢ e^{pᵢ})^(-∑ᵢ aᵢ) ∏ᵢ (e^{pᵢ})^aᵢ`. -/
private theorem integral_prod_cexp_mul_cexp_neg_mul_exp_const_add (ha : ∀ i, 0 < (a i).re)
    (hx : ∀ i, 0 < x i) (p : Fin (n + 1) → ℝ) :
    ∫ c : ℝ, ∏ i, cexp (a i * ((c + p i : ℝ) : ℂ)) * cexp (-(x i * Real.exp (c + p i))) =
      Gamma (∑ i, a i) * ((∑ i, x i * Real.exp (p i) : ℝ) : ℂ) ^ (-∑ i, a i) *
        ∏ i, ((Real.exp (p i) : ℝ) : ℂ) ^ a i := by
  have hX : 0 < ∑ i, x i * Real.exp (p i) :=
    sum_pos (fun i _ ↦ mul_pos (hx i) (Real.exp_pos _)) univ_nonempty
  have hA : 0 < (∑ i, a i).re := by
    rw [re_sum]
    exact sum_pos (fun i _ ↦ ha i) univ_nonempty
  have hpt : ∀ c : ℝ,
      ∏ i, cexp (a i * ((c + p i : ℝ) : ℂ)) * cexp (-(x i * Real.exp (c + p i))) =
        cexp ((∑ i, a i) * c) * cexp (-((∑ i, x i * Real.exp (p i) : ℝ) * Real.exp c)) *
          ∏ i, ((Real.exp (p i) : ℝ) : ℂ) ^ a i := by
    intro c
    simp only [ofReal_exp_cpow, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [sum_mul, ← sum_neg_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [Complex.exp_add]; ring
  simp_rw [hpt]
  rw [integral_mul_const, integral_cexp_mul_mul_cexp_neg_mul_exp hA hX]

/-- The integrand `v ↦ ∏ᵢ e^{aᵢ vᵢ} exp(-xᵢ e^{vᵢ})` on `ℝⁿ⁺¹`, whose integral is
`∏ᵢ Γ(aᵢ) xᵢ^(-aᵢ)`, is integrable. -/
private theorem integrable_prod_cexp_mul_cexp_neg_mul_exp (ha : ∀ i, 0 < (a i).re)
    (hx : ∀ i, 0 < x i) :
    Integrable fun v : Fin (n + 1) → ℝ ↦ ∏ i, cexp (a i * v i) * cexp (-(x i * Real.exp (v i))) :=
  Integrable.fintype_prod (f := fun i (t : ℝ) ↦ cexp (a i * t) * cexp (-(x i * Real.exp t)))
    fun i ↦ integrable_cexp_mul_mul_cexp_neg_mul_exp (ha i) (hx i)

/-- **The Gamma integral over the product-one torus.** For `Re aᵢ > 0` and `xᵢ > 0`,
`(n + 1) ∫ Γ(∑ᵢ aᵢ) (∑ᵢ xᵢ rᵢ)^(-∑ᵢ aᵢ) ∏ᵢ rᵢ^aᵢ dy = ∏ᵢ Γ(aᵢ) xᵢ^(-aᵢ)`, where
`r = exp (Fin.snoc y (-∑ⱼ yⱼ))` runs over the torus `∏ᵢ rᵢ = 1` in its logarithmic coordinates
`y ∈ ℝⁿ`. -/
theorem integral_Gamma_mul_cpow_mul_prod_cpow_exp_snoc (ha : ∀ i, 0 < (a i).re)
    (hx : ∀ i, 0 < x i) :
    ((n : ℂ) + 1) * ∫ y : Fin n → ℝ, Gamma (∑ i, a i) *
        ((∑ i, x i * Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i) : ℝ) : ℂ) ^
          (-∑ i, a i) *
        ∏ i, ((Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i) : ℝ) : ℂ) ^ a i =
      ∏ i, Gamma (a i) * (x i : ℂ) ^ (-a i) := by
  have hval : ∫ v : Fin (n + 1) → ℝ, ∏ i, cexp (a i * v i) * cexp (-(x i * Real.exp (v i))) =
      ∏ i, Gamma (a i) * (x i : ℂ) ^ (-a i) := by
    rw [integral_fintype_prod_volume_eq_prod
      (fun i (t : ℝ) ↦ cexp (a i * t) * cexp (-(x i * Real.exp t)))]
    exact prod_congr rfl fun i _ ↦ integral_cexp_mul_mul_cexp_neg_mul_exp (ha i) (hx i)
  rw [← hval, integral_eq_smul_integral_integral_const_add_snoc_neg_sum
    (integrable_prod_cexp_mul_cexp_neg_mul_exp ha hx)]
  simp_rw [integral_prod_cexp_mul_cexp_neg_mul_exp_const_add ha hx]
  rw [real_smul, ofReal_add, ofReal_natCast, ofReal_one]

/-- The integrand of the Gamma integral over the product-one torus,
`y ↦ Γ(∑ᵢ aᵢ) (∑ᵢ xᵢ rᵢ)^(-∑ᵢ aᵢ) ∏ᵢ rᵢ^aᵢ` with `r = exp (Fin.snoc y (-∑ⱼ yⱼ))`, is integrable
for `Re aᵢ > 0` and `xᵢ > 0`. -/
theorem integrable_Gamma_mul_cpow_mul_prod_cpow_exp_snoc (ha : ∀ i, 0 < (a i).re)
    (hx : ∀ i, 0 < x i) :
    Integrable fun y : Fin n → ℝ ↦ Gamma (∑ i, a i) *
        ((∑ i, x i * Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i) : ℝ) : ℂ) ^
          (-∑ i, a i) *
        ∏ i, ((Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i) : ℝ) : ℂ) ^ a i := by
  have h := (integrable_comp_const_add_snoc_neg_sum
    (integrable_prod_cexp_mul_cexp_neg_mul_exp ha hx)).integral_prod_left
  simp_rw [integral_prod_cexp_mul_cexp_neg_mul_exp_const_add ha hx] at h
  exact h

end TauCeti
