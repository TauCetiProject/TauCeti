/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The equation `φ'' + λ² φ = 0` on an interval

For a complex number `λ`, this file finds every function `φ : ℝ → ℂ` that is `C²` on a real
interval `(a, b)`, continuous on `[a, b]` together with its derivative, and solves the constant
coefficient equation `φ'' + λ² φ = 0` on `(a, b)`. When `λ ≠ 0` it is the combination of
`cos (λ (θ - a))` and `sin (λ (θ - a))` fixed by the Cauchy data at `a`,

`φ θ = φ a cos (λ (θ - a)) + (φ' a / λ) sin (λ (θ - a))` for `θ ∈ [a, b]`

(`TauCeti.eqOn_cos_add_sin_of_deriv_deriv_add_sq_mul_eq_zero`). For every `λ`, `0` included, its
derivative is `φ' θ = φ' a cos (λ (θ - a)) - λ φ a sin (λ (θ - a))` on `[a, b]`
(`TauCeti.eqOn_deriv_cos_sub_sin_of_deriv_deriv_add_sq_mul_eq_zero`). When `λ = 0` the equation
is `φ'' = 0`, whose solutions are the affine functions `φ a + (θ - a) φ' a`
(`TauCeti.eqOn_add_smul_of_deriv_deriv_eq_zero` in `TauCeti.Analysis.Calculus.Deriv.MeanValue`);
the formula above needs `λ ≠ 0`. The equation is only assumed on the open interval, and the Cauchy
data are taken at its end `a`, where the equation is not assumed; the identities hold on the
closed interval.

Separating variables `r^λ φ(θ)` in the Laplacian in a plane sector of opening `ω` leads to this
equation on `(0, ω)`, and the boundary conditions on the two sides of the sector then select the
admissible exponents `λ`; this is how the eigenvalues of the operator pencil of a sector are
computed.

For `λ ≠ 0` the proof writes a solution through the fundamental pair `cos (λ (θ - a))`,
`sin (λ (θ - a)) / λ` (`TauCeti.eqOn_of_fundamental_pair`,
`TauCeti.eqOn_deriv_of_fundamental_pair`), which compares Wronskians on `[a, b]`. For `λ = 0` the
derivative is constant on `[a, b]` (`TauCeti.eqOn_deriv_of_deriv_deriv_eq_zero`).

## References

* E. A. Coddington, N. Levinson, *Theory of Ordinary Differential Equations*, McGraw–Hill,
  1955, Chapter 3.
-/

public section

open Set

namespace TauCeti

variable {a b : ℝ}

section Nonzero

variable {lam : ℂ} (hlam : lam ≠ 0) {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ 2 φ (Ioo a b))
  (hφ₀ : ContinuousOn φ (Icc a b)) (hφ₁ : ContinuousOn (deriv φ) (Icc a b))
  (h : ∀ θ ∈ Ioo a b, deriv (deriv φ) θ + lam ^ 2 * φ θ = 0)
include hlam hφ hφ₀ hφ₁ h

/-- The two identities of the general solution for `λ ≠ 0`, proved together. -/
private lemma eq_and_deriv_eq_cos_add_sin {θ : ℝ} (hθ : θ ∈ Icc a b) :
    φ θ = φ a * Complex.cos (lam * (θ - a)) + deriv φ a / lam * Complex.sin (lam * (θ - a)) ∧
      deriv φ θ = deriv φ a * Complex.cos (lam * (θ - a)) -
        lam * φ a * Complex.sin (lam * (θ - a)) := by
  set c : ℝ → ℂ := fun t ↦ Complex.cos (lam * (t - a))
  set s : ℝ → ℂ := fun t ↦ Complex.sin (lam * (t - a)) / lam
  have hc' : deriv c = fun t : ℝ ↦ -lam * Complex.sin (lam * (t - a)) := deriv_ccos_mul_sub lam a
  have hs' : deriv s = c := funext fun t ↦ by
    rw [deriv_div_const, deriv_csin_mul_sub]
    simp only [c]
    field_simp
  have hc'' (t : ℝ) : deriv (deriv c) t = -lam ^ 2 * c t := by
    rw [deriv_deriv_ccos_mul_sub]
    ring
  have hs'' (t : ℝ) : deriv (deriv s) t = -lam ^ 2 * s t := by
    rw [hs', hc']
    simp only [s]
    field_simp
  have hc2 : ContDiff ℝ 2 c := contDiff_ccos_mul_sub lam a
  have hs2 : ContDiff ℝ 2 s := (contDiff_csin_mul_sub lam a).div_const lam
  have hφq : ∀ t ∈ Ioo a b, deriv (deriv φ) t = (fun _ ↦ -lam ^ 2) t * φ t :=
    fun t ht ↦ by linear_combination h t ht
  have h1 := eqOn_of_fundamental_pair hc2.contDiffOn hc2.continuous.continuousOn
    (hc2.continuous_deriv one_le_two).continuousOn hs2.contDiffOn hs2.continuous.continuousOn
    (hs2.continuous_deriv one_le_two).continuousOn hφ hφ₀ hφ₁ (fun t _ ↦ hc'' t)
    (fun t _ ↦ hs'' t) hφq (by simp [c]) (by simp [hc']) (by simp [s]) (by simp [hs', c]) hθ
  have h2 := eqOn_deriv_of_fundamental_pair hc2.contDiffOn hc2.continuous.continuousOn
    (hc2.continuous_deriv one_le_two).continuousOn hs2.contDiffOn hs2.continuous.continuousOn
    (hs2.continuous_deriv one_le_two).continuousOn hφ hφ₀ hφ₁ (fun t _ ↦ hc'' t)
    (fun t _ ↦ hs'' t) hφq (by simp [c]) (by simp [hc']) (by simp [s]) (by simp [hs', c]) hθ
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · simp only [c, s]
    ring
  · rw [hc', hs']
    simp only [c]
    ring

/-- **The general solution of `φ'' + λ² φ = 0`, `λ ≠ 0`.** A function `φ : ℝ → ℂ` that is `C²`
on `(a, b)`, continuous on `[a, b]` together with its derivative, and solves the equation on
`(a, b)` is
`φ θ = φ a cos (λ (θ - a)) + (φ' a / λ) sin (λ (θ - a))` on `[a, b]`. -/
theorem eqOn_cos_add_sin_of_deriv_deriv_add_sq_mul_eq_zero :
    EqOn φ (fun θ ↦ φ a * Complex.cos (lam * (θ - a)) +
      deriv φ a / lam * Complex.sin (lam * (θ - a))) (Icc a b) :=
  fun _ hθ ↦ (eq_and_deriv_eq_cos_add_sin hlam hφ hφ₀ hφ₁ h hθ).1

end Nonzero

/-- **The derivative of the general solution of `φ'' + λ² φ = 0`.** For every `λ ∈ ℂ`, `0`
included, a function `φ : ℝ → ℂ` that is `C²` on `(a, b)`, continuous on `[a, b]` together with
its derivative, and solves the equation on `(a, b)` has
`φ' θ = φ' a cos (λ (θ - a)) - λ φ a sin (λ (θ - a))` on `[a, b]`. -/
theorem eqOn_deriv_cos_sub_sin_of_deriv_deriv_add_sq_mul_eq_zero {lam : ℂ} {φ : ℝ → ℂ}
    (hφ : ContDiffOn ℝ 2 φ (Ioo a b)) (hφ₀ : ContinuousOn φ (Icc a b))
    (hφ₁ : ContinuousOn (deriv φ) (Icc a b))
    (h : ∀ θ ∈ Ioo a b, deriv (deriv φ) θ + lam ^ 2 * φ θ = 0) :
    EqOn (deriv φ) (fun θ ↦ deriv φ a * Complex.cos (lam * (θ - a)) -
      lam * φ a * Complex.sin (lam * (θ - a))) (Icc a b) := by
  intro θ hθ
  rcases eq_or_ne lam 0 with rfl | hlam
  · simpa using eqOn_deriv_of_deriv_deriv_eq_zero hφ hφ₁ (fun t ht ↦ by simpa using h t ht) hθ
  · exact (eq_and_deriv_eq_cos_add_sin hlam hφ hφ₀ hφ₁ h hθ).2

end TauCeti
