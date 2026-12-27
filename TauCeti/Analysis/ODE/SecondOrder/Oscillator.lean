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
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The equation `φ'' + λ² φ = 0` on an interval

For a complex number `λ`, this file finds every function `φ : ℝ → ℂ` that is `C²` on `ℝ` and
solves the constant coefficient equation `φ'' + λ² φ = 0` on a real interval `(a, b)`. When
`λ ≠ 0` it is the combination of `cos (λ (θ - a))` and `sin (λ (θ - a))` fixed by the Cauchy data
at `a`,

`φ θ = φ a cos (λ (θ - a)) + (φ' a / λ) sin (λ (θ - a))` for `θ ∈ [a, b]`

(`TauCeti.eqOn_cos_add_sin_of_deriv_deriv_add_sq_mul_eq_zero`). For every `λ`, `0` included, its
derivative is `φ' θ = φ' a cos (λ (θ - a)) - λ φ a sin (λ (θ - a))` on `[a, b]`
(`TauCeti.eqOn_deriv_cos_sub_sin_of_deriv_deriv_add_sq_mul_eq_zero`). When `λ = 0` the equation
is `φ'' = 0`, and for `φ` with values in any real normed space the solution is the affine function
`φ a + (θ - a) φ' a` (`TauCeti.eqOn_add_smul_of_deriv_deriv_eq_zero`), with constant derivative
(`TauCeti.eqOn_deriv_of_deriv_deriv_eq_zero`). The equation is only assumed on the open interval,
and the Cauchy data are taken at its end `a`, where the equation is not assumed; the identities
hold on the closed interval.

Separating variables `r^λ φ(θ)` in the Laplacian in a plane sector of opening `ω` leads to this
equation on `(0, ω)`, and the boundary conditions on the two sides of the sector then select the
admissible exponents `λ`; this is how the eigenvalues of the operator pencil of a sector are
computed.

For `λ ≠ 0` the proof writes a solution through the fundamental pair `cos (λ (θ - a))`,
`sin (λ (θ - a)) / λ` (`TauCeti.eqOn_of_fundamental_pair`,
`TauCeti.eqOn_deriv_of_fundamental_pair`), which compares Wronskians on `[a, b]`. For `λ = 0` it
applies the mean value theorem twice on `(a, b)` and extends the identities to `[a, b]` by
continuity.

## References

* E. A. Coddington, N. Levinson, *Theory of Ordinary Differential Equations*, McGraw–Hill,
  1955, Chapter 3.
-/

public section

open Set

namespace TauCeti

variable {a b : ℝ}

section Zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E}
  (hφ : ContDiff ℝ 2 φ) (h : ∀ θ ∈ Ioo a b, deriv (deriv φ) θ = 0)
include hφ h

/-- **The derivative of a solution of `φ'' = 0`.** A function `φ`, `C²` on `ℝ`, that solves
`φ'' = 0` on `(a, b)` has constant derivative `φ' a` on `[a, b]`. -/
theorem eqOn_deriv_of_deriv_deriv_eq_zero : EqOn (deriv φ) (fun _ ↦ deriv φ a) (Icc a b) := by
  intro θ hθ
  rcases eq_or_lt_of_le (hθ.1.trans hθ.2) with rfl | hab
  · rw [le_antisymm hθ.2 hθ.1]
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hEq : EqOn (deriv φ) (fun _ ↦ deriv φ ((a + b) / 2)) (Ioo a b) := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      hφ.differentiable_deriv_two.differentiableOn (fun x hx ↦ h x hx) ht hm
  have hcl := hEq.of_subset_closure ((hφ.continuous_deriv one_le_two).continuousOn)
    continuousOn_const Ioo_subset_Icc_self (closure_Ioo hab.ne).ge
  exact (hcl hθ).trans (hcl ⟨le_rfl, hab.le⟩).symm

/-- **The general solution of `φ'' = 0`.** A function `φ`, `C²` on `ℝ`, that solves `φ'' = 0` on
`(a, b)` is the affine function `φ a + (θ - a) φ' a` on `[a, b]`. For complex values this is the
counterpart for `λ = 0` of `TauCeti.eqOn_cos_add_sin_of_deriv_deriv_add_sq_mul_eq_zero`, whose
formula needs `λ ≠ 0`. -/
theorem eqOn_add_smul_of_deriv_deriv_eq_zero :
    EqOn φ (fun θ ↦ φ a + (θ - a) • deriv φ a) (Icc a b) := by
  intro θ hθ
  rcases eq_or_lt_of_le (hθ.1.trans hθ.2) with rfl | hab
  · simp [le_antisymm hθ.2 hθ.1]
  have hd' := eqOn_deriv_of_deriv_deriv_eq_zero hφ h
  set g : ℝ → E := fun t ↦ φ t - (t - a) • deriv φ a
  have hg : ∀ t, HasDerivAt g (deriv φ t - deriv φ a) t := fun t ↦
    (((hφ.differentiable two_ne_zero).differentiableAt (x := t)).hasDerivAt.sub
      (((hasDerivAt_id t).sub_const a).smul_const (deriv φ a))).congr_deriv (by rw [one_smul])
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hg t).continuousAt
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hEq : EqOn g (fun _ ↦ g ((a + b) / 2)) (Ioo a b) := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x _ ↦ (hg x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(hg x).deriv, hd' (Ioo_subset_Icc_self hx), sub_self]; rfl) ht hm
  have hcl := hEq.of_subset_closure hgc.continuousOn continuousOn_const Ioo_subset_Icc_self
    (closure_Ioo hab.ne).ge
  have := (hcl hθ).trans (hcl ⟨le_rfl, hab.le⟩).symm
  simp only [g, sub_self, zero_smul, sub_zero] at this
  exact sub_eq_iff_eq_add.1 this

end Zero

section Nonzero

variable {lam : ℂ} (hlam : lam ≠ 0) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
  (h : ∀ θ ∈ Ioo a b, deriv (deriv φ) θ + lam ^ 2 * φ θ = 0)
include hlam hφ h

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
  have h1 := eqOn_of_fundamental_pair hc2 hs2 hφ (fun t _ ↦ hc'' t) (fun t _ ↦ hs'' t) hφq
    (by simp [c]) (by simp [hc']) (by simp [s]) (by simp [hs', c]) hθ
  have h2 := eqOn_deriv_of_fundamental_pair hc2 hs2 hφ (fun t _ ↦ hc'' t) (fun t _ ↦ hs'' t) hφq
    (by simp [c]) (by simp [hc']) (by simp [s]) (by simp [hs', c]) hθ
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · simp only [c, s]
    ring
  · rw [hc', hs']
    simp only [c]
    ring

/-- **The general solution of `φ'' + λ² φ = 0`, `λ ≠ 0`.** A function `φ : ℝ → ℂ`, `C²` on `ℝ`,
that solves the equation on `(a, b)` is
`φ θ = φ a cos (λ (θ - a)) + (φ' a / λ) sin (λ (θ - a))` on `[a, b]`. -/
theorem eqOn_cos_add_sin_of_deriv_deriv_add_sq_mul_eq_zero :
    EqOn φ (fun θ ↦ φ a * Complex.cos (lam * (θ - a)) +
      deriv φ a / lam * Complex.sin (lam * (θ - a))) (Icc a b) :=
  fun _ hθ ↦ (eq_and_deriv_eq_cos_add_sin hlam hφ h hθ).1

end Nonzero

/-- **The derivative of the general solution of `φ'' + λ² φ = 0`.** For every `λ ∈ ℂ`, `0`
included, a function `φ : ℝ → ℂ`, `C²` on `ℝ`, that solves the equation on `(a, b)` has
`φ' θ = φ' a cos (λ (θ - a)) - λ φ a sin (λ (θ - a))` on `[a, b]`. -/
theorem eqOn_deriv_cos_sub_sin_of_deriv_deriv_add_sq_mul_eq_zero {lam : ℂ} {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (h : ∀ θ ∈ Ioo a b, deriv (deriv φ) θ + lam ^ 2 * φ θ = 0) :
    EqOn (deriv φ) (fun θ ↦ deriv φ a * Complex.cos (lam * (θ - a)) -
      lam * φ a * Complex.sin (lam * (θ - a))) (Icc a b) := by
  intro θ hθ
  rcases eq_or_ne lam 0 with rfl | hlam
  · simpa using eqOn_deriv_of_deriv_deriv_eq_zero hφ (fun t ht ↦ by simpa using h t ht) hθ
  · exact (eq_and_deriv_eq_cos_add_sin hlam hφ h hθ).2

end TauCeti
