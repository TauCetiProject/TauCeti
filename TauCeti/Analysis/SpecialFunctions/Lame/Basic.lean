/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Lamé's equation and its trigonometric and Dassios forms

For a real modulus `k` with `k ^ 2 < 1` and real `ν`, **Lamé's equation** in Jacobi form
(DLMF 29.2.1) is

`w''(z) + (h − ν(ν + 1) k² sn²(z, k)) w(z) = 0`,

that is, Hill's equation `w'' + (h + Q) w = 0` with the coefficient
`Q(z) = −ν(ν + 1) k² sn²(z, k)`, here `lamePotential ν k z`. Changes of the independent variable
turn it into other forms of the same equation; this file proves two of them.

## Main results

* `lamePotential_zero_modulus`, `lamePotential_zero_right`, `lamePotential_zero_left`,
  `lamePotential_neg_one`: the coefficient vanishes at `k = 0`, at `x = 0`, and for `ν = 0` and
  `ν = -1`.
* `lame_jacobi_form_eq_trigonometric_form`: for `k ^ 2 < 1` and `w(z) = W(π/2 − am(z, k))`
  (DLMF 29.2.5, so that `cos φ = sn z`), the left side of Lamé's equation at `z` equals the left
  side `(1 − k² cos² φ) W'' + k² cos φ sin φ W' + (h − ν(ν + 1) k² cos² φ) W` of the
  trigonometric form (DLMF 29.2.4) at `φ = π/2 − am(z, k)`;
  `lame_jacobi_form_of_trigonometric_form`: hence a solution of the trigonometric form at `φ`
  gives a solution of Lamé's equation at `z`.
* `lame_dassios_form`: if `E` solves Dassios's form
  `(x² − h₃²)(x² − h₂²) E'' + x(2x² − h₃² − h₂²) E' + (−ν(ν + 1) x² + B) E = 0` on `(−h₃, h₃)`,
  `0 < h₃ < h₂`, then `w(z) = E(h₃ sn(z, k))` with `k = h₃/h₂` solves Lamé's equation with
  `h = B/h₂²` on `(−K, K)`.

Both are the chain rule for the second derivative (`TauCeti.hasDerivAt_deriv_mul_comp` with
prefactor `1`) together with `sn² + cn² = 1` and `dn² + k² sn² = 1`.

The trigonometric form follows lean-DLMF (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Lame/DifferentialEquations.lean`,
`Real.isLameSolution_comp_lamePhi`, by Bastiaan J. Braams.

## References

* NIST *Digital Library of Mathematical Functions*, §29.2, <https://dlmf.nist.gov/29.2>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §23.4.
* G. Dassios, *Ellipsoidal Harmonics*, Cambridge University Press, 2012, §2.4, (2.63), and
  Appendix E.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Real

namespace TauCeti

open TauCeti.Real (jacobiSn jacobiCn jacobiDn jacobiAm legendreK)

/-- The coefficient `Q(x) = −ν(ν + 1) k² sn²(x, k)` of Lamé's equation, so that Lamé's
equation `w'' + (h − ν(ν + 1) k² sn²(x, k)) w = 0` (DLMF 29.2.1) is Hill's equation
`w'' + (h + Q(x)) w = 0`. -/
def lamePotential (ν k x : ℝ) : ℝ :=
  -(ν * (ν + 1) * k ^ 2 * jacobiSn k x ^ 2)

/-- The defining formula of `lamePotential`. -/
theorem lamePotential_def (ν k x : ℝ) :
    lamePotential ν k x = -(ν * (ν + 1) * k ^ 2 * jacobiSn k x ^ 2) := (rfl)

/-- At modulus `0` the coefficient of Lamé's equation vanishes. -/
@[simp]
theorem lamePotential_zero_modulus (ν x : ℝ) : lamePotential ν 0 x = 0 := by
  simp [lamePotential_def]

/-- At `x = 0` the coefficient of Lamé's equation vanishes, since `sn 0 = 0`. -/
@[simp]
theorem lamePotential_zero_right (ν k : ℝ) : lamePotential ν k 0 = 0 := by
  simp [lamePotential_def]

/-- For degree `ν = 0` the coefficient of Lamé's equation vanishes. -/
@[simp]
theorem lamePotential_zero_left (k x : ℝ) : lamePotential 0 k x = 0 := by
  simp [lamePotential_def]

/-- For degree `ν = -1` the coefficient of Lamé's equation vanishes. -/
@[simp]
theorem lamePotential_neg_one (k x : ℝ) : lamePotential (-1) k x = 0 := by
  simp [lamePotential_def]

/-- **The trigonometric form of Lamé's equation** (DLMF 29.2.4–29.2.5), pointwise: for a modulus
with `k ^ 2 < 1` and `W` twice continuously differentiable at `φ = π/2 − am(z, k)`, the left side
`w'' + (h + Q) w` of Lamé's equation for `w(z) = W(π/2 − am(z, k))` at `z` equals the left side
`(1 − k² cos² φ) W'' + k² cos φ sin φ W' + (h − ν(ν + 1) k² cos² φ) W` of the trigonometric form
at `φ`. The proof follows lean-DLMF's `Real.isLameSolution_comp_lamePhi` (by Bastiaan J. Braams).
-/
theorem lame_jacobi_form_eq_trigonometric_form {k : ℝ} (hk : k ^ 2 < 1) (ν h : ℝ) {W : ℝ → ℝ}
    {z : ℝ} (hW : ContDiffAt ℝ 2 W (π / 2 - jacobiAm k z)) :
    deriv (deriv fun z ↦ W (π / 2 - jacobiAm k z)) z +
        (h + lamePotential ν k z) * W (π / 2 - jacobiAm k z) =
      (1 - k ^ 2 * Real.cos (π / 2 - jacobiAm k z) ^ 2) * deriv (deriv W) (π / 2 - jacobiAm k z) +
        k ^ 2 * Real.cos (π / 2 - jacobiAm k z) * Real.sin (π / 2 - jacobiAm k z) *
          deriv W (π / 2 - jacobiAm k z) +
        (h - ν * (ν + 1) * k ^ 2 * Real.cos (π / 2 - jacobiAm k z) ^ 2) *
          W (π / 2 - jacobiAm k z) := by
  set φ : ℝ → ℝ := fun y ↦ π / 2 - jacobiAm k y with hφ_def
  have hφ (y : ℝ) : HasDerivAt φ (-jacobiDn k y) y := (Real.hasDerivAt_jacobiAm hk y).const_sub _
  have hdφ : deriv φ = fun y ↦ -jacobiDn k y := funext fun y ↦ (hφ y).deriv
  have hdφ' : HasDerivAt (deriv φ) (k ^ 2 * jacobiSn k z * jacobiCn k z) z := by
    rw [hdφ]
    convert (Real.hasDerivAt_jacobiDn hk z).neg using 1
    ring
  -- the chain rule for the second derivative, with constant prefactor `1`
  have h2 := hasDerivAt_deriv_mul_comp (p := fun _ ↦ (1 : ℝ)) (φ := φ) (F := W)
    (.of_forall fun _ ↦ differentiableAt_const _) (.of_forall fun y ↦ (hφ y).differentiableAt)
    ((hφ z).continuousAt.tendsto.eventually (hW.eventually_differentiableAt (by norm_num)))
    (by simp) hdφ'.differentiableAt hW.differentiableAt_deriv_two
  simp only [one_mul, deriv_const', mul_zero, zero_mul, zero_add] at h2
  rw [h2.deriv, hdφ'.deriv, hdφ]
  have hcos : Real.cos (φ z) = jacobiSn k z := by
    rw [hφ_def, Real.cos_pi_div_two_sub, Real.jacobiSn_def]
  have hsin : Real.sin (φ z) = jacobiCn k z := by
    rw [hφ_def, Real.sin_pi_div_two_sub, Real.jacobiCn_def]
  rw [hcos, hsin, lamePotential_def, neg_sq, Real.jacobiDn_sq hk.le]
  ring

/-- **The trigonometric form of Lamé's equation** (DLMF 29.2.4–29.2.5): for a modulus with
`k ^ 2 < 1`, if `W` is twice continuously differentiable at `φ = π/2 − am(z, k)` and solves
`(1 − k² cos² φ) W'' + k² cos φ sin φ W' + (h − ν(ν + 1) k² cos² φ) W = 0` at `φ`, then
`w(z) = W(π/2 − am(z, k))` solves Lamé's equation `w'' + (h + Q) w = 0` at `z`. -/
theorem lame_jacobi_form_of_trigonometric_form {k : ℝ} (hk : k ^ 2 < 1) (ν h : ℝ) {W : ℝ → ℝ}
    {z : ℝ} (hW : ContDiffAt ℝ 2 W (π / 2 - jacobiAm k z))
    (hEq : (1 - k ^ 2 * Real.cos (π / 2 - jacobiAm k z) ^ 2) *
        deriv (deriv W) (π / 2 - jacobiAm k z) +
      k ^ 2 * Real.cos (π / 2 - jacobiAm k z) * Real.sin (π / 2 - jacobiAm k z) *
        deriv W (π / 2 - jacobiAm k z) +
      (h - ν * (ν + 1) * k ^ 2 * Real.cos (π / 2 - jacobiAm k z) ^ 2) *
        W (π / 2 - jacobiAm k z) = 0) :
    deriv (deriv fun z ↦ W (π / 2 - jacobiAm k z)) z +
      (h + lamePotential ν k z) * W (π / 2 - jacobiAm k z) = 0 :=
  (lame_jacobi_form_eq_trigonometric_form hk ν h hW).trans hEq

/-- **Dassios's form of Lamé's equation** (Dassios (2.63)): if `E` is twice continuously
differentiable on `(−h₃, h₃)`, `0 < h₃ < h₂`, and solves
`(x² − h₃²)(x² − h₂²) E'' + x(2x² − h₃² − h₂²) E' + (−ν(ν + 1) x² + B) E = 0` there, then
`w(z) = E(h₃ sn(z, k))` with `k = h₃/h₂` solves Lamé's equation with `h = B/h₂²` on `(−K, K)`. -/
theorem lame_dassios_form {h₂ h₃ : ℝ} (h₃pos : 0 < h₃) (h₃₂ : h₃ < h₂) (ν B : ℝ) {E : ℝ → ℝ}
    (hE : ContDiffOn ℝ 2 E (Ioo (-h₃) h₃))
    (hEq : ∀ x ∈ Ioo (-h₃) h₃, (x ^ 2 - h₃ ^ 2) * (x ^ 2 - h₂ ^ 2) * deriv (deriv E) x +
      x * (2 * x ^ 2 - h₃ ^ 2 - h₂ ^ 2) * deriv E x + (-(ν * (ν + 1)) * x ^ 2 + B) * E x = 0) :
    let k := h₃ / h₂
    let w : ℝ → ℝ := fun z => E (h₃ * jacobiSn k z)
    ∀ z ∈ Ioo (-legendreK k) (legendreK k),
      deriv (deriv w) z + (B / h₂ ^ 2 + lamePotential ν k z) * w z = 0 := by
  intro k w z hz
  have hh₂ : 0 < h₂ := h₃pos.trans h₃₂
  have hk0 : 0 < k := div_pos h₃pos hh₂
  have hk1 : k < 1 := (div_lt_one hh₂).2 h₃₂
  have hk : k ^ 2 < 1 := by nlinarith
  have hkh : k * h₂ = h₃ := div_mul_cancel₀ h₃ hh₂.ne'
  -- the point `x = h₃ sn z` lies in `(−h₃, h₃)`
  have hx : h₃ * jacobiSn k z ∈ Ioo (-h₃) h₃ := by
    have h := (OrderIso.mulLeft₀ h₃ h₃pos).strictMono.mapsTo_Ioo (Real.mapsTo_jacobiSn_Ioo hk hz)
    simpa using h
  have hEx : ContDiffAt ℝ 2 E (h₃ * jacobiSn k z) := hE.contDiffAt (isOpen_Ioo.mem_nhds hx)
  set φ : ℝ → ℝ := fun y ↦ h₃ * jacobiSn k y with hφ_def
  have hφ (y : ℝ) : HasDerivAt φ (h₃ * (jacobiCn k y * jacobiDn k y)) y :=
    (Real.hasDerivAt_jacobiSn hk y).const_mul h₃
  have hdφ : deriv φ = fun y ↦ h₃ * (jacobiCn k y * jacobiDn k y) := funext fun y ↦ (hφ y).deriv
  have hdφ' : HasDerivAt (deriv φ)
      (h₃ * (-jacobiSn k z * (1 + k ^ 2 - 2 * k ^ 2 * jacobiSn k z ^ 2))) z := by
    rw [hdφ]
    exact (Real.hasDerivAt_jacobiCn_mul_jacobiDn hk z).const_mul h₃
  -- the chain rule for the second derivative, with constant prefactor `1`
  have h2 := hasDerivAt_deriv_mul_comp (p := fun _ ↦ (1 : ℝ)) (φ := φ) (F := E)
    (.of_forall fun _ ↦ differentiableAt_const _) (.of_forall fun y ↦ (hφ y).differentiableAt)
    ((hφ z).continuousAt.tendsto.eventually (hEx.eventually_differentiableAt (by norm_num)))
    (by simp) hdφ'.differentiableAt hEx.differentiableAt_deriv_two
  simp only [one_mul, deriv_const', mul_zero, zero_mul, zero_add] at h2
  simp only [w]
  rw [h2.deriv, hdφ'.deriv, (hφ z).deriv, hφ_def]
  have hsq := Real.deriv_jacobiSn_sq hk z
  rw [(Real.hasDerivAt_jacobiSn hk z).deriv] at hsq
  refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero 2 hh₂.ne')
  rw [lamePotential_def]
  beta_reduce
  have hB : h₂ ^ 2 * (B / h₂ ^ 2) = B := mul_div_cancel₀ B (pow_ne_zero 2 hh₂.ne')
  -- with `h₃ = k h₂` and `x = h₃ sn z`, the coefficients of `E''` and `E'`, scaled by `h₂²`, are
  -- those of Dassios's form at `x`
  clear_value k w φ
  subst hkh
  set s := jacobiSn k z
  have hE'' : h₂ ^ 2 * (k * h₂ * (jacobiCn k z * jacobiDn k z)) ^ 2 =
      ((k * h₂ * s) ^ 2 - (k * h₂) ^ 2) * ((k * h₂ * s) ^ 2 - h₂ ^ 2) := by
    linear_combination k ^ 2 * h₂ ^ 4 * hsq
  have hE' : h₂ ^ 2 * (k * h₂ * (-s * (1 + k ^ 2 - 2 * k ^ 2 * s ^ 2))) =
      k * h₂ * s * (2 * (k * h₂ * s) ^ 2 - (k * h₂) ^ 2 - h₂ ^ 2) := by
    ring
  linear_combination hEq _ hx + deriv (deriv E) (k * h₂ * s) * hE'' +
    deriv E (k * h₂ * s) * hE' + E (k * h₂ * s) * hB

end TauCeti
