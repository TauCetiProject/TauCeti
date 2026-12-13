/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.ODE.Hill
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Lamé's equation: Hill normalization, trigonometric and Dassios forms

For a real modulus `k` with `k ^ 2 < 1` and real `ν`, **Lamé's equation** in Jacobi form
(DLMF 29.2.1) is

`w''(z) + (h − ν(ν + 1) k² sn²(z, k)) w(z) = 0`,

that is, Hill's equation `w'' + (h + Q) w = 0` with the coefficient
`Q(z) = −ν(ν + 1) k² sn²(z, k)`, here `lamePotential ν k z`. Changes of the independent variable
turn it into other forms of the same equation.

## Main results

* `lamePotential_zero_modulus`, `lamePotential_zero_right`, `lamePotential_zero_left`,
  `lamePotential_neg_one`: the coefficient vanishes at `k = 0`, at `x = 0`, and for `ν = 0` and
  `ν = -1`.
* `continuous_lamePotential` and `lamePotential_periodic_two_mul_legendreK`: the Lamé potential is
  continuous and, for `k ^ 2 < 1`, has period `2 * legendreK k`.
* `lamePotential_neg`, `lamePotential_even`, and `lamePotential_legendreK_sub`: the Lamé
  potential is even for every real modulus and symmetric about `legendreK k` when `k ^ 2 < 1`.
* `continuous_lameHillPotential` and `lameHillPotential_periodic`: the rescaled potential is
  continuous and, for `k ^ 2 < 1`, has period `π`. `isHillSolution_lameHillPotential_iff` gives
  the solution equivalence under rescaling, with eigenvalue multiplied by `lameScale k`.
* `lame_jacobi_form_eq_trigonometric_form`: for `k ^ 2 < 1` and `w(z) = W(π/2 − am(z, k))`
  (DLMF 29.2.5, so that `cos φ = sn z`), with `W` differentiable near `φ = π/2 − am(z, k)` and
  `W′` differentiable at `φ`, the left side of Lamé's equation at `z` equals the left side
  `(1 − k² cos² φ) W'' + k² cos φ sin φ W' + (h − ν(ν + 1) k² cos² φ) W` of the trigonometric form
  (DLMF 29.2.4) at `φ`. So the two equations have the same solutions under this change of
  variables.
* `sq_mul_lame_jacobi_form_eq_dassios_form`: for `k ^ 2 < 1` and `w(z) = E(x)` with
  `x = h₃ sn(z, k)`, `h₃ = k h₂`, `E` differentiable near `x` and `E′` differentiable at `x`,
  `h₂²` times the left side of Lamé's equation at `z` equals the left side
  `(x² − h₃²)(x² − h₂²) E'' + x(2x² − h₃² − h₂²) E' + (−ν(ν + 1) x² + h₂² h) E` of Dassios's form
  at `x`.
* `lame_dassios_form`: if `E` is `C²` on `(−h₃, h₃)`, `0 < h₃ < h₂`, and solves Dassios's form
  `(x² − h₃²)(x² − h₂²) E'' + x(2x² − h₃² − h₂²) E' + (−ν(ν + 1) x² + B) E = 0` there, then
  `w(z) = E(h₃ sn(z, k))` with `k = h₃/h₂` solves Lamé's equation with `h = B/h₂²` on `(−K, K)`.

The trigonometric form relates Lamé's equation to its form in the angle `φ`, and Dassios's form
to the separated equation of ellipsoidal coordinates, where `x` ranges over `(−h₃, h₃)`, the
signed range of the smallest ellipsoidal coordinate used in this change of variable. Both rest on
`sn² + cn² = 1` and `dn² + k² sn² = 1`.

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

/-- The Lamé potential is continuous for every real modulus `k`. -/
theorem continuous_lamePotential (ν k : ℝ) : Continuous (lamePotential ν k) := by
  rw [funext (lamePotential_def ν k)]
  exact (continuous_const.mul ((Real.continuous_jacobiSn k).pow 2)).neg

/-- For `k ^ 2 < 1`, the Lamé potential has period `2 * legendreK k`, since
`jacobiSn k` changes sign under that shift. -/
theorem lamePotential_periodic_two_mul_legendreK {k : ℝ} (hk : k ^ 2 < 1) (ν : ℝ) :
    Function.Periodic (lamePotential ν k) (2 * legendreK k) := by
  intro x
  simp only [lamePotential_def, Real.jacobiSn_antiperiodic hk _, neg_sq]

/-- Negating the argument leaves the Lamé potential unchanged for every real modulus `k`. -/
@[simp]
theorem lamePotential_neg (ν k x : ℝ) : lamePotential ν k (-x) = lamePotential ν k x := by
  simp only [lamePotential_def, Real.jacobiSn_neg, neg_sq]

/-- The Lamé potential is even for every real modulus `k`. -/
theorem lamePotential_even (ν k : ℝ) : Function.Even (lamePotential ν k) :=
  fun x ↦ lamePotential_neg ν k x

/-- For `k ^ 2 < 1`, the Lamé potential is symmetric about `legendreK k`. -/
theorem lamePotential_legendreK_sub {k : ℝ} (hk : k ^ 2 < 1) (ν x : ℝ) :
    lamePotential ν k (legendreK k - x) = lamePotential ν k (legendreK k + x) := by
  have hreflect : 2 * legendreK k - (legendreK k + x) = legendreK k - x := by ring
  calc
    lamePotential ν k (legendreK k - x) =
        lamePotential ν k (-(legendreK k + x)) := by
      rw [← hreflect, (lamePotential_periodic_two_mul_legendreK hk ν).sub_eq']
    _ = lamePotential ν k (legendreK k + x) := lamePotential_even ν k _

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

/-- The period- and eigenvalue-normalization factor for the Lamé equation in Hill form. -/
def lameScale (k : ℝ) : ℝ :=
  (2 * legendreK k / π) ^ 2

/-- The factor `lameScale k` is the square of the argument rescaling `2K/π`. -/
@[simp]
theorem lameScale_def (k : ℝ) : lameScale k = (2 * legendreK k / π) ^ 2 := (rfl)

/-- The Hill potential obtained from `lamePotential` by scaling the argument by `2K/π`
and the coefficient by `lameScale k`, with `K = legendreK k`. -/
def lameHillPotential (ν k x : ℝ) : ℝ :=
  lameScale k * lamePotential ν k (2 * legendreK k / π * x)

/-- Evaluate the normalized Hill potential at `x` using `lamePotential` at the rescaled point. -/
@[simp]
theorem lameHillPotential_apply (ν k x : ℝ) :
    lameHillPotential ν k x = lameScale k * lamePotential ν k (2 * legendreK k / π * x) := (rfl)

/-- Express the normalized Hill potential as a rescaling of the argument and coefficient
of `lamePotential`. -/
theorem lameHillPotential_eq (ν k : ℝ) :
    lameHillPotential ν k = fun x ↦ lameScale k * lamePotential ν k (2 * legendreK k / π * x) :=
  funext (lameHillPotential_apply ν k)

/-- The Hill-normalized Lamé potential is continuous for every real `k`. -/
theorem continuous_lameHillPotential (ν k : ℝ) : Continuous (lameHillPotential ν k) := by
  rw [lameHillPotential_eq]
  exact continuous_const.mul ((continuous_lamePotential ν k).comp
    (continuous_const.mul continuous_id))

/-- For `k ^ 2 < 1`, the Hill-normalized Lamé potential is `π`-periodic. -/
theorem lameHillPotential_periodic {k : ℝ} (hk : k ^ 2 < 1) (ν : ℝ) :
    Function.Periodic (lameHillPotential ν k) π := by
  intro x
  have hshift : 2 * legendreK k / π * (x + π) =
      2 * legendreK k / π * x + 2 * legendreK k := by
    rw [mul_add, div_mul_cancel₀ _ Real.pi_ne_zero]
  rw [lameHillPotential_apply, lameHillPotential_apply, hshift,
    lamePotential_periodic_two_mul_legendreK hk ν (2 * legendreK k / π * x)]

/-- For `k ^ 2 < 1`, rescaling the argument by `2K/π` in Lamé’s equation (DLMF 29.2.1)
is equivalent to solving Hill’s equation for `lameHillPotential` with eigenvalue scaled by
`lameScale k`, where `K = legendreK k`. -/
-- Match the normalized equation before simp expands the scale factor.
@[simp↓]
theorem isHillSolution_lameHillPotential_iff {k ν : ℝ} {h : ℂ} {w : ℝ → ℂ} (hk : k ^ 2 < 1) :
    IsHillSolution (lameHillPotential ν k) ((lameScale k : ℂ) * h)
        (fun x ↦ w (2 * legendreK k / π * x)) ↔ IsHillSolution (lamePotential ν k) h w := by
  rw [lameHillPotential_eq, lameScale_def, Complex.ofReal_pow]
  exact isHillSolution_comp_const_mul_iff
    (div_pos (mul_pos two_pos (Real.legendreK_pos hk)) Real.pi_pos).ne'

/-- **The trigonometric form of Lamé's equation** (DLMF 29.2.4–29.2.5), pointwise: for a modulus
with `k ^ 2 < 1` and `W` differentiable near `φ = π/2 − am(z, k)` with `W′` differentiable at `φ`,
the left side `w'' + (h + Q) w` of Lamé's equation for `w(z) = W(π/2 − am(z, k))` at `z` equals
the left side `(1 − k² cos² φ) W'' + k² cos φ sin φ W' + (h − ν(ν + 1) k² cos² φ) W` of the
trigonometric form at `φ`. In particular `w` solves Lamé's equation at `z` exactly when `W` solves
the trigonometric form at `φ`. The proof follows lean-DLMF's `Real.isLameSolution_comp_lamePhi`
(by Bastiaan J. Braams). -/
theorem lame_jacobi_form_eq_trigonometric_form {k : ℝ} (hk : k ^ 2 < 1) (ν h : ℝ) {W : ℝ → ℝ}
    {z : ℝ} (hW : ∀ᶠ y in 𝓝 (π / 2 - jacobiAm k z), DifferentiableAt ℝ W y)
    (hW' : DifferentiableAt ℝ (deriv W) (π / 2 - jacobiAm k z)) :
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
  rw [(hasDerivAt_deriv_comp (.of_forall fun y ↦ (hφ y).differentiableAt)
    ((hφ z).continuousAt.tendsto.eventually hW) hdφ'.differentiableAt hW').deriv, hdφ'.deriv, hdφ,
    smul_eq_mul, smul_eq_mul]
  have hcos : Real.cos (φ z) = jacobiSn k z := by
    rw [hφ_def, Real.cos_pi_div_two_sub, Real.jacobiSn_def]
  have hsin : Real.sin (φ z) = jacobiCn k z := by
    rw [hφ_def, Real.sin_pi_div_two_sub, Real.jacobiCn_def]
  rw [hcos, hsin, lamePotential_def, neg_sq, Real.jacobiDn_sq hk.le]
  ring

/-- **Dassios's form of Lamé's equation** (Dassios (2.63)), pointwise: for a modulus with
`k ^ 2 < 1`, real `h₂`, and `E` differentiable near `x = k h₂ sn(z, k)` with `E′` differentiable
at `x`, `h₂²` times the left side `w'' + (h + Q) w` of Lamé's equation for `w(z) = E(k h₂ sn(z, k))`
at `z` equals the left side
`(x² − h₃²)(x² − h₂²) E'' + x(2x² − h₃² − h₂²) E' + (−ν(ν + 1) x² + h₂² h) E` of Dassios's form
at `x`, with `h₃ = k h₂`. -/
theorem sq_mul_lame_jacobi_form_eq_dassios_form {k : ℝ} (hk : k ^ 2 < 1) (h₂ ν h : ℝ) {E : ℝ → ℝ}
    {z : ℝ} (hE : ∀ᶠ y in 𝓝 (k * h₂ * jacobiSn k z), DifferentiableAt ℝ E y)
    (hE' : DifferentiableAt ℝ (deriv E) (k * h₂ * jacobiSn k z)) :
    h₂ ^ 2 * (deriv (deriv fun y ↦ E (k * h₂ * jacobiSn k y)) z +
        (h + lamePotential ν k z) * E (k * h₂ * jacobiSn k z)) =
      ((k * h₂ * jacobiSn k z) ^ 2 - (k * h₂) ^ 2) * ((k * h₂ * jacobiSn k z) ^ 2 - h₂ ^ 2) *
          deriv (deriv E) (k * h₂ * jacobiSn k z) +
        k * h₂ * jacobiSn k z * (2 * (k * h₂ * jacobiSn k z) ^ 2 - (k * h₂) ^ 2 - h₂ ^ 2) *
          deriv E (k * h₂ * jacobiSn k z) +
        (-(ν * (ν + 1)) * (k * h₂ * jacobiSn k z) ^ 2 + h₂ ^ 2 * h) *
          E (k * h₂ * jacobiSn k z) := by
  set φ : ℝ → ℝ := fun y ↦ k * h₂ * jacobiSn k y with hφ_def
  have hφ (y : ℝ) : HasDerivAt φ (k * h₂ * (jacobiCn k y * jacobiDn k y)) y :=
    (Real.hasDerivAt_jacobiSn hk y).const_mul (k * h₂)
  have hdφ : deriv φ = fun y ↦ k * h₂ * (jacobiCn k y * jacobiDn k y) :=
    funext fun y ↦ (hφ y).deriv
  have hdφ' : HasDerivAt (deriv φ)
      (k * h₂ * (-jacobiSn k z * (1 + k ^ 2 - 2 * k ^ 2 * jacobiSn k z ^ 2))) z := by
    rw [hdφ]
    exact (Real.hasDerivAt_jacobiCn_mul_jacobiDn hk z).const_mul (k * h₂)
  rw [(hasDerivAt_deriv_comp (.of_forall fun y ↦ (hφ y).differentiableAt)
    ((hφ z).continuousAt.tendsto.eventually hE) hdφ'.differentiableAt hE').deriv, hdφ'.deriv,
    (hφ z).deriv, smul_eq_mul, smul_eq_mul, lamePotential_def, hφ_def]
  beta_reduce
  -- `(sn′)² = (1 − sn²)(1 − k² sn²)` gives the coefficient of `E''`; the others are algebra
  have hsq := Real.deriv_jacobiSn_sq hk z
  rw [(Real.hasDerivAt_jacobiSn hk z).deriv] at hsq
  linear_combination deriv (deriv E) (k * h₂ * jacobiSn k z) * (k ^ 2 * h₂ ^ 4) * hsq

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
  intro k _ z hz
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
  have hid := sq_mul_lame_jacobi_form_eq_dassios_form hk h₂ ν (B / h₂ ^ 2) (E := E) (z := z)
    (by rw [hkh]; exact hEx.eventually_differentiableAt (by norm_num))
    (by rw [hkh]; exact hEx.differentiableAt_deriv_two)
  rw [hkh, mul_div_cancel₀ B (pow_ne_zero 2 hh₂.ne')] at hid
  exact (mul_eq_zero.1 (hid.trans (hEq _ hx))).resolve_left (pow_ne_zero 2 hh₂.ne')

end TauCeti
