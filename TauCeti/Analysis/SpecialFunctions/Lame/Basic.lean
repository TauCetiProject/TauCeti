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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Lamé's equation and its trigonometric and Dassios forms

For a real modulus `k` with `k ^ 2 < 1` and real `ν`, **Lamé's equation** in Jacobi form
(DLMF 29.2.1) is

`w''(z) + (h − ν(ν + 1) k² sn²(z, k)) w(z) = 0`,

that is, Hill's equation `w'' + (h + Q) w = 0` with the coefficient
`Q(z) = −ν(ν + 1) k² sn²(z, k)`, here `lamePotential ν k z`. Changes of the independent variable
turn it into other forms of the same equation; this file proves two of them.

## Main results

* `lame_trigonometric_form`: if `W` solves the trigonometric form (DLMF 29.2.4)
  `(1 − k² cos² φ) W'' + k² cos φ sin φ W' + (h − ν(ν + 1) k² cos² φ) W = 0` on an open set `U`,
  then `w(z) = W(π/2 − am(z, k))` (DLMF 29.2.5, so that `cos φ = sn z`) solves Lamé's equation
  wherever `π/2 − am(z, k) ∈ U`.
* `lame_dassios_form`: if `E` solves Dassios's form
  `(x² − h₃²)(x² − h₂²) E'' + x(2x² − h₃² − h₂²) E' + (−ν(ν + 1) x² + B) E = 0` on `(−h₃, h₃)`,
  `0 < h₃ < h₂`, then `w(z) = E(h₃ sn(z, k))` with `k = h₃/h₂` solves Lamé's equation with
  `h = B/h₂²` on `(−K, K)`.

Both are the chain rule for the second derivative together with `sn² + cn² = 1` and
`dn² + k² sn² = 1`.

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

theorem lamePotential_def (ν k x : ℝ) :
    lamePotential ν k x = -(ν * (ν + 1) * k ^ 2 * jacobiSn k x ^ 2) := (rfl)

/-- The chain rule for the second derivative of `E ∘ g`, for `E` twice continuously differentiable
on an open set containing `g z` and `g` with derivative `g'` everywhere, `g'` differentiable at
`z`. -/
private theorem deriv_deriv_comp_of_contDiffOn {E g g' : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hE : ContDiffOn ℝ 2 E U) (hg : ∀ y, HasDerivAt g (g' y) y) {z g'' : ℝ} (hz : g z ∈ U)
    (hg' : HasDerivAt g' g'' z) :
    deriv (deriv fun y ↦ E (g y)) z = deriv (deriv E) (g z) * g' z ^ 2 + deriv E (g z) * g'' := by
  have hd : ∀ x ∈ U, DifferentiableAt ℝ E x := fun x hx ↦
    (hE.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)
  have hdd : DifferentiableAt ℝ (deriv E) (g z) :=
    ((hE.deriv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds hz)
  have hev : ∀ᶠ y in 𝓝 z, g y ∈ U := (hg z).continuousAt.preimage_mem_nhds (hU.mem_nhds hz)
  have heq : deriv (fun y ↦ E (g y)) =ᶠ[𝓝 z] fun y ↦ deriv E (g y) * g' y :=
    hev.mono fun y hy ↦ ((hd _ hy).hasDerivAt.comp y (hg y)).deriv
  rw [heq.deriv_eq]
  refine ((hdd.hasDerivAt.comp z (hg z)).mul hg').deriv.trans ?_
  simp only [Function.comp_apply]
  ring

/-- **The trigonometric form of Lamé's equation** (DLMF 29.2.4–29.2.5): if `W` is twice
continuously differentiable on an open set `U` and solves
`(1 − k² cos² φ) W'' + k² cos φ sin φ W' + (h − ν(ν + 1) k² cos² φ) W = 0` there, then
`w(z) = W(π/2 − am(z, k))` solves Lamé's equation `w'' + (h + Q) w = 0` at every `z` with
`π/2 − am(z, k) ∈ U`. -/
theorem lame_trigonometric_form {k : ℝ} (hk : k ^ 2 < 1) (ν h : ℝ) {U : Set ℝ} (hU : IsOpen U)
    {W : ℝ → ℝ} (hW : ContDiffOn ℝ 2 W U)
    (hEq : ∀ φ ∈ U, (1 - k ^ 2 * Real.cos φ ^ 2) * deriv (deriv W) φ +
      k ^ 2 * Real.cos φ * Real.sin φ * deriv W φ +
        (h - ν * (ν + 1) * k ^ 2 * Real.cos φ ^ 2) * W φ = 0)
    {z : ℝ} (hz : π / 2 - jacobiAm k z ∈ U) :
    deriv (deriv fun z ↦ W (π / 2 - jacobiAm k z)) z +
      (h + lamePotential ν k z) * W (π / 2 - jacobiAm k z) = 0 := by
  rw [deriv_deriv_comp_of_contDiffOn hU hW (fun y ↦ (Real.hasDerivAt_jacobiAm hk y).const_sub _)
    hz (Real.hasDerivAt_jacobiDn hk z).neg]
  have hcos : Real.cos (π / 2 - jacobiAm k z) = jacobiSn k z := by
    rw [Real.cos_pi_div_two_sub, Real.jacobiSn_def]
  have hsin : Real.sin (π / 2 - jacobiAm k z) = jacobiCn k z := by
    rw [Real.sin_pi_div_two_sub, Real.jacobiCn_def]
  have he := hEq _ hz
  rw [hcos, hsin] at he
  have hdn := Real.jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le z
  rw [lamePotential_def]
  linear_combination he + deriv (deriv W) (π / 2 - jacobiAm k z) * hdn

/-- For `k ^ 2 < 1` and `z ∈ (−K, K)`, `|sn(z, k)| < 1`. -/
private theorem abs_jacobiSn_lt_one {k : ℝ} (hk : k ^ 2 < 1) {z : ℝ}
    (hz : z ∈ Ioo (-legendreK k) (legendreK k)) : |jacobiSn k z| < 1 := by
  have h1 : jacobiAm k z < π / 2 :=
    Real.jacobiAm_legendreK hk ▸ Real.strictMono_jacobiAm k hz.2
  have h2 : -(π / 2) < jacobiAm k z := by
    have := Real.strictMono_jacobiAm k hz.1
    rwa [Real.jacobiAm_neg, Real.jacobiAm_legendreK hk] at this
  rw [abs_lt, Real.jacobiSn_def]
  constructor
  · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two le_rfl h1.le h2
    rwa [Real.sin_neg, Real.sin_pi_div_two] at this
  · rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two h2.le le_rfl h1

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
  have hx : h₃ * jacobiSn k z ∈ Ioo (-h₃) h₃ := by
    have := abs_jacobiSn_lt_one hk hz
    rw [abs_lt] at this
    constructor <;> nlinarith
  simp only [w]
  rw [deriv_deriv_comp_of_contDiffOn isOpen_Ioo hE
    (fun y ↦ (Real.hasDerivAt_jacobiSn hk y).const_mul h₃) hx
    (((Real.hasDerivAt_jacobiCn hk z).mul (Real.hasDerivAt_jacobiDn hk z)).const_mul h₃)]
  rw [lamePotential_def]
  have he := hEq _ hx
  have hcn := Real.jacobiSn_sq_add_jacobiCn_sq k z
  have hdn := Real.jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le z
  set s := jacobiSn k z
  set c := jacobiCn k z
  set d := jacobiDn k z
  have hkh : k * h₂ = h₃ := div_mul_cancel₀ h₃ hh₂.ne'
  have hB : h₂ ^ 2 * (B / h₂ ^ 2) = B := mul_div_cancel₀ B (pow_ne_zero 2 hh₂.ne')
  refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero 2 hh₂.ne')
  clear_value k
  subst hkh
  linear_combination he + deriv (deriv E) (k * h₂ * s) * k ^ 2 * h₂ ^ 4 *
      (d ^ 2 * hcn + (1 - s ^ 2) * hdn) -
    deriv E (k * h₂ * s) * k * h₂ ^ 3 * s * (hdn + k ^ 2 * hcn) + E (k * h₂ * s) * hB

end TauCeti
