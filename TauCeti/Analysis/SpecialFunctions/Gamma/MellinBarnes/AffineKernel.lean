/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The Gamma kernel of the affine group and its composition law

The affine group of the line acts on functions on the half-line `(0, ∞)` by
`(R_λ(a, b) f)(x) = e^{λ b x} f(a x)`. Suppose `a > 0`, `Re(-λb) > 0`, `c < Re w` and the
Mellin transform of `f` converges absolutely on `Re z = c`. Then the Mellin transform of
`R_λ(a, b) f` at `w` is an integral along that line against the **Gamma kernel**

`K_λ(a, b; w, z) = Γ(w - z) a^{-w} (-λb/a)^{z-w} / (2πi)`

(Vilenkin–Klimyk, Vol. 1, §3.4.2 (10), p. 131), with the principal power. This file defines the
kernel and proves its composition law along `g(1, b) g(1, 1) = g(1, b + 1)`: for `b > 0`, every
complex `λ` and real `c` with `Re z < c < Re w`,

`K_λ(1, b + 1; w, z) = i ∫ K_λ(1, b; w, c + is) K_λ(1, 1; c + is, z) ds`

(Vilenkin–Klimyk, Vol. 1, §3.4.5 (1)–(2), p. 135). The principal powers factor as
`(-λβ)^s = β^s (-λ)^s` for real `β > 0`, which removes `λ`; after the shift `s ↦ s + Im w` the
identity is the Mellin–Barnes integral of `(1 + b)^{-(w-z)}`
(`Complex.integral_Gamma_add_mul_Gamma_neg_mul_cpow`), which is the addition formula of the Gamma
function, `Γ(W) (t/(t + 1))^W = (1/2π) ∫ Γ(W - c' - is) Γ(c' + is) t^{c' + is} ds` for `t > 0` and
`0 < c' < Re W` (§3.4.5 (3)). At `λ = 0` both sides vanish.

## Main declarations

* `TauCeti.affineGammaKernel`: the Gamma kernel `Γ(w - z) a^{-w} (-λb/a)^{z-w} / (2πi)`, with its
  form at `a = 1` (`TauCeti.affineGammaKernel_one`).
* `TauCeti.verticalIntegrable_affineGammaKernel` and
  `TauCeti.integral_affineGammaKernel_mul_cpow` give absolute convergence and the power
  integral by Cahen–Mellin inversion (`Asymptotics.integral_Gamma_mul_cpow_neg`).
* `TauCeti.affineGammaKernel_composition`: the composition law of the Gamma kernels.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §3.4.2 (10), p. 131, and §3.4.5 (1)–(5), p. 135.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie groups and special functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of Mathematical
  Sciences 59, Springer, 1995, Chapter 4, §3.1, p. 218.

The definition of the kernel is adapted from the lean-SFVK project (B. Braams, `lean-SFVK`,
<https://github.com/bjbraams/lean-SFVK>), `SFVK/AffineHeisenberg/Basic/Models.lean`
(`affineGammaKernel`); the composition law is proved here from the Mellin–Barnes integral.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped Real

namespace TauCeti

/-- The **Gamma kernel** of the affine group (Vilenkin–Klimyk, Vol. 1, §3.4.2 (10)):
`Γ(w - z) a^{-w} (-λb/a)^{z-w} / (2πi)`, with the principal power. Under the hypotheses of
`TauCeti.AxB.mellin_affineAction_eq_integral` this kernel represents the action
`f(x) ↦ e^{λ b x} f(a x)` in Mellin coordinates. -/
def affineGammaKernel (lam : ℂ) (a b : ℝ) (w z : ℂ) : ℂ :=
  Gamma (w - z) * (a : ℂ) ^ (-w) * (-lam * b / a) ^ (z - w) / (2 * π * I)

/-- The defining formula of `TauCeti.affineGammaKernel`. -/
theorem affineGammaKernel_def (lam : ℂ) (a b : ℝ) (w z : ℂ) :
    affineGammaKernel lam a b w z =
      Gamma (w - z) * (a : ℂ) ^ (-w) * (-lam * b / a) ^ (z - w) / (2 * π * I) := (rfl)

/-- At `a = 1` the Gamma kernel is `Γ(w - z) (-λb)^{z-w} / (2πi)`. -/
@[simp]
theorem affineGammaKernel_one (lam : ℂ) (b : ℝ) (w z : ℂ) :
    affineGammaKernel lam 1 b w z = Gamma (w - z) * (-lam * b) ^ (z - w) / (2 * π * I) := by
  rw [affineGammaKernel_def, ofReal_one, one_cpow, mul_one, div_one]

variable {lam w : ℂ} {a b c : ℝ}

/-- After cancellation of the dilation, the kernel applied to `(ax)^z` is a multiple of
the Cahen–Mellin integrand at `w - z`, with height `Im w - s`. -/
private theorem affineGammaKernel_mul_cpow (lam w : ℂ) (b c s : ℝ) (ha : 0 < a)
    {x : ℝ} (hx : 0 < x) :
    affineGammaKernel lam a b w (c + s * I) * ((a * x : ℝ) : ℂ) ^ ((c : ℂ) + s * I) =
      (x : ℂ) ^ w / (2 * π * I) *
        (Gamma ((w.re - c : ℝ) + (w.im - s : ℝ) * I) *
          ((x : ℂ) * (-lam * b)) ^ (-((w.re - c : ℝ) + (w.im - s : ℝ) * I))) := by
  have hline : w - ((c : ℂ) + s * I) = (w.re - c : ℝ) + (w.im - s : ℝ) * I := by
    apply Complex.ext <;> simp
  have hane := ofReal_ne_zero.mpr ha.ne'
  have hcancel (z : ℂ) : (a : ℂ) ^ (-w) * (a : ℂ) ^ z = (a : ℂ) ^ (z - w) := by
    rw [← cpow_add _ _ hane, add_comm, sub_eq_add_neg]
  have hdiv (u t : ℂ) : (u / (a : ℂ)) ^ t * (a : ℂ) ^ t = u ^ t := by
    rw [div_ofReal_cpow ha.le, div_mul_cancel₀ _ (cpow_ne_zero_iff.mpr (.inl hane))]
  rw [← hline, affineGammaKernel_def, neg_sub]
  set z := (c : ℂ) + s * I
  have hxpow : (x : ℂ) ^ w * (x : ℂ) ^ (z - w) = (x : ℂ) ^ z := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), add_sub_cancel]
  calc
    _ = (x : ℂ) ^ z / (2 * π * I) * (Gamma (w - z) *
        ((-lam * b / a) ^ (z - w) * ((a : ℂ) ^ (-w) * (a : ℂ) ^ z))) := by
      rw [ofReal_mul, ofReal_mul_cpow ha.le x z]
      ring
    _ = _ := by
      rw [hcancel, hdiv, ofReal_mul_cpow hx.le (-lam * b) (z - w), ← hxpow]
      ring

/-- For `a > 0` and `Re(-λb) > 0`, the kernel converges absolutely on every line
`Re z = c` avoiding the poles of `Γ(w - z)`, in particular whenever `c < Re w`. -/
theorem verticalIntegrable_affineGammaKernel (ha : 0 < a) (hlam : 0 < (-lam * b).re)
    (hc : ∀ n : ℕ, w.re - c ≠ -n) :
    VerticalIntegrable (affineGammaKernel lam a b w) c := by
  have hrate : 0 < (((a⁻¹ : ℝ) : ℂ) * (-lam * b)).re := by
    rw [re_ofReal_mul]
    exact mul_pos (inv_pos.mpr ha) hlam
  have h := Asymptotics.integrable_Gamma_mul_cpow_neg hc hrate
  have he (s : ℝ) := affineGammaKernel_mul_cpow lam w b c s ha (inv_pos.mpr ha)
  simp only [mul_inv_cancel₀ ha.ne', ofReal_one, one_cpow, mul_one] at he
  simp only [VerticalIntegrable, he]
  exact (h.comp_sub_left w.im).const_mul _

/-- For `a, x > 0`, `Re(-λb) > 0` and `c < Re w`, integrating the kernel against `(ax)^z`
over the height of `Re z = c` and multiplying by `i` recovers `x^w exp(λ b x)`. -/
theorem integral_affineGammaKernel_mul_cpow (ha : 0 < a) (hlam : 0 < (-lam * b).re)
    (hc : c < w.re) {x : ℝ} (hx : 0 < x) :
    I * (∫ s : ℝ, affineGammaKernel lam a b w (c + s * I) *
      ((a * x : ℝ) : ℂ) ^ ((c : ℂ) + s * I)) = (x : ℂ) ^ w * exp (lam * b * x) := by
  have hrate : 0 < ((x : ℂ) * (-lam * b)).re := by
    rw [re_ofReal_mul]
    exact mul_pos hx hlam
  have he := (Asymptotics.integral_Gamma_mul_cpow_neg (sub_pos.mpr hc) hrate).2
  simp only [affineGammaKernel_mul_cpow lam w b c _ ha hx]
  rw [← integral_sub_left_eq_self _ volume w.im] at he
  rw [integral_const_mul, he]
  have harg : -((x : ℂ) * (-lam * b)) = lam * b * x := by ring
  rw [harg]
  field_simp

/-- The product of the two Gamma kernels in `TauCeti.affineGammaKernel_composition` at the point
`w + μ` of the contour, after the factorization `(-λb)^s = b^s (-λ)^s` of the principal powers. -/
private theorem affineGammaKernel_mul_affineGammaKernel {lam : ℂ} (hlam : lam ≠ 0) {b : ℝ}
    (hb : 0 ≤ b) (w z μ : ℂ) :
    affineGammaKernel lam 1 b w (w + μ) * affineGammaKernel lam 1 1 (w + μ) z =
      ((2 * π * I) ^ 2)⁻¹ * (-lam) ^ (z - w) *
        (Gamma ((w - z) + μ) * Gamma (-μ) * (b : ℂ) ^ μ) := by
  rw [affineGammaKernel_one, affineGammaKernel_one, ofReal_one, mul_one, mul_comm (-lam),
    ofReal_mul_cpow hb, show w - (w + μ) = -μ by ring, show w + μ - w = μ by ring,
    show w + μ - z = (w - z) + μ by ring]
  have hcpow : (-lam) ^ μ * (-lam) ^ (z - (w + μ)) = (-lam) ^ (z - w) := by
    rw [← cpow_add _ _ (neg_ne_zero.2 hlam)]
    congr 1
    ring
  rw [← hcpow]
  field_simp

/-- **Composition of Gamma kernels** (Vilenkin–Klimyk, Vol. 1, §3.4.5 (1)–(2)): for `b > 0`, every
complex `λ` and real `c` with `Re z < c < Re w`, the kernels compose along
`g(1, b) g(1, 1) = g(1, b + 1)`:
`K_λ(1, b + 1; w, z) = i ∫ K_λ(1, b; w, c + is) K_λ(1, 1; c + is, z) ds`. This is the addition
formula of the Gamma function (§3.4.5 (3)). -/
theorem affineGammaKernel_composition (lam w z : ℂ) (b c : ℝ) (hb : 0 < b) (hzc : z.re < c)
    (hcw : c < w.re) :
    affineGammaKernel lam 1 (b + 1) w z =
      I * ∫ s : ℝ, affineGammaKernel lam 1 b w (c + s * I) *
        affineGammaKernel lam 1 1 (c + s * I) z := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · -- At `λ = 0` both kernels vanish, since `0^s = 0` for `s ≠ 0`.
    have hne : ∀ u v : ℂ, u.re < v.re → u - v ≠ 0 := fun u v h huv ↦ by
      have := congrArg re huv
      simp only [sub_re, zero_re] at this
      linarith
    have hint : ∀ s : ℝ, affineGammaKernel 0 1 b w (c + s * I) = 0 := fun s ↦ by
      rw [affineGammaKernel_one, neg_zero, zero_mul,
        zero_cpow (hne _ _ (by simpa using hcw)), mul_zero, zero_div]
    rw [affineGammaKernel_one, neg_zero, zero_mul,
      zero_cpow (hne _ _ (by linarith)), mul_zero, zero_div]
    simp only [hint, zero_mul, integral_zero, mul_zero]
  have hν (y : ℝ) : (c : ℂ) + ((y + w.im : ℝ) : ℂ) * I = w + (((c - w.re : ℝ) : ℂ) + y * I) := by
    apply Complex.ext <;> simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im] <;> ring
  have hMB := integral_Gamma_add_mul_Gamma_neg_mul_cpow (a := w - z) (z := (b : ℂ))
    (σ := c - w.re) (by linarith) (by simp only [sub_re]; linarith) (ofReal_mem_slitPlane.2 hb)
  rw [← integral_add_right_eq_self _ w.im]
  simp only [hν, affineGammaKernel_mul_affineGammaKernel hlam hb.le]
  rw [inv_mul_eq_iff_eq_mul₀ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))] at hMB
  rw [integral_const_mul, hMB, affineGammaKernel_one, show (-(w - z)) = z - w by ring,
    mul_comm (-lam), ofReal_mul_cpow (by positivity), ofReal_add, ofReal_one, add_comm (b : ℂ)]
  field_simp

end TauCeti
