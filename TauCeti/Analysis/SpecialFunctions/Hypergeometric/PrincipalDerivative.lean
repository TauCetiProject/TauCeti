/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Weighted
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Data.Nat.Cast.Basic

/-!
# Derivatives of the Gauss hypergeometric function on the cut plane

Write `𝐅(a, b; c; z) = Complex.regularizedGaussHypergeometric a b c z` for the principal branch of
the regularized Gauss function on the cut plane `1 - z ∈ slitPlane`, and
`F(a, b; c; z) = Γ(c) 𝐅(a, b; c; z) = Complex.gaussHypergeometric a b c z`. This file proves
`(d/dz) 𝐅(a, b; c; z) = a b 𝐅(a + 1, b + 1; c + 1; z)`, the hypergeometric equation, and the
formulas DLMF 15.5.2–15.5.9 for the `n`-th derivatives of `𝐅` and of its products with principal
powers of `z` and `1 - z`.

The formulas for `𝐅` hold for all complex `a`, `b`, `c` and all `n : ℕ`. So do those for `F` in
which the third parameter does not decrease, where both sides are `0` at the poles of `Γ(c)`; where
it decreases to `c - n`, this must not be a nonpositive integer. The operators
`(z d/dz z)ⁿ` and `((1 - z) d/dz (1 - z))ⁿ` of DLMF are the `n`-th iterates of
`g ↦ (z ↦ z (d/dz)(z g(z)))` and of `g ↦ (z ↦ (1 - z) (d/dz)((1 - z) g(z)))`. Formulas with a
power of `z` are on the cut plane with `z ∈ slitPlane`.

The first derivative is carried from the unit disk to the cut plane by the identity theorem. The
other formulas are iterates of one differentiation, in which the derivative is eliminated by the
two shift relations of `𝐅` and its symmetry in `a` and `b`.

## Main results

* `Complex.hasDerivAt_regularizedGaussHypergeometric`: DLMF 15.5.1.
* `Complex.regularizedGaussHypergeometric_hypergeometricEquation`,
  `Complex.gaussHypergeometric_hypergeometricEquation`: the hypergeometric equation, DLMF 15.10.1.
* `Complex.iteratedDeriv_regularizedGaussHypergeometric`: DLMF 15.5.2.
* `Complex.iterate_mul_deriv_mul_cpow_mul_regularizedGaussHypergeometric`: DLMF 15.5.3.
* `Complex.iteratedDeriv_cpow_mul_regularizedGaussHypergeometric`: DLMF 15.5.4.
* `Complex.iterate_mul_deriv_mul_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric`:
  DLMF 15.5.5.
* `Complex.iteratedDeriv_one_sub_cpow_mul_regularizedGaussHypergeometric`: DLMF 15.5.6.
* `Complex.iterate_one_sub_mul_deriv_one_sub_cpow_mul_regularizedGaussHypergeometric`:
  DLMF 15.5.7.
* `Complex.iterate_one_sub_mul_deriv_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric`:
  DLMF 15.5.8.
* `Complex.iteratedDeriv_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric`: DLMF 15.5.9.

Each has a companion for `Complex.gaussHypergeometric`, and each of 15.5.3–15.5.9 has its first
step as a `HasDerivAt` statement.

## References

* NIST *Digital Library of Mathematical Functions*, §15.5(i) and 15.10.1,
  <https://dlmf.nist.gov/15.5.i>, <https://dlmf.nist.gov/15.10.E1>.
* N. N. Lebedev, *Special Functions and Their Applications*, (9.2.2)–(9.2.3), p. 241.
* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 5, Exercise 9.3, p. 162.

The statements follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Hypergeometric/Derivatives.lean` and `DLMF/Hypergeometric/DiffEq.lean`, where they are
proved for the series on the unit disk.
-/

public section

open Set Filter
open scoped Topology

namespace Complex

variable {a b c z : ℂ}

/-! ### The first derivative -/

/-- **DLMF 15.5.1**, regularized: `(d/dz) 𝐅(a, b; c; z) = a b 𝐅(a + 1, b + 1; c + 1; z)` on the cut
plane, for all complex `a`, `b`, `c`. -/
theorem hasDerivAt_regularizedGaussHypergeometric (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    HasDerivAt (regularizedGaussHypergeometric a b c)
      (a * b * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z) z := by
  have hF := analyticOnNhd_regularizedGaussHypergeometric a b c
  have h : EqOn (deriv (regularizedGaussHypergeometric a b c))
      (fun w => a * b * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) w)
      {w | 1 - w ∈ slitPlane} := by
    refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball hF.deriv (analyticOnNhd_const.mul
      (analyticOnNhd_regularizedGaussHypergeometric _ _ _)) fun w hw => ?_
    have hev : regularizedGaussHypergeometric a b c =ᶠ[𝓝 w] regularizedGaussHGFun a b c := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with v hv
      exact regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c (mem_ball_zero_iff.mp hv)
    have hw' := mem_ball_zero_iff.mp hw
    rw [hev.deriv_eq, deriv_regularizedGaussHGFun a b c hw',
      regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hw']
  exact (hF z hz).differentiableAt.hasDerivAt.congr_deriv (h hz)

/-- The derivative of `𝐅(a, b; c; ·)` on the cut plane (DLMF 15.5.1, regularized). -/
theorem deriv_regularizedGaussHypergeometric (a b c : ℂ) (hz : 1 - z ∈ slitPlane) :
    deriv (regularizedGaussHypergeometric a b c) z =
      a * b * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z :=
  (hasDerivAt_regularizedGaussHypergeometric a b c hz).deriv

/-- **DLMF 15.5.1**: `(d/dz) F(a, b; c; z) = (a b / c) F(a + 1, b + 1; c + 1; z)` on the cut plane,
for all complex `a`, `b`, `c`; at `c = 0` both sides are `0`. -/
theorem hasDerivAt_gaussHypergeometric (a b c : ℂ) (hz : 1 - z ∈ slitPlane) :
    HasDerivAt (gaussHypergeometric a b c)
      (a * b / c * gaussHypergeometric (a + 1) (b + 1) (c + 1) z) z := by
  have h := (hasDerivAt_regularizedGaussHypergeometric a b c hz).const_mul (Gamma c)
  simp only [← gaussHypergeometric_def] at h
  refine h.congr_deriv ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [gaussHypergeometric_def, Gamma_add_one c hc]
    field_simp

/-! ### Elimination of the derivative

The derivative of `𝐅(a, b; c; ·)` is `a b 𝐅(a + 1, b + 1; c + 1; ·)`. The following relations
express it, after multiplication by `z`, `1 - z` or `z (1 - z)`, through `𝐅(a, b; c; z)` and one
function with shifted parameters. -/

/-- The shift relation in `a`, from that in `b` by symmetry (DLMF 15.5.16_5, regularized):
`𝐅(a, b; c; z) = 𝐅(a + 1, b; c; z) - b z 𝐅(a + 1, b + 1; c + 1; z)`. -/
theorem regularizedGaussHypergeometric_shift_a (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z = regularizedGaussHypergeometric (a + 1) b c z -
      b * z * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z := by
  simpa only [regularizedGaussHypergeometric_comm b, regularizedGaussHypergeometric_comm (b + 1)]
    using regularizedGaussHypergeometric_shift_b b a c z

/-- The shift relation in `c` with `b` raised, from that with `a` raised by symmetry (DLMF 15.5.15,
regularized): `𝐅(a, b; c; z) = (c - b) 𝐅(a, b; c + 1; z) + b 𝐅(a, b + 1; c + 1; z)`. -/
theorem regularizedGaussHypergeometric_shift_c_right (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z =
      (c - b) * regularizedGaussHypergeometric a b (c + 1) z +
        b * regularizedGaussHypergeometric a (b + 1) (c + 1) z := by
  simpa only [regularizedGaussHypergeometric_comm b, regularizedGaussHypergeometric_comm (b + 1)]
    using regularizedGaussHypergeometric_shift_c b a c z

/-- Elimination of the derivative through `𝐅(a, b; c - 1; z)`. -/
private theorem mul_shift_eq_c_sub_one (a b c z : ℂ) :
    z * (a * b * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z) =
      regularizedGaussHypergeometric a b (c - 1) z -
        (c - 1) * regularizedGaussHypergeometric a b c z := by
  have hc := regularizedGaussHypergeometric_shift_c a b (c - 1) z
  rw [sub_add_cancel] at hc
  linear_combination a * regularizedGaussHypergeometric_shift_a a b c z - hc

/-- Elimination of the derivative through `𝐅(a + 1, b; c + 1; z)`. -/
private theorem one_sub_mul_shift_eq_a_add_one_c_add_one (a b c z : ℂ) :
    (1 - z) * (a * b * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z) =
      a * regularizedGaussHypergeometric a b c z -
        a * (c - b) * regularizedGaussHypergeometric (a + 1) b (c + 1) z := by
  linear_combination -a * regularizedGaussHypergeometric_shift_a a b c z -
    a * regularizedGaussHypergeometric_shift_c_right (a + 1) b c z

/-- Elimination of the derivative through `𝐅(a, b; c + 1; z)`. -/
private theorem one_sub_mul_shift_eq_c_add_one (a b c z : ℂ) :
    (1 - z) * (a * b * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z) =
      (c - a) * (c - b) * regularizedGaussHypergeometric a b (c + 1) z +
        (a + b - c) * regularizedGaussHypergeometric a b c z := by
  linear_combination one_sub_mul_shift_eq_a_add_one_c_add_one a b c z +
    (c - b) * regularizedGaussHypergeometric_shift_c a b c z

/-- Elimination of the derivative through `𝐅(a - 1, b; c - 1; z)`. -/
private theorem mul_one_sub_mul_shift_eq_a_sub_one_c_sub_one (a b c z : ℂ) :
    z * (1 - z) * (a * b * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z) =
      regularizedGaussHypergeometric (a - 1) b (c - 1) z -
        (c - 1 - b * z) * regularizedGaussHypergeometric a b c z := by
  have ha := regularizedGaussHypergeometric_shift_a (a - 1) b (c - 1) z
  have hc := regularizedGaussHypergeometric_shift_c_right a b (c - 1) z
  simp only [sub_add_cancel] at ha hc
  linear_combination (1 - z) * mul_shift_eq_c_sub_one a b c z - ha - z * hc

/-- Elimination of the derivative through `𝐅(a - 1, b - 1; c - 1; z)`. -/
private theorem mul_one_sub_mul_shift_eq_sub_one (a b c z : ℂ) :
    z * (1 - z) * (a * b * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z) =
      regularizedGaussHypergeometric (a - 1) (b - 1) (c - 1) z -
        (c - 1 - (a + b - 1) * z) * regularizedGaussHypergeometric a b c z := by
  have hb := regularizedGaussHypergeometric_shift_b (a - 1) (b - 1) (c - 1) z
  simp only [sub_add_cancel] at hb
  linear_combination mul_one_sub_mul_shift_eq_a_sub_one_c_sub_one a b c z - hb

/-- Elimination of the derivative through `𝐅(a - 1, b; c; z)`. -/
private theorem mul_one_sub_mul_shift_eq_a_sub_one (a b c z : ℂ) :
    z * (1 - z) * (a * b * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z) =
      (c - a) * regularizedGaussHypergeometric (a - 1) b c z -
        (c - a - b * z) * regularizedGaussHypergeometric a b c z := by
  have hc := regularizedGaussHypergeometric_shift_c (a - 1) b (c - 1) z
  simp only [sub_add_cancel] at hc
  linear_combination mul_one_sub_mul_shift_eq_a_sub_one_c_sub_one a b c z + hc

/-! ### The hypergeometric equation -/

/-- **DLMF 15.10.1**: `𝐅(a, b; c; ·)` solves the hypergeometric equation
`z (1 - z) w'' + (c - (a + b + 1) z) w' - a b w = 0` on the cut plane, for all complex `a`, `b`,
`c`. -/
theorem regularizedGaussHypergeometric_hypergeometricEquation (a b c : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    z * (1 - z) * deriv (deriv (regularizedGaussHypergeometric a b c)) z +
        (c - (a + b + 1) * z) * deriv (regularizedGaussHypergeometric a b c) z -
      a * b * regularizedGaussHypergeometric a b c z = 0 := by
  have hev : deriv (regularizedGaussHypergeometric a b c) =ᶠ[𝓝 z]
      fun w => a * b * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) w := by
    filter_upwards [isOpen_setOf_one_sub_mem_slitPlane.mem_nhds hz] with w hw
    exact deriv_regularizedGaussHypergeometric a b c hw
  rw [hev.deriv_eq, deriv_const_mul_field, deriv_regularizedGaussHypergeometric _ _ _ hz,
    deriv_regularizedGaussHypergeometric a b c hz]
  have h := mul_one_sub_mul_shift_eq_sub_one (a + 1) (b + 1) (c + 1) z
  simp only [add_sub_cancel_right] at h
  linear_combination a * b * h

/-- **DLMF 15.10.1** for `F(a, b; c; ·) = Γ(c) 𝐅(a, b; c; ·)` on the cut plane. At
`c ∈ {0, -1, -2, …}` the function is identically `0`. -/
theorem gaussHypergeometric_hypergeometricEquation (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    z * (1 - z) * deriv (deriv (gaussHypergeometric a b c)) z +
        (c - (a + b + 1) * z) * deriv (gaussHypergeometric a b c) z -
      a * b * gaussHypergeometric a b c z = 0 := by
  have hF : gaussHypergeometric a b c =
      fun w => Gamma c * regularizedGaussHypergeometric a b c w :=
    funext (gaussHypergeometric_def a b c)
  have hF' : deriv (gaussHypergeometric a b c) =
      fun w => Gamma c * deriv (regularizedGaussHypergeometric a b c) w :=
    funext fun w => by rw [hF, deriv_const_mul_field]
  rw [hF', deriv_const_mul_field, gaussHypergeometric_def]
  linear_combination Gamma c * regularizedGaussHypergeometric_hypergeometricEquation a b c hz

/-! ### One differentiation of a product with powers -/

/-- The first step of DLMF 15.5.3:
`(d/dz)(z · z^{a - 1} 𝐅(a, b; c; z)) = a z^{a - 1} 𝐅(a + 1, b; c; z)`. -/
theorem hasDerivAt_mul_cpow_mul_regularizedGaussHypergeometric (a b c : ℂ) (hz : z ∈ slitPlane)
    (hz₁ : 1 - z ∈ slitPlane) :
    HasDerivAt (fun t => t * (t ^ (a - 1) * regularizedGaussHypergeometric a b c t))
      (a * (z ^ (a - 1) * regularizedGaussHypergeometric (a + 1) b c z)) z := by
  have h := (hasDerivAt_id z).mul (((hasDerivAt_id z).cpow_const (c := a - 1) hz).mul
    (hasDerivAt_regularizedGaussHypergeometric a b c hz₁))
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, id]
  linear_combination
    (a - 1) * regularizedGaussHypergeometric a b c z *
      mul_cpow_sub_one (slitPlane_ne_zero hz) (a - 1) +
    a * z ^ (a - 1) * regularizedGaussHypergeometric_shift_a a b c z

/-- The first step of DLMF 15.5.4:
`(d/dz)(z^{c - 1} 𝐅(a, b; c; z)) = z^{c - 2} 𝐅(a, b; c - 1; z)`. -/
theorem hasDerivAt_cpow_mul_regularizedGaussHypergeometric (a b c : ℂ) (hz : z ∈ slitPlane)
    (hz₁ : 1 - z ∈ slitPlane) :
    HasDerivAt (fun t => t ^ (c - 1) * regularizedGaussHypergeometric a b c t)
      (z ^ (c - 2) * regularizedGaussHypergeometric a b (c - 1) z) z := by
  have h := ((hasDerivAt_id z).cpow_const (c := c - 1) hz).mul
    (hasDerivAt_regularizedGaussHypergeometric a b c hz₁)
  have hp := mul_cpow_sub_one (slitPlane_ne_zero hz) (c - 1)
  rw [show c - 2 = c - 1 - 1 by ring]
  refine h.congr_deriv ?_
  simp only [id, ← hp]
  linear_combination z ^ (c - 1 - 1) * mul_shift_eq_c_sub_one a b c z

/-- The first step of DLMF 15.5.6: `(d/dz)((1 - z)^{a + b - c} 𝐅(a, b; c; z))
= (c - a) (c - b) (1 - z)^{a + b - c - 1} 𝐅(a, b; c + 1; z)`. -/
theorem hasDerivAt_one_sub_cpow_mul_regularizedGaussHypergeometric (a b c : ℂ)
    (hz : 1 - z ∈ slitPlane) :
    HasDerivAt (fun t => (1 - t) ^ (a + b - c) * regularizedGaussHypergeometric a b c t)
      ((c - a) * (c - b) *
        ((1 - z) ^ (a + b - c - 1) * regularizedGaussHypergeometric a b (c + 1) z)) z := by
  have h := (((hasDerivAt_id z).const_sub 1).cpow_const (c := a + b - c) hz).mul
    (hasDerivAt_regularizedGaussHypergeometric a b c hz)
  refine h.congr_deriv ?_
  simp only [id, ← mul_cpow_sub_one (slitPlane_ne_zero hz) (a + b - c)]
  linear_combination (1 - z) ^ (a + b - c - 1) * one_sub_mul_shift_eq_c_add_one a b c z

/-- The first step of DLMF 15.5.7: `(d/dz)((1 - z) · (1 - z)^{a - 1} 𝐅(a, b; c; z))
= -a (c - b) (1 - z)^{a - 1} 𝐅(a + 1, b; c + 1; z)`. -/
theorem hasDerivAt_one_sub_mul_one_sub_cpow_mul_regularizedGaussHypergeometric (a b c : ℂ)
    (hz : 1 - z ∈ slitPlane) :
    HasDerivAt (fun t => (1 - t) * ((1 - t) ^ (a - 1) * regularizedGaussHypergeometric a b c t))
      (-(a * (c - b)) *
        ((1 - z) ^ (a - 1) * regularizedGaussHypergeometric (a + 1) b (c + 1) z)) z := by
  have h := ((hasDerivAt_id z).const_sub 1).mul
    ((((hasDerivAt_id z).const_sub 1).cpow_const (c := a - 1) hz).mul
      (hasDerivAt_regularizedGaussHypergeometric a b c hz))
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, id]
  linear_combination
    -(a - 1) * regularizedGaussHypergeometric a b c z *
      mul_cpow_sub_one (slitPlane_ne_zero hz) (a - 1) +
    (1 - z) ^ (a - 1) * one_sub_mul_shift_eq_a_add_one_c_add_one a b c z

/-- The derivative of `z ^ s (1 - z) ^ r 𝐅(a, b; c; z)`, with the lowest powers factored out. -/
private theorem hasDerivAt_cpow_mul_one_sub_cpow_mul (a b c s r : ℂ) (hz : z ∈ slitPlane)
    (hz₁ : 1 - z ∈ slitPlane) :
    HasDerivAt (fun t => t ^ s * (1 - t) ^ r * regularizedGaussHypergeometric a b c t)
      (z ^ (s - 1) * (1 - z) ^ (r - 1) *
        ((s * (1 - z) - r * z) * regularizedGaussHypergeometric a b c z +
          z * (1 - z) *
            (a * b * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z))) z := by
  have h := (((hasDerivAt_id z).cpow_const (c := s) hz).mul
    (((hasDerivAt_id z).const_sub 1).cpow_const (c := r) hz₁)).mul
      (hasDerivAt_regularizedGaussHypergeometric a b c hz₁)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, id, ← mul_cpow_sub_one (slitPlane_ne_zero hz) s,
    ← mul_cpow_sub_one (slitPlane_ne_zero hz₁) r]
  ring

/-- The first step of DLMF 15.5.5:
`(d/dz)(z · z^{c - a - 1} (1 - z)^{a + b - c} 𝐅(a, b; c; z))
= (c - a) z^{c - a - 1} (1 - z)^{a + b - c - 1} 𝐅(a - 1, b; c; z)`. -/
theorem hasDerivAt_mul_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric (a b c : ℂ)
    (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    HasDerivAt
      (fun t => t * (t ^ (c - a - 1) * (1 - t) ^ (a + b - c) *
        regularizedGaussHypergeometric a b c t))
      ((c - a) * (z ^ (c - a - 1) * (1 - z) ^ (a + b - c - 1) *
        regularizedGaussHypergeometric (a - 1) b c z)) z := by
  refine ((hasDerivAt_id z).mul (hasDerivAt_cpow_mul_one_sub_cpow_mul a b c (c - a - 1)
    (a + b - c) hz hz₁)).congr_deriv ?_
  simp only [id, ← mul_cpow_sub_one (slitPlane_ne_zero hz) (c - a - 1),
    ← mul_cpow_sub_one (slitPlane_ne_zero hz₁) (a + b - c)]
  linear_combination z * z ^ (c - a - 1 - 1) * (1 - z) ^ (a + b - c - 1) *
    mul_one_sub_mul_shift_eq_a_sub_one a b c z

/-- The first step of DLMF 15.5.8:
`(d/dz)((1 - z) · z^{c - 1} (1 - z)^{b - c} 𝐅(a, b; c; z))
= z^{c - 2} (1 - z)^{b - c} 𝐅(a - 1, b; c - 1; z)`. -/
theorem hasDerivAt_one_sub_mul_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric
    (a b c : ℂ) (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    HasDerivAt
      (fun t => (1 - t) * (t ^ (c - 1) * (1 - t) ^ (b - c) *
        regularizedGaussHypergeometric a b c t))
      (z ^ (c - 2) * (1 - z) ^ (b - c) * regularizedGaussHypergeometric (a - 1) b (c - 1) z)
      z := by
  rw [show c - 2 = c - 1 - 1 by ring]
  refine (((hasDerivAt_id z).const_sub 1).mul (hasDerivAt_cpow_mul_one_sub_cpow_mul a b c (c - 1)
    (b - c) hz hz₁)).congr_deriv ?_
  simp only [id, ← mul_cpow_sub_one (slitPlane_ne_zero hz) (c - 1),
    ← mul_cpow_sub_one (slitPlane_ne_zero hz₁) (b - c)]
  linear_combination z ^ (c - 1 - 1) * ((1 - z) * (1 - z) ^ (b - c - 1)) *
    mul_one_sub_mul_shift_eq_a_sub_one_c_sub_one a b c z

/-- The first step of DLMF 15.5.9:
`(d/dz)(z^{c - 1} (1 - z)^{a + b - c} 𝐅(a, b; c; z))
= z^{c - 2} (1 - z)^{a + b - c - 1} 𝐅(a - 1, b - 1; c - 1; z)`. -/
theorem hasDerivAt_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric (a b c : ℂ)
    (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    HasDerivAt
      (fun t => t ^ (c - 1) * (1 - t) ^ (a + b - c) * regularizedGaussHypergeometric a b c t)
      (z ^ (c - 2) * (1 - z) ^ (a + b - c - 1) *
        regularizedGaussHypergeometric (a - 1) (b - 1) (c - 1) z) z := by
  rw [show c - 2 = c - 1 - 1 by ring]
  refine (hasDerivAt_cpow_mul_one_sub_cpow_mul a b c (c - 1) (a + b - c) hz hz₁).congr_deriv ?_
  linear_combination z ^ (c - 1 - 1) * (1 - z) ^ (a + b - c - 1) *
    mul_one_sub_mul_shift_eq_sub_one a b c z

/-! ### Higher derivatives of `𝐅` -/

/-- The set where both `z` and `1 - z` lie in the slit plane is open. -/
private theorem isOpen_inter_setOf_one_sub_mem : IsOpen (slitPlane ∩ {z | 1 - z ∈ slitPlane}) :=
  isOpen_slitPlane.inter isOpen_setOf_one_sub_mem_slitPlane

/-- One step of a weighted derivative tower whose members carry constant factors. -/
private theorem smul_deriv_smul_const_mul {w g : ℂ → ℂ} {g' : ℂ} (C : ℂ)
    (h : HasDerivAt (fun t => w t * g t) g' z) :
    w z • deriv (fun t => w t • (C * g t)) z = C * (w z * g') := by
  simp only [smul_eq_mul, mul_left_comm _ C, deriv_const_mul_field, h.deriv]

/-- **DLMF 15.5.2**, regularized: `(d/dz)ⁿ 𝐅(a, b; c; z) = (a)ₙ (b)ₙ 𝐅(a + n, b + n; c + n; z)` on
the cut plane, for all complex `a`, `b`, `c`. -/
theorem iteratedDeriv_regularizedGaussHypergeometric (n : ℕ) (a b c : ℂ) (hz : 1 - z ∈ slitPlane) :
    iteratedDeriv n (regularizedGaussHypergeometric a b c) z =
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
        regularizedGaussHypergeometric (a + n) (b + n) (c + n) z := by
  have h := TauCeti.iteratedDeriv_eqOn_of_derivative_tower (n := n)
    (F := fun k t => (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
      regularizedGaussHypergeometric (a + k) (b + k) (c + k) t)
    isOpen_setOf_one_sub_mem_slitPlane (fun k _ x hx =>
      ((hasDerivAt_regularizedGaussHypergeometric (a + k) (b + k) (c + k) hx).const_mul
        _).congr_deriv (by
          simp only [ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc]
          ring)) hz
  simpa using h

/-- **DLMF 15.5.3**, regularized: `(z d/dz z)ⁿ (z^{a - 1} 𝐅(a, b; c; z))
= (a)ₙ z^{a + n - 1} 𝐅(a + n, b; c; z)`, for all complex `a`, `b`, `c`. -/
theorem iterate_mul_deriv_mul_cpow_mul_regularizedGaussHypergeometric (n : ℕ) (a b c : ℂ)
    (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        (fun t => t ^ (a - 1) * regularizedGaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval a *
        (z ^ (a + n - 1) * regularizedGaussHypergeometric (a + n) b c z) := by
  have h := TauCeti.iterate_weight_smul_deriv_smul_eqOn_of_tower (n := n) (fun t => t)
    (F := fun k t => (ascPochhammer ℂ k).eval a *
      (t ^ (a + k - 1) * regularizedGaussHypergeometric (a + k) b c t))
    isOpen_inter_setOf_one_sub_mem (fun k _ x hx => by
      rw [smul_deriv_smul_const_mul _
        (hasDerivAt_mul_cpow_mul_regularizedGaussHypergeometric (a + k) b c hx.1 hx.2),
        ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc, add_sub_cancel_right,
        ← mul_cpow_sub_one (slitPlane_ne_zero hx.1) (a + k)]
      ring) ⟨hz, hz₁⟩
  simpa using h

/-- **DLMF 15.5.4**, regularized: `(d/dz)ⁿ (z^{c - 1} 𝐅(a, b; c; z))
= z^{c - n - 1} 𝐅(a, b; c - n; z)`, for all complex `a`, `b`, `c`. -/
theorem iteratedDeriv_cpow_mul_regularizedGaussHypergeometric (n : ℕ) (a b c : ℂ)
    (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    iteratedDeriv n (fun t => t ^ (c - 1) * regularizedGaussHypergeometric a b c t) z =
      z ^ (c - n - 1) * regularizedGaussHypergeometric a b (c - n) z := by
  have h := TauCeti.iteratedDeriv_eqOn_of_derivative_tower (n := n)
    (F := fun k t => t ^ (c - k - 1) * regularizedGaussHypergeometric a b (c - k) t)
    isOpen_inter_setOf_one_sub_mem (fun k _ x hx =>
      (hasDerivAt_cpow_mul_regularizedGaussHypergeometric a b (c - k) hx.1 hx.2).congr_deriv (by
        push_cast; ring_nf)) ⟨hz, hz₁⟩
  simpa using h

/-- **DLMF 15.5.5**, regularized: `(z d/dz z)ⁿ (z^{c - a - 1} (1 - z)^{a + b - c} 𝐅(a, b; c; z))
= (c - a)ₙ z^{c - a + n - 1} (1 - z)^{a - n + b - c} 𝐅(a - n, b; c; z)`, for all complex `a`, `b`,
`c`. -/
theorem iterate_mul_deriv_mul_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric (n : ℕ)
    (a b c : ℂ) (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        (fun t => t ^ (c - a - 1) * (1 - t) ^ (a + b - c) *
          regularizedGaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval (c - a) * (z ^ (c - a + n - 1) * (1 - z) ^ (a - n + b - c) *
        regularizedGaussHypergeometric (a - n) b c z) := by
  have h := TauCeti.iterate_weight_smul_deriv_smul_eqOn_of_tower (n := n) (fun t => t)
    (F := fun k t => (ascPochhammer ℂ k).eval (c - a) *
      (t ^ (c - a + k - 1) * (1 - t) ^ (a - k + b - c) *
        regularizedGaussHypergeometric (a - k) b c t))
    isOpen_inter_setOf_one_sub_mem (fun k _ x hx => by
      have hk := hasDerivAt_mul_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric
        (a - k) b c hx.1 hx.2
      rw [sub_sub_eq_add_sub, add_sub_right_comm] at hk
      rw [smul_deriv_smul_const_mul _ hk, ascPochhammer_succ_eval,
        show c - a + (k + 1 : ℕ) - 1 = c - a + k by push_cast; ring,
        show a - (k + 1 : ℕ) + b - c = a - k + b - c - 1 by push_cast; ring,
        show a - ((k + 1 : ℕ) : ℂ) = a - k - 1 by push_cast; ring,
        ← mul_cpow_sub_one (slitPlane_ne_zero hx.1) (c - a + k)]
      ring) ⟨hz, hz₁⟩
  simpa using h

/-- **DLMF 15.5.6**, regularized: `(d/dz)ⁿ ((1 - z)^{a + b - c} 𝐅(a, b; c; z))
= (c - a)ₙ (c - b)ₙ (1 - z)^{a + b - c - n} 𝐅(a, b; c + n; z)` on the cut plane, for all complex
`a`, `b`, `c`. -/
theorem iteratedDeriv_one_sub_cpow_mul_regularizedGaussHypergeometric (n : ℕ) (a b c : ℂ)
    (hz : 1 - z ∈ slitPlane) :
    iteratedDeriv n (fun t => (1 - t) ^ (a + b - c) * regularizedGaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval (c - a) * (ascPochhammer ℂ n).eval (c - b) *
        ((1 - z) ^ (a + b - c - n) * regularizedGaussHypergeometric a b (c + n) z) := by
  have h := TauCeti.iteratedDeriv_eqOn_of_derivative_tower (n := n)
    (F := fun k t => (ascPochhammer ℂ k).eval (c - a) * (ascPochhammer ℂ k).eval (c - b) *
      ((1 - t) ^ (a + b - c - k) * regularizedGaussHypergeometric a b (c + k) t))
    isOpen_setOf_one_sub_mem_slitPlane (fun k _ x hx => by
      have hk := hasDerivAt_one_sub_cpow_mul_regularizedGaussHypergeometric a b (c + k) hx
      simp only [← sub_sub (a + b) c (k : ℂ)] at hk
      refine (hk.const_mul _).congr_deriv ?_
      simp only [ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc, ← sub_sub]
      ring) hz
  simpa using h

/-- **DLMF 15.5.7**, regularized: `((1 - z) d/dz (1 - z))ⁿ ((1 - z)^{a - 1} 𝐅(a, b; c; z))
= (-1)ⁿ (a)ₙ (c - b)ₙ (1 - z)^{a + n - 1} 𝐅(a + n, b; c + n; z)` on the cut plane, for all complex
`a`, `b`, `c`. -/
theorem iterate_one_sub_mul_deriv_one_sub_cpow_mul_regularizedGaussHypergeometric (n : ℕ)
    (a b c : ℂ) (hz : 1 - z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => (1 - z) * deriv (fun t => (1 - t) * g t) z)^[n]
        (fun t => (1 - t) ^ (a - 1) * regularizedGaussHypergeometric a b c t) z =
      (-1) ^ n * (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (c - b) *
        ((1 - z) ^ (a + n - 1) * regularizedGaussHypergeometric (a + n) b (c + n) z) := by
  have h := TauCeti.iterate_weight_smul_deriv_smul_eqOn_of_tower (n := n) (fun t => 1 - t)
    (F := fun k t => (-1) ^ k * (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (c - b) *
      ((1 - t) ^ (a + k - 1) * regularizedGaussHypergeometric (a + k) b (c + k) t))
    isOpen_setOf_one_sub_mem_slitPlane (fun k _ x hx => by
      rw [smul_deriv_smul_const_mul _
        (hasDerivAt_one_sub_mul_one_sub_cpow_mul_regularizedGaussHypergeometric (a + k) b (c + k)
          hx),
        ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc, ← add_assoc,
        add_sub_cancel_right, ← mul_cpow_sub_one (slitPlane_ne_zero hx) (a + k)]
      ring) hz
  simpa using h

/-- **DLMF 15.5.8**, regularized:
`((1 - z) d/dz (1 - z))ⁿ (z^{c - 1} (1 - z)^{b - c} 𝐅(a, b; c; z))
= z^{c - n - 1} (1 - z)^{b - c + n} 𝐅(a - n, b; c - n; z)`, for all complex `a`, `b`, `c`. -/
theorem iterate_one_sub_mul_deriv_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric (n : ℕ)
    (a b c : ℂ) (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => (1 - z) * deriv (fun t => (1 - t) * g t) z)^[n]
        (fun t => t ^ (c - 1) * (1 - t) ^ (b - c) * regularizedGaussHypergeometric a b c t) z =
      z ^ (c - n - 1) * (1 - z) ^ (b - c + n) *
        regularizedGaussHypergeometric (a - n) b (c - n) z := by
  have h := TauCeti.iterate_weight_smul_deriv_smul_eqOn_of_tower (n := n) (fun t => 1 - t)
    (F := fun k t => t ^ (c - k - 1) * (1 - t) ^ (b - c + k) *
      regularizedGaussHypergeometric (a - k) b (c - k) t)
    isOpen_inter_setOf_one_sub_mem (fun k _ x hx => by
      have hk := hasDerivAt_one_sub_mul_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric
        (a - k) b (c - k) hx.1 hx.2
      simp only [← sub_add b c (k : ℂ)] at hk
      simp only [smul_eq_mul, hk.deriv]
      rw [show c - (k + 1 : ℕ) - 1 = c - k - 2 by push_cast; ring,
        show b - c + (k + 1 : ℕ) = b - c + k + 1 by push_cast; ring,
        show a - ((k + 1 : ℕ) : ℂ) = a - k - 1 by push_cast; ring,
        show c - ((k + 1 : ℕ) : ℂ) = c - k - 1 by push_cast; ring,
        TauCeti.cpow_add_one_of_ne_zero (slitPlane_ne_zero hx.2)]
      ring) ⟨hz, hz₁⟩
  simpa using h

/-- **DLMF 15.5.9**, regularized: `(d/dz)ⁿ (z^{c - 1} (1 - z)^{a + b - c} 𝐅(a, b; c; z))
= z^{c - n - 1} (1 - z)^{a + b - c - n} 𝐅(a - n, b - n; c - n; z)`, for all complex `a`, `b`,
`c`. -/
theorem iteratedDeriv_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric (n : ℕ)
    (a b c : ℂ) (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    iteratedDeriv n
        (fun t => t ^ (c - 1) * (1 - t) ^ (a + b - c) * regularizedGaussHypergeometric a b c t) z =
      z ^ (c - n - 1) * (1 - z) ^ (a + b - c - n) *
        regularizedGaussHypergeometric (a - n) (b - n) (c - n) z := by
  have h := TauCeti.iteratedDeriv_eqOn_of_derivative_tower (n := n)
    (F := fun k t => t ^ (c - k - 1) * (1 - t) ^ (a + b - c - k) *
      regularizedGaussHypergeometric (a - k) (b - k) (c - k) t)
    isOpen_inter_setOf_one_sub_mem (fun k _ x hx => by
      have hk := hasDerivAt_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric
        (a - k) (b - k) (c - k) hx.1 hx.2
      rw [show a - k + (b - k) - (c - k) = a + b - c - k by ring] at hk
      exact hk.congr_deriv (by push_cast; ring_nf)) ⟨hz, hz₁⟩
  simpa using h

/-! ### Higher derivatives of `F`

The formulas as printed in DLMF, for `F(a, b; c; z) = Γ(c) 𝐅(a, b; c; z)`. -/

/-- The factor `Γ(c)` of `F(a, b; c; ·)` in front of a product with a function `g`. -/
private theorem mul_gaussHypergeometric_eq (g : ℂ → ℂ) (a b c : ℂ) :
    (fun t => g t * gaussHypergeometric a b c t) =
      fun t => Gamma c * (g t * regularizedGaussHypergeometric a b c t) := by
  funext t
  rw [gaussHypergeometric_def, mul_left_comm]

/-- `Γ(c) = (c - n)ₙ Γ(c - n)` where `c - n` is not a pole of `Γ`. -/
private theorem Gamma_eq_ascPochhammer_mul_Gamma_sub {n : ℕ} (hc : ∀ k : ℕ, c - n ≠ -k) :
    Gamma c = (ascPochhammer ℂ n).eval (c - n) * Gamma (c - n) := by
  rw [← Gamma_add_natCast_eq_ascPochhammer_eval_mul hc, sub_add_cancel]

/-- The iterates of `g ↦ (z ↦ w(z) (d/dz)(w(z) g(z)))` commute with multiplication by a
constant. -/
private theorem iterate_const_mul (w : ℂ → ℂ) (C : ℂ) (g : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    (fun g : ℂ → ℂ => fun z => w z * deriv (fun t => w t * g t) z)^[n] (fun t => C * g t) z =
      C * (fun g : ℂ → ℂ => fun z => w z * deriv (fun t => w t * g t) z)^[n] g z :=
  congrFun (TauCeti.iterate_weight_smul_deriv_smul_const_smul w C g n) z

/-- `Γ(c) = Γ(c + n) / (c)ₙ` for every `c`: at a pole `c = -k` of `Γ` the left side is `0`, and so
is `Γ(c + n)` for `n ≤ k` and `(c)ₙ` for `n > k`. -/
private theorem Gamma_eq_Gamma_add_div_ascPochhammer (n : ℕ) (c : ℂ) :
    Gamma c = Gamma (c + n) / (ascPochhammer ℂ n).eval c := by
  by_cases hc : ∀ k : ℕ, c ≠ -k
  · have h := Gamma_add_natCast_eq_ascPochhammer_eval_mul hc n
    have h0 : Gamma (c + n) ≠ 0 := Gamma_ne_zero (TauCeti.add_natCast_ne_neg_natCast hc n)
    rw [h] at h0 ⊢
    rw [mul_div_cancel_left₀ _ (left_ne_zero_of_mul h0)]
  · push Not at hc
    obtain ⟨k, rfl⟩ := hc
    rcases lt_or_ge k n with hkn | hkn
    · rw [ascPochhammer_eval_neg_natCast_of_lt hkn, div_zero, Gamma_neg_nat_eq_zero]
    · have h : -(k : ℂ) + n = -((k - n : ℕ) : ℂ) := by
        push_cast [hkn]
        ring
      rw [h, Gamma_neg_nat_eq_zero, Gamma_neg_nat_eq_zero, zero_div]

/-- **DLMF 15.5.2**: `(d/dz)ⁿ F(a, b; c; z) = ((a)ₙ (b)ₙ / (c)ₙ) F(a + n, b + n; c + n; z)` on the
cut plane. At `c ∈ {0, -1, -2, …}` both sides are `0`. -/
theorem iteratedDeriv_gaussHypergeometric (n : ℕ) (a b c : ℂ)
    (hz : 1 - z ∈ slitPlane) :
    iteratedDeriv n (gaussHypergeometric a b c) z =
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b / (ascPochhammer ℂ n).eval c *
        gaussHypergeometric (a + n) (b + n) (c + n) z := by
  rw [funext (gaussHypergeometric_def a b c), iteratedDeriv_const_mul_field,
    iteratedDeriv_regularizedGaussHypergeometric n a b c hz, gaussHypergeometric_def,
    Gamma_eq_Gamma_add_div_ascPochhammer n c]
  ring

/-- **DLMF 15.5.3**: `(z d/dz z)ⁿ (z^{a - 1} F(a, b; c; z))
= (a)ₙ z^{a + n - 1} F(a + n, b; c; z)`. At `c ∈ {0, -1, -2, …}` both sides are `0`. -/
theorem iterate_mul_deriv_mul_cpow_mul_gaussHypergeometric (n : ℕ) (a b c : ℂ)
    (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        (fun t => t ^ (a - 1) * gaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval a *
        (z ^ (a + n - 1) * gaussHypergeometric (a + n) b c z) := by
  rw [mul_gaussHypergeometric_eq (fun t => t ^ (a - 1)), iterate_const_mul (fun t => t),
    iterate_mul_deriv_mul_cpow_mul_regularizedGaussHypergeometric n a b c hz hz₁,
    gaussHypergeometric_def]
  ring

/-- **DLMF 15.5.4**: `(d/dz)ⁿ (z^{c - 1} F(a, b; c; z))
= (c - n)ₙ z^{c - n - 1} F(a, b; c - n; z)`, for `c - n` not a nonpositive integer. -/
theorem iteratedDeriv_cpow_mul_gaussHypergeometric (n : ℕ) (a b : ℂ)
    (hc : ∀ k : ℕ, c - n ≠ -k) (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    iteratedDeriv n (fun t => t ^ (c - 1) * gaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval (c - n) *
        (z ^ (c - n - 1) * gaussHypergeometric a b (c - n) z) := by
  rw [mul_gaussHypergeometric_eq (fun t => t ^ (c - 1)), iteratedDeriv_const_mul_field,
    iteratedDeriv_cpow_mul_regularizedGaussHypergeometric n a b c hz hz₁, gaussHypergeometric_def,
    Gamma_eq_ascPochhammer_mul_Gamma_sub hc]
  ring

/-- **DLMF 15.5.5**: `(z d/dz z)ⁿ (z^{c - a - 1} (1 - z)^{a + b - c} F(a, b; c; z))
= (c - a)ₙ z^{c - a + n - 1} (1 - z)^{a - n + b - c} F(a - n, b; c; z)`. At
`c ∈ {0, -1, -2, …}` both sides are `0`. -/
theorem iterate_mul_deriv_mul_cpow_mul_one_sub_cpow_mul_gaussHypergeometric (n : ℕ) (a b c : ℂ)
    (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        (fun t => t ^ (c - a - 1) * (1 - t) ^ (a + b - c) * gaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval (c - a) * (z ^ (c - a + n - 1) * (1 - z) ^ (a - n + b - c) *
        gaussHypergeometric (a - n) b c z) := by
  rw [mul_gaussHypergeometric_eq (fun t => t ^ (c - a - 1) * (1 - t) ^ (a + b - c)),
    iterate_const_mul (fun t => t),
    iterate_mul_deriv_mul_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric n a b c hz hz₁,
    gaussHypergeometric_def]
  ring

/-- **DLMF 15.5.6**: `(d/dz)ⁿ ((1 - z)^{a + b - c} F(a, b; c; z))
= ((c - a)ₙ (c - b)ₙ / (c)ₙ) (1 - z)^{a + b - c - n} F(a, b; c + n; z)` on the cut plane. At
`c ∈ {0, -1, -2, …}` both sides are `0`. -/
theorem iteratedDeriv_one_sub_cpow_mul_gaussHypergeometric (n : ℕ) (a b c : ℂ)
    (hz : 1 - z ∈ slitPlane) :
    iteratedDeriv n (fun t => (1 - t) ^ (a + b - c) * gaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval (c - a) * (ascPochhammer ℂ n).eval (c - b) /
          (ascPochhammer ℂ n).eval c *
        ((1 - z) ^ (a + b - c - n) * gaussHypergeometric a b (c + n) z) := by
  rw [mul_gaussHypergeometric_eq (fun t => (1 - t) ^ (a + b - c)), iteratedDeriv_const_mul_field,
    iteratedDeriv_one_sub_cpow_mul_regularizedGaussHypergeometric n a b c hz,
    gaussHypergeometric_def, Gamma_eq_Gamma_add_div_ascPochhammer n c]
  ring

/-- **DLMF 15.5.7**: `((1 - z) d/dz (1 - z))ⁿ ((1 - z)^{a - 1} F(a, b; c; z))
= ((-1)ⁿ (a)ₙ (c - b)ₙ / (c)ₙ) (1 - z)^{a + n - 1} F(a + n, b; c + n; z)` on the cut plane. At
`c ∈ {0, -1, -2, …}` both sides are `0`. -/
theorem iterate_one_sub_mul_deriv_one_sub_cpow_mul_gaussHypergeometric (n : ℕ) (a b c : ℂ)
    (hz : 1 - z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => (1 - z) * deriv (fun t => (1 - t) * g t) z)^[n]
        (fun t => (1 - t) ^ (a - 1) * gaussHypergeometric a b c t) z =
      (-1) ^ n * (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (c - b) /
          (ascPochhammer ℂ n).eval c *
        ((1 - z) ^ (a + n - 1) * gaussHypergeometric (a + n) b (c + n) z) := by
  rw [mul_gaussHypergeometric_eq (fun t => (1 - t) ^ (a - 1)), iterate_const_mul (fun t => 1 - t),
    iterate_one_sub_mul_deriv_one_sub_cpow_mul_regularizedGaussHypergeometric n a b c hz,
    gaussHypergeometric_def, Gamma_eq_Gamma_add_div_ascPochhammer n c]
  ring

/-- **DLMF 15.5.8**: `((1 - z) d/dz (1 - z))ⁿ (z^{c - 1} (1 - z)^{b - c} F(a, b; c; z))
= (c - n)ₙ z^{c - n - 1} (1 - z)^{b - c + n} F(a - n, b; c - n; z)`, for `c - n` not a nonpositive
integer. -/
theorem iterate_one_sub_mul_deriv_cpow_mul_one_sub_cpow_mul_gaussHypergeometric (n : ℕ) (a b : ℂ)
    (hc : ∀ k : ℕ, c - n ≠ -k) (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => (1 - z) * deriv (fun t => (1 - t) * g t) z)^[n]
        (fun t => t ^ (c - 1) * (1 - t) ^ (b - c) * gaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval (c - n) * (z ^ (c - n - 1) * (1 - z) ^ (b - c + n) *
        gaussHypergeometric (a - n) b (c - n) z) := by
  rw [mul_gaussHypergeometric_eq (fun t => t ^ (c - 1) * (1 - t) ^ (b - c)),
    iterate_const_mul (fun t => 1 - t),
    iterate_one_sub_mul_deriv_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric n a b c hz
      hz₁, gaussHypergeometric_def, Gamma_eq_ascPochhammer_mul_Gamma_sub hc]
  ring

/-- **DLMF 15.5.9**: `(d/dz)ⁿ (z^{c - 1} (1 - z)^{a + b - c} F(a, b; c; z))
= (c - n)ₙ z^{c - n - 1} (1 - z)^{a + b - c - n} F(a - n, b - n; c - n; z)`, for `c - n` not a
nonpositive integer. -/
theorem iteratedDeriv_cpow_mul_one_sub_cpow_mul_gaussHypergeometric (n : ℕ) (a b : ℂ)
    (hc : ∀ k : ℕ, c - n ≠ -k) (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    iteratedDeriv n
        (fun t => t ^ (c - 1) * (1 - t) ^ (a + b - c) * gaussHypergeometric a b c t) z =
      (ascPochhammer ℂ n).eval (c - n) * (z ^ (c - n - 1) * (1 - z) ^ (a + b - c - n) *
        gaussHypergeometric (a - n) (b - n) (c - n) z) := by
  rw [mul_gaussHypergeometric_eq (fun t => t ^ (c - 1) * (1 - t) ^ (a + b - c)),
    iteratedDeriv_const_mul_field,
    iteratedDeriv_cpow_mul_one_sub_cpow_mul_regularizedGaussHypergeometric n a b c hz hz₁,
    gaussHypergeometric_def, Gamma_eq_ascPochhammer_mul_Gamma_sub hc]
  ring

end Complex
