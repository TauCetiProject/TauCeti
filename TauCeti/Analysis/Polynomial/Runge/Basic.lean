/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.BigOperators
import TauCeti.LinearAlgebra.Lagrange

/-!
# Runge's function and its interpolation error

Runge's function is `f(x) = 1 / (1 + 25 x²)` (`TauCeti.rungeFunction`); the usual form
`1 / (1 + x²)` on `[-5, 5]` is the same function after the substitution `x ↦ 5 x`. In Runge's
example its interpolants at equally spaced points of `[-1, 1]` diverge near `±1`, while those at
the Chebyshev points converge to it geometrically
(`TauCeti.abs_rungeFunction_sub_interpolate_chebyshevRoot_le`).

Both behaviours are read off an exact formula for the interpolation error. For real `t`,
`f(t) = Im((t - i / 5)⁻¹) / 5`, so the real interpolant of `f` at real nodes is `1 / 5` times the
imaginary part of the complex interpolant of the Cauchy kernel `t ↦ (t - i / 5)⁻¹`, whose error is
known exactly (`Lagrange.X_sub_C_mul_interpolate_inv_sub`). With `ω` the node polynomial and
`z = i / 5`, this gives `f(x) - p(x) = ω(x) Im((ω(z) (x - z))⁻¹) / 5`, and since
`|x - z| ≥ 1 / 5`, the bound `|f(x) - p(x)| ≤ |ω(x)| / |ω(z)|`.

## Main declarations

* `TauCeti.rungeFunction`: Runge's function `x ↦ 1 / (1 + 25 x²)`.
* `TauCeti.rungeFunction_eq_im_inv`: `f(x) = Im((x - i / 5)⁻¹) / 5`.
* `TauCeti.rungeFunction_sub_eval_interpolate`: the exact interpolation error of `f` at real
  nodes distinct on `s`.
* `TauCeti.abs_rungeFunction_sub_eval_interpolate_le`: the error at `x` is at most
  `|ω(x)| / |ω(i / 5)|`.

## References

* C. Runge, *Über empirische Funktionen und die Interpolation zwischen äquidistanten Ordinaten*,
  Z. Math. Phys. 46 (1901), 224–243.
* S. Bossoney and M. Troyanov, *A direct approach to Hermite interpolation*, arXiv:2607.17998,
  eqs. (4.3)–(4.4): the exact error of interpolating a Cauchy kernel.
-/

public section

noncomputable section

namespace TauCeti

open Complex Polynomial

/-- Runge's function `x ↦ 1 / (1 + 25 x²)`, the function of Runge's example of polynomial
interpolation on `[-1, 1]`. It has poles at `± i / 5`. -/
def rungeFunction (x : ℝ) : ℝ :=
  1 / (1 + 25 * x ^ 2)

/-- The defining formula of `rungeFunction`. -/
theorem rungeFunction_def (x : ℝ) : rungeFunction x = 1 / (1 + 25 * x ^ 2) :=
  (rfl)

/-- Runge's function is `1 / 5` times the imaginary part of the Cauchy kernel `(x - i / 5)⁻¹`. -/
theorem rungeFunction_eq_im_inv (x : ℝ) : rungeFunction x = ((x - I / 5 : ℂ)⁻¹).im / 5 := by
  rw [rungeFunction_def, inv_im, normSq_apply]
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, div_ofNat_re, div_ofNat_im, I_re, I_im]
  field_simp
  ring

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}

/-- The interpolant of Runge's function at real nodes `v i`, `i ∈ s`, is `1 / 5` times the
imaginary part of the complex interpolant of the Cauchy kernel `t ↦ (t - i / 5)⁻¹`. -/
theorem eval_interpolate_rungeFunction (x : ℝ) :
    (Lagrange.interpolate s v fun i ↦ rungeFunction (v i)).eval x =
      ((Lagrange.interpolate s (fun i ↦ (v i : ℂ)) fun i ↦ ((v i : ℂ) - I / 5)⁻¹).eval
        (x : ℂ)).im / 5 := by
  have hb (i : ι) : (Lagrange.basis s (fun i ↦ (v i : ℂ)) i).eval (x : ℂ) =
      (((Lagrange.basis s v i).eval x : ℝ) : ℂ) := by
    simp only [← ofRealHom_eq_coe]
    rw [← Lagrange.map_basis, eval_map, eval₂_at_apply]
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, hb, im_sum,
    Finset.sum_div, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, rungeFunction_eq_im_inv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The interpolation error of Runge's function `f` at real nodes `v i` distinct on `s`: with
`ω = nodal s v` the node polynomial, `p` the interpolant and `z = i / 5`,
`f(x) - p(x) = ω(x) Im((ω(z) (x - z))⁻¹) / 5`, where `ω(z)` is computed over `ℂ`. -/
theorem rungeFunction_sub_eval_interpolate (hv : Set.InjOn v s) (x : ℝ) :
    rungeFunction x - (Lagrange.interpolate s v fun i ↦ rungeFunction (v i)).eval x =
      (Lagrange.nodal s v).eval x *
        (((Lagrange.nodal s fun i ↦ (v i : ℂ)).eval (I / 5) * (x - I / 5))⁻¹).im / 5 := by
  have hvC : Set.InjOn (fun i ↦ (v i : ℂ)) s := ofReal_injective.comp_injOn hv
  have hz : ∀ i ∈ s, (v i : ℂ) ≠ I / 5 := fun i _ h ↦ by
    simpa using congrArg im h
  have hxz : (x : ℂ) - I / 5 ≠ 0 := fun h ↦ by
    simpa using congrArg im h
  have hω : (Lagrange.nodal s fun i ↦ (v i : ℂ)).eval (x : ℂ) = (Lagrange.nodal s v).eval x := by
    simp only [← ofRealHom_eq_coe]
    rw [← Lagrange.map_nodal, eval_map, eval₂_at_apply]
  have hp := congrArg (eval (x : ℂ)) (Lagrange.X_sub_C_mul_interpolate_inv_sub hvC hz)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one, hω] at hp
  have hpC : (Lagrange.interpolate s (fun i ↦ (v i : ℂ)) fun i ↦ ((v i : ℂ) - I / 5)⁻¹).eval
      (x : ℂ) = ((x : ℂ) - I / 5)⁻¹ - (Lagrange.nodal s v).eval x *
        ((Lagrange.nodal s fun i ↦ (v i : ℂ)).eval (I / 5) * (x - I / 5))⁻¹ := by
    rw [← mul_right_inj' hxz, hp, mul_sub, mul_inv_cancel₀ hxz, mul_inv, mul_left_comm,
      mul_comm _ (_ - _)⁻¹, mul_inv_cancel_left₀ hxz, mul_comm]
  rw [eval_interpolate_rungeFunction, rungeFunction_eq_im_inv, hpC, sub_im, im_ofReal_mul]
  ring

/-- The interpolation error of Runge's function at real nodes `v i` distinct on `s` is at most
`|ω(x)| / |ω(i / 5)|`, where `ω = nodal s v` is the node polynomial and `ω(i / 5)` is computed
over `ℂ`. -/
theorem abs_rungeFunction_sub_eval_interpolate_le (hv : Set.InjOn v s) (x : ℝ) :
    |rungeFunction x - (Lagrange.interpolate s v fun i ↦ rungeFunction (v i)).eval x| ≤
      |(Lagrange.nodal s v).eval x| / ‖(Lagrange.nodal s fun i ↦ (v i : ℂ)).eval (I / 5)‖ := by
  set W := (Lagrange.nodal s fun i ↦ (v i : ℂ)).eval (I / 5)
  have hxz : (5 : ℝ)⁻¹ ≤ ‖(x : ℂ) - I / 5‖ := by
    simpa using abs_im_le_norm ((x : ℂ) - I / 5)
  rw [rungeFunction_sub_eval_interpolate hv, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  calc |(Lagrange.nodal s v).eval x| * |((W * (x - I / 5))⁻¹).im| / 5
      ≤ |(Lagrange.nodal s v).eval x| * ‖(W * (x - I / 5))⁻¹‖ / 5 := by
        gcongr
        exact abs_im_le_norm _
    _ = |(Lagrange.nodal s v).eval x| / ‖W‖ * (‖(x : ℂ) - I / 5‖⁻¹ / 5) := by
        rw [norm_inv, norm_mul, mul_inv]
        ring
    _ ≤ |(Lagrange.nodal s v).eval x| / ‖W‖ * 1 := by
        gcongr
        rw [div_le_one (by norm_num)]
        exact inv_le_of_inv_le₀ (by norm_num) hxz
    _ = |(Lagrange.nodal s v).eval x| / ‖W‖ := mul_one _

end TauCeti
