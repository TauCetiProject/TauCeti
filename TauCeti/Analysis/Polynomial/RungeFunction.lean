/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ImaginaryAxis
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Nodal
import TauCeti.LinearAlgebra.Lagrange

/-!
# Runge's function and its interpolation error

Runge's function `f x = 1 / (1 + 25 x ^ 2)` is the classical example of a smooth function on
`[-1, 1]` whose polynomial interpolants at equally spaced points diverge near the endpoints,
while its interpolants at the Chebyshev points converge geometrically. The usual form
`1 / (1 + x ^ 2)` on `[-5, 5]` is the same function after the substitution `x ↦ 5 x`.

For real `t`, `f t = Im (1 / (t - z)) / 5` with `z = I / 5`, a pole of the holomorphic extension of
`f`. The Lagrange basis polynomials of real nodes are real, so the real interpolant of `f` is the
imaginary part, divided by `5`, of the complex interpolant of the Cauchy kernel `t ↦ 1 / (t - z)`,
whose error is known exactly (`Lagrange.X_sub_C_mul_interpolate_inv_sub`). This gives, for any
distinct real nodes with node polynomial `ω` and every real `x`, the exact error
`f x - p x = Im (ω x / (ω z * (x - z))) / 5` and the bound `|f x - p x| ≤ |ω x| / ‖ω z‖`.

At the `n + 1` Chebyshev points `ω = T (n + 1) / 2 ^ n`, so the bound is
`|T (n + 1) x| / ‖T (n + 1) z‖ ≤ 1 / ‖T (n + 1) z‖`. With `y = arsinh (1 / 5)` the pole is
`z = sinh y * I`, where `‖T (n + 1) z‖ ≥ sinh ((n + 1) y)`
(`TauCeti.abs_sinh_mul_le_norm_eval_T`). Hence the error on `[-1, 1]` is at most
`1 / sinh ((n + 1) arsinh (1 / 5))`, which decreases geometrically with ratio
`1 / ρ = 5 / (1 + √26)`.

## Main declarations

* `TauCeti.rungeFunction`: Runge's function `1 / (1 + 25 x ^ 2)`.
* `TauCeti.rungeFunction_eq_im_inv_sub`: `f x = Im (1 / (x - I / 5)) / 5`.
* `TauCeti.rungeFunction_sub_eval_interpolate`: the exact interpolation error of `f` at distinct
  real nodes.
* `TauCeti.abs_rungeFunction_sub_eval_interpolate_le`: the error is at most `|ω x| / ‖ω (I / 5)‖`.
* `TauCeti.abs_rungeFunction_sub_interpolate_chebyshevRoot_le`: at the `n + 1` Chebyshev points
  the error on `[-1, 1]` is at most `1 / sinh ((n + 1) arsinh (1 / 5))`.

## References

* C. Runge, *Über empirische Funktionen und die Interpolation zwischen äquidistanten Ordinaten*,
  Zeitschrift für Mathematik und Physik 46 (1901), 224–243.
* L. N. Trefethen and J. A. C. Weideman, *Two results on polynomial interpolation in equally
  spaced points*, Journal of Approximation Theory 65 (1991), 247–260.
* S. Bossoney and M. Troyanov, *A direct approach to Hermite interpolation*, arXiv:2607.17998,
  eqs. (4.3)–(4.4): the exact interpolation error of the Cauchy kernel.
-/

public section

noncomputable section

namespace TauCeti

open Polynomial Complex

/-- Runge's function `1 / (1 + 25 x ^ 2)`, smooth on `ℝ` with poles at `± I / 5` in the complex
plane. -/
def rungeFunction (x : ℝ) : ℝ :=
  1 / (1 + 25 * x ^ 2)

theorem rungeFunction_apply (x : ℝ) : rungeFunction x = 1 / (1 + 25 * x ^ 2) := (rfl)

/-- Runge's function is `1 / 5` times the imaginary part of the Cauchy kernel `1 / (x - I / 5)`. -/
theorem rungeFunction_eq_im_inv_sub (x : ℝ) :
    rungeFunction x = ((x : ℂ) - I / 5)⁻¹.im / 5 := by
  rw [rungeFunction_apply, inv_im, normSq_apply]
  simp
  field_simp
  ring

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}

/-- The exact error of interpolating Runge's function at distinct real nodes `v i`, `i ∈ s`: with
`ω = Lagrange.nodal s v` and `z = I / 5`, the interpolant `p` satisfies
`f x - p x = Im (ω x / (ω z * (x - z))) / 5` for every real `x`. -/
theorem rungeFunction_sub_eval_interpolate (hv : Set.InjOn v s) (x : ℝ) :
    rungeFunction x - (Lagrange.interpolate s v (fun i ↦ rungeFunction (v i))).eval x =
      ((((Lagrange.nodal s v).eval x : ℝ) : ℂ) /
        (aeval (I / 5) (Lagrange.nodal s v) * ((x : ℂ) - I / 5))).im / 5 := by
  set z : ℂ := I / 5
  have hv' : Set.InjOn (ofRealHom ∘ v) s := ofReal_injective.comp_injOn hv
  have hz : ∀ i ∈ s, (ofRealHom ∘ v) i ≠ z := fun i _ h ↦ by
    simpa [z] using congrArg Complex.im h
  have hxz : (x : ℂ) - z ≠ 0 := fun h ↦ by simpa [z] using congrArg Complex.im h
  have hmap : ∀ p : ℝ[X], aeval z p = (p.map ofRealHom).eval z := fun p ↦
    (eval_map_algebraMap p z).symm
  have hevx : ∀ p : ℝ[X], (p.map ofRealHom).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := fun p ↦ by
    rw [eval_map]
    exact eval₂_at_apply ofRealHom x
  -- The complex interpolant `P` of the Cauchy kernel, from its exact error.
  have h31 := congrArg (eval (x : ℂ)) (Lagrange.X_sub_C_mul_interpolate_inv_sub hv' hz)
  rw [← Lagrange.map_nodal, ← hmap] at h31
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one, hevx] at h31
  have hP : (Lagrange.interpolate s (ofRealHom ∘ v) fun i ↦ ((ofRealHom ∘ v) i - z)⁻¹).eval
      (x : ℂ) = ((x : ℂ) - z)⁻¹ - (((Lagrange.nodal s v).eval x : ℝ) : ℂ) /
        (aeval z (Lagrange.nodal s v) * ((x : ℂ) - z)) := by
    generalize (Lagrange.interpolate s (ofRealHom ∘ v) fun i ↦ ((ofRealHom ∘ v) i - z)⁻¹).eval
      (x : ℂ) = P at h31 ⊢
    calc P = ((x : ℂ) - z)⁻¹ * (((x : ℂ) - z) * P) := by rw [inv_mul_cancel_left₀ hxz]
      _ = _ := by rw [h31, div_eq_mul_inv, mul_inv]; ring
  -- The same interpolant as a combination of the real Lagrange basis polynomials.
  have hsum : (Lagrange.interpolate s (ofRealHom ∘ v) fun i ↦ ((ofRealHom ∘ v) i - z)⁻¹).eval
      (x : ℂ) = ∑ i ∈ s, ((v i : ℂ) - z)⁻¹ * (((Lagrange.basis s v i).eval x : ℝ) : ℂ) := by
    simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
      ← Lagrange.map_basis, hevx]
    rfl
  have hreal : (Lagrange.interpolate s v (fun i ↦ rungeFunction (v i))).eval x =
      ∑ i ∈ s, rungeFunction (v i) * (Lagrange.basis s v i).eval x := by
    simp [Lagrange.interpolate_apply, eval_finsetSum]
  have him := congrArg Complex.im (hP.symm.trans hsum)
  simp only [sub_im, im_sum, mul_im, ofReal_im, ofReal_re, mul_zero, zero_add] at him
  have hf : ∀ t : ℝ, rungeFunction t = 5⁻¹ * ((t : ℂ) - z)⁻¹.im := fun t ↦ by
    rw [rungeFunction_eq_im_inv_sub, div_eq_inv_mul]
  rw [hreal]
  simp only [hf, mul_assoc, ← Finset.mul_sum, ← him]
  ring

/-- The error of interpolating Runge's function at distinct real nodes `v i`, `i ∈ s`, is at most
`|ω x| / ‖ω (I / 5)‖`, where `ω = Lagrange.nodal s v` is the node polynomial. -/
theorem abs_rungeFunction_sub_eval_interpolate_le (hv : Set.InjOn v s) (x : ℝ) :
    |rungeFunction x - (Lagrange.interpolate s v (fun i ↦ rungeFunction (v i))).eval x| ≤
      |(Lagrange.nodal s v).eval x| / ‖aeval (I / 5) (Lagrange.nodal s v)‖ := by
  rw [rungeFunction_sub_eval_interpolate hv, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  have hxz : 1 ≤ 5 * ‖(x : ℂ) - I / 5‖ := by
    have := abs_im_le_norm ((x : ℂ) - I / 5)
    simp at this
    linarith
  calc |(_ : ℂ).im| / 5 ≤ ‖(((Lagrange.nodal s v).eval x : ℝ) : ℂ) /
        (aeval (I / 5) (Lagrange.nodal s v) * ((x : ℂ) - I / 5))‖ / 5 := by
        gcongr; exact abs_im_le_norm _
    _ = |(Lagrange.nodal s v).eval x| / ‖aeval (I / 5) (Lagrange.nodal s v)‖ /
          (5 * ‖(x : ℂ) - I / 5‖) := by
        rw [norm_div, norm_mul, norm_real, Real.norm_eq_abs]; ring
    _ ≤ _ := div_le_self (by positivity) hxz

open Polynomial.Chebyshev in
/-- **Convergence of Chebyshev interpolation for Runge's function.** On `[-1, 1]` the interpolant
of Runge's function at the `n + 1` Chebyshev points `chebyshevRoot (n + 1) i`, `i ≤ n`, errs by at
most `1 / sinh ((n + 1) arsinh (1 / 5))`. This bound decreases geometrically in `n`. -/
theorem abs_rungeFunction_sub_interpolate_chebyshevRoot_le (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |rungeFunction x -
        (Lagrange.interpolate (Finset.range (n + 1)) (chebyshevRoot (n + 1))
          (fun i ↦ rungeFunction (chebyshevRoot (n + 1) i))).eval x| ≤
      1 / Real.sinh ((n + 1) * Real.arsinh (1 / 5)) := by
  refine (abs_rungeFunction_sub_eval_interpolate_le (chebyshevRoot_injOn (n + 1)) x).trans ?_
  have hT := abs_sinh_mul_le_norm_eval_T (Real.arsinh (1 / 5)) ((n : ℤ) + 1)
  rw [Real.sinh_arsinh] at hT
  push_cast at hT
  have hpos : 0 < Real.sinh ((n + 1) * Real.arsinh (1 / 5)) :=
    Real.sinh_pos_iff.mpr (mul_pos (by positivity) (Real.arsinh_pos_iff.mpr (by norm_num)))
  rw [abs_of_pos hpos, show (1 / 5 * I : ℂ) = I / 5 by ring] at hT
  have hTx : |(T ℝ ((n : ℤ) + 1)).eval x| ≤ 1 := abs_eval_T_real_le_one _ (abs_le.mpr hx)
  rw [nodal_chebyshevRoot, eval_mul, eval_C, map_mul, Polynomial.aeval_C, aeval_T, abs_mul,
    norm_mul, abs_of_pos (by positivity), Complex.coe_algebraMap, norm_real,
    Real.norm_of_nonneg (by positivity), mul_div_mul_left _ _ (by positivity)]
  calc |(T ℝ ((n : ℤ) + 1)).eval x| / ‖(T ℂ ((n : ℤ) + 1)).eval (I / 5)‖
      ≤ 1 / ‖(T ℂ ((n : ℤ) + 1)).eval (I / 5)‖ := by gcongr
    _ ≤ _ := by gcongr

end TauCeti
