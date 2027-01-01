/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Complex
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# The Laplacian in polar and cylindrical coordinates

For a function `f` on the plane `ℂ` that is `C²` at `ρ e^{iφ}`, `ρ ≠ 0`,

`Δ f (ρ e^{iφ}) = ∂ρ² f + ρ⁻¹ ∂ρ f + ρ⁻² ∂φ² f`,

where the derivatives are those of `(ρ, φ) ↦ f (ρ e^{iφ})`. Adding the second derivative in the
height gives the Laplacian of a function on three-dimensional Euclidean space in cylindrical
coordinates. The radius may be negative, and the angle is any real number.

## Main statements

* `ContDiffAt.laplacian_polar`: the Laplacian on `ℂ` in polar coordinates.
* `ContDiffAt.laplacian_eq_laplacian_complex_add`: on `EuclideanSpace ℝ (Fin 3)` the Laplacian is
  the sum of the Laplacian in the horizontal plane, read as `ℂ`, and the second derivative in the
  height.
* `ContDiffAt.laplacian_cylindrical`: the Laplacian on `EuclideanSpace ℝ (Fin 3)` in cylindrical
  coordinates.
-/

public section

open Complex InnerProductSpace Laplacian

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The Laplacian in polar coordinates.** If `f : ℂ → F` is `C²` at `ρ e^{iφ}` and `ρ ≠ 0`, then
`Δ f (ρ e^{iφ}) = ∂ρ² f + ρ⁻¹ ∂ρ f + ρ⁻² ∂φ² f`, with the derivatives of
`(ρ, φ) ↦ f (ρ e^{iφ})`. -/
theorem ContDiffAt.laplacian_polar {f : ℂ → F} {ρ φ : ℝ}
    (hf : ContDiffAt ℝ 2 f (ρ * Complex.exp (φ * I))) (hρ : ρ ≠ 0) :
    Δ f (ρ * Complex.exp (φ * I)) =
      deriv (deriv fun r : ℝ ↦ f (r * Complex.exp (φ * I))) ρ +
        ρ⁻¹ • deriv (fun r : ℝ ↦ f (r * Complex.exp (φ * I))) ρ +
        (ρ ^ 2)⁻¹ • deriv (deriv fun t : ℝ ↦ f (ρ * Complex.exp (t * I))) φ := by
  set e := Complex.exp (φ * I)
  set w := ρ * e
  have hray : HasDerivAt (fun r : ℝ ↦ r * e) e ρ := by
    simpa only [circleMap_zero] using TauCeti.hasDerivAt_circleMap_radius 0 ρ φ
  -- The orthonormal frame `(e, i e)`, with `e = e^{iφ}`.
  have hΔ : Δ f w = fderiv ℝ (fderiv ℝ f) w e e + fderiv ℝ (fderiv ℝ f) w (e * I) (e * I) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_orthonormalBasis
      (orthonormalBasisOneI.map (rotation (Circle.exp φ)))]
    simp [Fin.sum_univ_two, e]
  have h₁ : deriv (fun r : ℝ ↦ f (r * e)) ρ = fderiv ℝ f w e :=
    ((hf.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt ρ hray).deriv
  have h₂ : deriv (deriv fun r : ℝ ↦ f (r * e)) ρ = fderiv ℝ (fderiv ℝ f) w e e := by
    have h := ContDiffAt.deriv_deriv_comp_add_smul (f := f) (x := 0) (y := e) (t := ρ)
      (by simpa using hf)
    simpa using h
  have h₃ : deriv (deriv fun t : ℝ ↦ f (ρ * Complex.exp (t * I))) φ =
      ρ ^ 2 • fderiv ℝ (fderiv ℝ f) w (e * I) (e * I) - ρ • fderiv ℝ f w e := by
    have h := TauCeti.iteratedDeriv_two_comp (f := f) (γ := circleMap 0 ρ) (t := φ)
      (by simpa only [circleMap_zero] using hf) (contDiff_circleMap 0 ρ).contDiffAt
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, TauCeti.deriv_deriv_circleMap,
      deriv_circleMap, Function.comp_def, circleMap_zero] at h
    rw [show w * I = ρ • (e * I) by rw [real_smul, ← mul_assoc],
      show -w = -(ρ • e) by rw [real_smul], map_neg, map_smul, ← sub_eq_add_neg,
      map_smul, map_smul, smul_apply, smul_smul, ← sq] at h
    exact h
  rw [hΔ, h₁, h₂, h₃, smul_sub, inv_smul_smul₀ (pow_ne_zero 2 hρ), smul_smul,
    show (ρ ^ 2)⁻¹ * ρ = ρ⁻¹ by field_simp]
  abel

/-- A function on `EuclideanSpace ℝ (Fin 3)` that is `C²` at `(w, z)` is `C²` at `w` on the
horizontal plane at height `z`, read as `ℂ`. -/
private theorem ContDiffAt.comp_horizontal {f : EuclideanSpace ℝ (Fin 3) → F} {w : ℂ} {z : ℝ}
    (hf : ContDiffAt ℝ 2 f !₂[w.re, w.im, z]) :
    ContDiffAt ℝ 2 (fun v : ℂ ↦ f !₂[v.re, v.im, z]) w := by
  refine ContDiffAt.comp w hf ((contDiffAt_piLp 2).2 fun i ↦ ?_)
  fin_cases i
  exacts [reCLM.contDiff.contDiffAt, imCLM.contDiff.contDiffAt, contDiffAt_const]

/-- If `f` on `EuclideanSpace ℝ (Fin 3)` is `C²` at `(w, z)`, its Laplacian there is the sum of
its Laplacian in the horizontal plane, read as `ℂ`, and its second derivative in the height. -/
theorem ContDiffAt.laplacian_eq_laplacian_complex_add {f : EuclideanSpace ℝ (Fin 3) → F} {w : ℂ}
    {z : ℝ} (hf : ContDiffAt ℝ 2 f !₂[w.re, w.im, z]) :
    Δ f !₂[w.re, w.im, z] = Δ (fun v : ℂ ↦ f !₂[v.re, v.im, z]) w +
      deriv (deriv fun t : ℝ ↦ f !₂[w.re, w.im, t]) z := by
  -- The three coordinate lines through `(w, z)`, parametrized by the coordinate.
  have h0 (s : ℝ) : (!₂[0, w.im, z] : EuclideanSpace ℝ (Fin 3)) +
      s • EuclideanSpace.single 0 1 = !₂[s, w.im, z] := by
    ext i; fin_cases i <;> simp
  have h1 (s : ℝ) : (!₂[w.re, 0, z] : EuclideanSpace ℝ (Fin 3)) +
      s • EuclideanSpace.single 1 1 = !₂[w.re, s, z] := by
    ext i; fin_cases i <;> simp
  have h2 (s : ℝ) : (!₂[w.re, w.im, 0] : EuclideanSpace ℝ (Fin 3)) +
      s • EuclideanSpace.single 2 1 = !₂[w.re, w.im, s] := by
    ext i; fin_cases i <;> simp
  have hd0 := ContDiffAt.deriv_deriv_comp_add_smul (𝕜 := ℝ) (f := f) (x := !₂[0, w.im, z])
    (y := EuclideanSpace.single 0 1) (t := w.re) (by rwa [h0])
  have hd1 := ContDiffAt.deriv_deriv_comp_add_smul (𝕜 := ℝ) (f := f) (x := !₂[w.re, 0, z])
    (y := EuclideanSpace.single 1 1) (t := w.im) (by rwa [h1])
  have hd2 := ContDiffAt.deriv_deriv_comp_add_smul (𝕜 := ℝ) (f := f) (x := !₂[w.re, w.im, 0])
    (y := EuclideanSpace.single 2 1) (t := z) (by rwa [h2])
  simp only [h0] at hd0
  simp only [h1] at hd1
  simp only [h2] at hd2
  rw [hf.comp_horizontal.laplacian_eq_deriv_deriv_re_add_im, hd0, hd1, hd2,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [Fin.sum_univ_three]

/-- **The Laplacian in cylindrical coordinates.** If `f` on `EuclideanSpace ℝ (Fin 3)` is `C²` at
`(ρ cos φ, ρ sin φ, z)` and `ρ ≠ 0`, then there `Δ f = ∂ρ² f + ρ⁻¹ ∂ρ f + ρ⁻² ∂φ² f + ∂z² f`, with
the derivatives of `(ρ, φ, z) ↦ f (ρ cos φ, ρ sin φ, z)`. -/
theorem ContDiffAt.laplacian_cylindrical {f : EuclideanSpace ℝ (Fin 3) → F} {ρ φ z : ℝ}
    (hf : ContDiffAt ℝ 2 f !₂[ρ * Real.cos φ, ρ * Real.sin φ, z]) (hρ : ρ ≠ 0) :
    Δ f !₂[ρ * Real.cos φ, ρ * Real.sin φ, z] =
      deriv (deriv fun r : ℝ ↦ f !₂[r * Real.cos φ, r * Real.sin φ, z]) ρ +
        ρ⁻¹ • deriv (fun r : ℝ ↦ f !₂[r * Real.cos φ, r * Real.sin φ, z]) ρ +
        (ρ ^ 2)⁻¹ • deriv (deriv fun t : ℝ ↦ f !₂[ρ * Real.cos t, ρ * Real.sin t, z]) φ +
        deriv (deriv fun s : ℝ ↦ f !₂[ρ * Real.cos φ, ρ * Real.sin φ, s]) z := by
  have hre (r t : ℝ) : ((r : ℂ) * Complex.exp (t * I)).re = r * Real.cos t := by
    rw [re_ofReal_mul, exp_ofReal_mul_I_re]
  have him (r t : ℝ) : ((r : ℂ) * Complex.exp (t * I)).im = r * Real.sin t := by
    rw [im_ofReal_mul, exp_ofReal_mul_I_im]
  rw [← hre, ← him] at hf ⊢
  rw [hf.laplacian_eq_laplacian_complex_add, hf.comp_horizontal.laplacian_polar hρ]
  simp only [hre, him]
