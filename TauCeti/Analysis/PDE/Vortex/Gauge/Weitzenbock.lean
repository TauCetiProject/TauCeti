/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Gauge.Fixed
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Pointwise Weitzenböck formulas for the gauge-fixed vortex operator

This file proves the pointwise Weitzenböck formulas for `L_x L_x*` and `L_x* L_x`, where
`L_x = d₀* ⊕ d₁` (`gaugeFixedOperator`) is the gauge-fixed linearization of the plane vortex
equation and `L_x*` (`gaugeFixedAdjoint`) is its formal `L²` adjoint, in the coordinates of
`TauCeti.Analysis.PDE.Vortex.Gauge.Fixed`.

## Main results

* `gaugeFixedOperator_gaugeFixedAdjoint`: the pointwise Weitzenböck formula for `L_x L_x*` at
  every field, with the vortex defects `equation x` appearing explicitly. In complex notation,
  with `φ = α / 2`, `η = (ξ, ζ)`, `∇ = d + a` and the complex defect `E = ∂bar_a α`, it reads
  `L_x L_x* (ξ, ζ) = (-Δ ξ + |φ|² ξ + i (conj ζ) E, -Δ_a ζ + (*iF_a + |φ|²) ζ + i E (conj ξ))`.
* `gaugeFixedOperator_gaugeFixedAdjoint_of_equation_eq_zero`: at a point where the vortex
  equation holds, `L_x L_x* = (-Δ + |φ|²) ⊕ (-Δ_a + 1 / 8 + |φ|² / 2)`. Both summands are
  nonnegative Schrödinger operators, which is how the cokernel of `L_x` is shown to vanish at a
  vortex.
* `gaugeFixedAdjoint_gaugeFixedOperator`: the pointwise Weitzenböck formula for `L_x* L_x` at
  every field. In complex notation, with `κ = curvature x z` and the holomorphic derivative
  `∂_a φ`, it reads
  `L_x* L_x (ξ, ζ) = ((-Δ + |φ|²) ξ + K ζ, (-Δ_a + κ + |φ|²) ζ + Kᵀ ξ)`, where the real matrix
  `K` is built from the components of `2 ∂_a φ`; the defects `∂bar_a α` do not enter.
* `gaugeFixedAdjoint_gaugeFixedOperator_of_equation_eq_zero`: at a point where the vortex
  equation holds, `κ = |φ|² / 2 - 1 / 8` and `2 ∂_a φ = ∇₁ α`, so the section potential is
  `3 |φ|² / 2 - 1 / 8` and `K` is multiplication by `i conj (∇₁ α)`. Unlike `L_x L_x*`, this
  operator is not a sum of nonnegative Schrödinger operators, since the coupling `K` has no
  sign; small `|∇₁ α|` and `|α|` close to one suffice for it to be coercive.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980.
* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277--292.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex
open scoped Laplacian

/-- **The Weitzenböck formula for `L_x L_x*`** at an arbitrary field, with the vortex defects
`E = equation x z` displayed. With `P = p² + q² = |α|² / 4`, the connection part is
`(-Δ + P) η` plus defect couplings, while the section part is `-Δ_a ζ + (E₀ + 1 / 8 + P / 2) ζ`
plus defect couplings, where `-Δ_a` is the covariant Laplacian of `ζ = η₂ + i η₃` for
`∇ = d + a` and `E₀ + 1 / 8 - P / 2 = *iF_a`. In real coordinates
`-Δ_a ζ = -Δ ζ - i (∂₁ A₁ + ∂₂ A₂) ζ - 2 i (A₁ ∂₁ ζ + A₂ ∂₂ ζ) + |A|² ζ`. -/
theorem gaugeFixedOperator_gaugeFixedAdjoint {x η : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hx : DifferentiableAt ℝ x z) (hη : ContDiffAt ℝ 2 η z) :
    gaugeFixedOperator x (gaugeFixedAdjoint x η) z =
      !₂[-Δ (fun w ↦ η w 0) z + (x z 2 ^ 2 + x z 3 ^ 2) * η z 0 -
          η z 2 * equation x z 2 + η z 3 * equation x z 1,
        -Δ (fun w ↦ η w 1) z + (x z 2 ^ 2 + x z 3 ^ 2) * η z 1 +
          η z 2 * equation x z 1 + η z 3 * equation x z 2,
        -Δ (fun w ↦ η w 2) z +
          (equation x z 0 + 1 / 8 + (x z 2 ^ 2 + x z 3 ^ 2) / 2 + x z 0 ^ 2 + x z 1 ^ 2) *
            η z 2 +
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * η z 3 +
          2 * (x z 0 * fderiv ℝ (fun w ↦ η w 3) z 1 + x z 1 * fderiv ℝ (fun w ↦ η w 3) z I) -
          equation x z 2 * η z 0 + equation x z 1 * η z 1,
        -Δ (fun w ↦ η w 3) z +
          (equation x z 0 + 1 / 8 + (x z 2 ^ 2 + x z 3 ^ 2) / 2 + x z 0 ^ 2 + x z 1 ^ 2) *
            η z 3 -
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * η z 2 -
          2 * (x z 0 * fderiv ℝ (fun w ↦ η w 2) z 1 + x z 1 * fderiv ℝ (fun w ↦ η w 2) z I) +
          equation x z 1 * η z 0 + equation x z 2 * η z 1] := by
  have hxi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ x w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hx :)
  have hηi (i : Fin 4) : ContDiffAt ℝ 2 (fun w ↦ η w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z hη :)
  have hdη (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ η w i) z :=
    (hηi i).differentiableAt (by norm_num)
  have hdd (i : Fin 4) : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ η w i)) z :=
    ((hηi i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomm (i : Fin 4) := ((hηi i).isSymmSndFDerivAt (by norm_num)).eq (1 : ℂ) I
  ext i
  fin_cases i <;>
    simp (disch := fun_prop) [
      laplacian_eq_sum_fderiv_fderiv_apply orthonormalBasisOneI (hdd _), Fin.sum_univ_two,
      fderiv_fun_sub,
      fderiv_fun_add, fderiv_fun_mul, fderiv_fun_neg,
      fderiv_clm_apply (hdd _) (differentiableAt_const _), hcomm] <;>
    ring

/-- **The Weitzenböck formula at a vortex**: where the vortex equation holds,
`L_x L_x* = (-Δ + P) ⊕ (-Δ_a + 1 / 8 + P / 2)` with `P = p² + q² = |α|² / 4`. The section part is
displayed in real coordinates as in `gaugeFixedOperator_gaugeFixedAdjoint`. -/
theorem gaugeFixedOperator_gaugeFixedAdjoint_of_equation_eq_zero
    {x η : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hx : DifferentiableAt ℝ x z) (hη : ContDiffAt ℝ 2 η z) (hsol : equation x z = 0) :
    gaugeFixedOperator x (gaugeFixedAdjoint x η) z =
      !₂[-Δ (fun w ↦ η w 0) z + (x z 2 ^ 2 + x z 3 ^ 2) * η z 0,
        -Δ (fun w ↦ η w 1) z + (x z 2 ^ 2 + x z 3 ^ 2) * η z 1,
        -Δ (fun w ↦ η w 2) z +
          (1 / 8 + (x z 2 ^ 2 + x z 3 ^ 2) / 2 + x z 0 ^ 2 + x z 1 ^ 2) * η z 2 +
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * η z 3 +
          2 * (x z 0 * fderiv ℝ (fun w ↦ η w 3) z 1 + x z 1 * fderiv ℝ (fun w ↦ η w 3) z I),
        -Δ (fun w ↦ η w 3) z +
          (1 / 8 + (x z 2 ^ 2 + x z 3 ^ 2) / 2 + x z 0 ^ 2 + x z 1 ^ 2) * η z 3 -
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * η z 2 -
          2 * (x z 0 * fderiv ℝ (fun w ↦ η w 2) z 1 + x z 1 * fderiv ℝ (fun w ↦ η w 2) z I)] := by
  rw [gaugeFixedOperator_gaugeFixedAdjoint hx hη]
  ext i
  fin_cases i <;> simp [hsol]

/-- **The Weitzenböck formula for `L_x* L_x`** at an arbitrary field. With `P = p² + q² = |α|² / 4`
and `κ = curvature x z`, so that `F_a = i κ ds ∧ dt`, the connection part is `(-Δ + P) ξ` and the
section part is `-Δ_a ζ + (κ + P) ζ`, with the covariant Laplacian `-Δ_a` of `ζ = y₂ + i y₃`
displayed in real coordinates as in `gaugeFixedOperator_gaugeFixedAdjoint`. The two parts are
coupled at order zero through the real coefficients `d + i c = ∇₁ φ - i ∇₂ φ` of the
holomorphic derivative `2 ∂_a φ` of `φ = α / 2`, and the defects `∂bar_a α` do not appear. -/
theorem gaugeFixedAdjoint_gaugeFixedOperator {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hx : DifferentiableAt ℝ x z) (hy : ContDiffAt ℝ 2 y z) :
    gaugeFixedAdjoint x (gaugeFixedOperator x y) z =
      !₂[-Δ (fun w ↦ y w 0) z + (x z 2 ^ 2 + x z 3 ^ 2) * y z 0 +
          (x z 0 * x z 2 + x z 1 * x z 3 - fderiv ℝ (fun w ↦ x w 2) z I +
            fderiv ℝ (fun w ↦ x w 3) z 1) * y z 2 -
          (x z 1 * x z 2 - x z 0 * x z 3 + fderiv ℝ (fun w ↦ x w 2) z 1 +
            fderiv ℝ (fun w ↦ x w 3) z I) * y z 3,
        -Δ (fun w ↦ y w 1) z + (x z 2 ^ 2 + x z 3 ^ 2) * y z 1 +
          (x z 1 * x z 2 - x z 0 * x z 3 + fderiv ℝ (fun w ↦ x w 2) z 1 +
            fderiv ℝ (fun w ↦ x w 3) z I) * y z 2 +
          (x z 0 * x z 2 + x z 1 * x z 3 - fderiv ℝ (fun w ↦ x w 2) z I +
            fderiv ℝ (fun w ↦ x w 3) z 1) * y z 3,
        -Δ (fun w ↦ y w 2) z +
          (curvature x z + x z 2 ^ 2 + x z 3 ^ 2 + x z 0 ^ 2 + x z 1 ^ 2) * y z 2 +
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * y z 3 +
          2 * (x z 0 * fderiv ℝ (fun w ↦ y w 3) z 1 + x z 1 * fderiv ℝ (fun w ↦ y w 3) z I) +
          (x z 0 * x z 2 + x z 1 * x z 3 - fderiv ℝ (fun w ↦ x w 2) z I +
            fderiv ℝ (fun w ↦ x w 3) z 1) * y z 0 +
          (x z 1 * x z 2 - x z 0 * x z 3 + fderiv ℝ (fun w ↦ x w 2) z 1 +
            fderiv ℝ (fun w ↦ x w 3) z I) * y z 1,
        -Δ (fun w ↦ y w 3) z +
          (curvature x z + x z 2 ^ 2 + x z 3 ^ 2 + x z 0 ^ 2 + x z 1 ^ 2) * y z 3 -
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * y z 2 -
          2 * (x z 0 * fderiv ℝ (fun w ↦ y w 2) z 1 + x z 1 * fderiv ℝ (fun w ↦ y w 2) z I) -
          (x z 1 * x z 2 - x z 0 * x z 3 + fderiv ℝ (fun w ↦ x w 2) z 1 +
            fderiv ℝ (fun w ↦ x w 3) z I) * y z 0 +
          (x z 0 * x z 2 + x z 1 * x z 3 - fderiv ℝ (fun w ↦ x w 2) z I +
            fderiv ℝ (fun w ↦ x w 3) z 1) * y z 1] := by
  have hxi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ x w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hx :)
  have hyi (i : Fin 4) : ContDiffAt ℝ 2 (fun w ↦ y w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z hy :)
  have hdy (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ y w i) z :=
    (hyi i).differentiableAt (by norm_num)
  have hdd (i : Fin 4) : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ y w i)) z :=
    ((hyi i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomm (i : Fin 4) := ((hyi i).isSymmSndFDerivAt (by norm_num)).eq (1 : ℂ) I
  ext i
  fin_cases i <;>
    simp (disch := fun_prop) [curvature_apply,
      laplacian_eq_sum_fderiv_fderiv_apply orthonormalBasisOneI (hdd _), Fin.sum_univ_two,
      fderiv_fun_sub, fderiv_fun_add, fderiv_fun_mul,
      fderiv_clm_apply (hdd _) (differentiableAt_const _), hcomm] <;>
    ring

/-- **The Weitzenböck formula for `L_x* L_x` at a vortex.** Where the vortex equation holds, the
curvature is `κ = P / 2 - 1 / 8` and `∂bar_a α = 0`, so the section potential is
`3 P / 2 - 1 / 8` and the coupling coefficients are the components of `∇₁ α`
(`covariantDerivative x z 1`). With `P = p² + q² = |α|² / 4`, in complex notation
`L_x* L_x (ξ, ζ) = ((-Δ + P) ξ + K ζ, (-Δ_a + 3 P / 2 - 1 / 8) ζ + Kᵀ ξ)`, where `K` is the real
`2 × 2` matrix of multiplication by `i conj (∇₁ α)`. At the vacuum, `P = 1 / 4` and `∇α = 0`,
this is `L₀* L₀ = -Δ + 1 / 4`. -/
theorem gaugeFixedAdjoint_gaugeFixedOperator_of_equation_eq_zero
    {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hx : DifferentiableAt ℝ x z) (hy : ContDiffAt ℝ 2 y z) (hsol : equation x z = 0) :
    gaugeFixedAdjoint x (gaugeFixedOperator x y) z =
      !₂[-Δ (fun w ↦ y w 0) z + (x z 2 ^ 2 + x z 3 ^ 2) * y z 0 +
          (covariantDerivative x z 1).im * y z 2 - (covariantDerivative x z 1).re * y z 3,
        -Δ (fun w ↦ y w 1) z + (x z 2 ^ 2 + x z 3 ^ 2) * y z 1 +
          (covariantDerivative x z 1).re * y z 2 + (covariantDerivative x z 1).im * y z 3,
        -Δ (fun w ↦ y w 2) z +
          (3 * (x z 2 ^ 2 + x z 3 ^ 2) / 2 - 1 / 8 + x z 0 ^ 2 + x z 1 ^ 2) * y z 2 +
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * y z 3 +
          2 * (x z 0 * fderiv ℝ (fun w ↦ y w 3) z 1 + x z 1 * fderiv ℝ (fun w ↦ y w 3) z I) +
          (covariantDerivative x z 1).im * y z 0 + (covariantDerivative x z 1).re * y z 1,
        -Δ (fun w ↦ y w 3) z +
          (3 * (x z 2 ^ 2 + x z 3 ^ 2) / 2 - 1 / 8 + x z 0 ^ 2 + x z 1 ^ 2) * y z 3 -
          (fderiv ℝ (fun w ↦ x w 0) z 1 + fderiv ℝ (fun w ↦ x w 1) z I) * y z 2 -
          2 * (x z 0 * fderiv ℝ (fun w ↦ y w 2) z 1 + x z 1 * fderiv ℝ (fun w ↦ y w 2) z I) -
          (covariantDerivative x z 1).re * y z 0 + (covariantDerivative x z 1).im * y z 1] := by
  have h₁ := congrArg (· 1) hsol
  have h₂ := congrArg (· 2) hsol
  simp only [equation_apply_one, equation_apply_two, PiLp.zero_apply] at h₁ h₂
  have hκ := curvature_eq_of_equation_eq_zero hsol
  rw [gaugeFixedAdjoint_gaugeFixedOperator hx hy, covariantDerivative_one_eq hx]
  ext i
  fin_cases i <;> simp [curvature_apply]
  · linear_combination (-y z 2) * h₂ + y z 3 * h₁
  · linear_combination (-y z 3) * h₂ - y z 2 * h₁
  · linear_combination y z 2 * hκ - y z 0 * h₂ - y z 1 * h₁
  · linear_combination y z 3 * hκ + y z 0 * h₁ - y z 1 * h₂

end TauCeti.Vortex
