/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.Div
import TauCeti.Analysis.Matrix.ContinuousBilinearForm

/-!
# Mixed derivatives of logarithms of bilinear pairings

A kernel of the form `K(x, y) = B(f x, g y)` can be differentiated once in each variable
using only first derivatives of the two maps. The formula for the mixed derivative of
`log K` recovers the projective metric from a covariance kernel on the diagonal.
The symmetric matrix version `Matrix.IsSymm.fderiv_fderiv_log_dotProduct_mulVec` writes
this derivative in terms of the component functions in arbitrary directions.
-/

public section

open Real TauCeti

namespace ContinuousLinearMap

variable {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The mixed derivative of the logarithm of a nonzero bilinear pairing, first in the
second argument along `v`, then in the first along `u`. -/
theorem fderiv_fderiv_log_apply (B : V →L[ℝ] W →L[ℝ] ℝ)
    {f : E → V} {g : F → W} {x : E} {y : F}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g y)
    (h : B (f x) (g y) ≠ 0) (u : E) (v : F) :
    fderiv ℝ (fun s ↦ fderiv ℝ (fun t ↦ log (B (f s) (g t))) y v) x u =
      (B (f x) (g y) * B (fderiv ℝ f x u) (fderiv ℝ g y v) -
        B (fderiv ℝ f x u) (g y) * B (f x) (fderiv ℝ g y v)) / B (f x) (g y) ^ 2 := by
  have inner (s : E) :
      fderiv ℝ (fun t ↦ log (B (f s) (g t))) y v =
        B (f s) (fderiv ℝ g y v) / B (f s) (g y) := by
    have hd := (B (f s)).hasFDerivAt.comp y hg.hasFDerivAt
    simp only [Function.comp_def] at hd
    rw [fderiv_log_comp_of_continuousAt hd.continuousAt, hd.fderiv, smul_apply, comp_apply,
      smul_eq_mul, div_eq_inv_mul]
  have outer (w : W) := (B.flip w).hasFDerivAt.comp x hf.hasFDerivAt
  simp_rw [inner]
  have hd := ((outer (fderiv ℝ g y v)).fun_div (outer (g y)) h).fderiv
  simp only [Function.comp_apply, flip_apply] at hd
  rw [hd]
  simp only [smul_apply, sub_apply, comp_apply, flip_apply, smul_eq_mul]
  field_simp

end ContinuousLinearMap

namespace Matrix

variable {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}

/-- The diagonal mixed derivative of a log kernel in arbitrary directions, expressed
in terms of the first derivatives of its component functions. -/
theorem IsSymm.fderiv_fderiv_log_dotProduct_mulVec (hS : S.IsSymm)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ι → E → ℝ} {t : E}
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) t) (hq : (φ · t) ⬝ᵥ S *ᵥ (φ · t) ≠ 0) (u v : E) :
    fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ log ((φ · x) ⬝ᵥ S *ᵥ (φ · y))) t v) t u =
      (((φ · t) ⬝ᵥ S *ᵥ (φ · t)) *
        ((fun i ↦ fderiv ℝ (φ i) t u) ⬝ᵥ S *ᵥ (fun i ↦ fderiv ℝ (φ i) t v)) -
        ((φ · t) ⬝ᵥ S *ᵥ (fun i ↦ fderiv ℝ (φ i) t u)) *
          ((φ · t) ⬝ᵥ S *ᵥ (fun i ↦ fderiv ℝ (φ i) t v))) /
        ((φ · t) ⬝ᵥ S *ᵥ (φ · t)) ^ 2 := by
  classical
  have hd := differentiableAt_pi.mpr hφ
  have h := S.toContinuousLinearMap₂'.fderiv_fderiv_log_apply hd hd
    (by simpa only [toContinuousLinearMap₂'_apply] using hq) u v
  have hv (w : E) : fderiv ℝ (fun x i ↦ φ i x) t w = fun i ↦ fderiv ℝ (φ i) t w := by
    ext i
    rw [fderiv_pi hφ, ContinuousLinearMap.pi_apply]
  simp only [toContinuousLinearMap₂'_apply, hv] at h
  rw [h, hS.dotProduct_mulVec_comm (x := fun i ↦ fderiv ℝ (φ i) t u) (y := (φ · t))]

end Matrix
