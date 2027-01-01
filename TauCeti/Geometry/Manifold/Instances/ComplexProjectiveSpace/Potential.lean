/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
import TauCeti.Analysis.InnerProductSpace.FubiniStudy.LeviForm
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.FubiniStudy

/-!
# The potential of the Fubini–Study form in an affine chart

Let `ω_FS` be the Fubini–Study form of `CPⁿ`, normalized to have area `1` on a projective line. In
the affine chart `X_k ≠ 0`, the point with affine coordinates `z` has the homogeneous coordinate
vector `a(z)` (`TauCeti.ComplexProjectiveSpace.affineVector`), whose entry of index `k` is `1`, so
that `‖a(z)‖² = 1 + ∑ |z_l|²`. The function `log ‖a(z)‖²` is a potential of `2π ω_FS` in this chart.

## Main results

* `TauCeti.ComplexProjectiveSpace.contDiff_log_norm_sq_affineVector`: the potential is smooth.
* `TauCeti.ComplexProjectiveSpace.ddbarForm_log_norm_sq_affineVector`: in an affine chart,
  `2π ω_FS = i∂∂bar log (1 + ∑ |z_l|²)`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 3.1.
-/

public section

open Complex
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- The function `log ‖a(z)‖²`, for the homogeneous coordinate vector `a(z)` of the point with
affine coordinates `z`, is smooth. -/
theorem contDiff_log_norm_sq_affineVector {m : ℕ∞ω} (k : Fin (n + 1)) :
    ContDiff ℝ m fun y : Fin n → ℂ ↦ Real.log (‖affineVector k y‖ ^ 2) :=
  ((contDiff_norm_sq ℂ).comp (contDiff_affineVector k)).log
    fun y ↦ by simpa using affineVector_ne_zero k y

/-- **The potential of the Fubini–Study form in an affine chart.** For the homogeneous coordinate
vector `a(z)` of the point with affine coordinates `z`, the form `i∂∂bar log ‖a(z)‖²`, that is
`i∂∂bar log (1 + ∑ |z_l|²)` (`norm_affineVector_sq`), is `2π ω_FS` in the affine chart. -/
theorem ddbarForm_log_norm_sq_affineVector (k : Fin (n + 1)) (z v w : Fin n → ℂ) :
    ddbarForm (Fin n → ℂ) (fun y ↦ Real.log (‖affineVector k y‖ ^ 2)) z ![v, w] =
      2 * Real.pi * (fubiniStudyForm n).eval₂ (affineParam k z)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (affineParam k) z v)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (affineParam k) z w) := by
  have h0 := affineVector_ne_zero k z
  have hlog : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℂ (Fin (n + 1)) ↦ Real.log (‖y‖ ^ 2))
      (affineVector k z) :=
    (contDiff_norm_sq ℂ).contDiffAt.log (by simpa using h0)
  -- The Levi form of `log ‖a(z)‖²` is `π` times the Hermitian form of `ω_FS`.
  have hlevi := leviForm_comp_apply hlog (contDiff_affineVector (𝕜 := ℂ) (n := n) k).contDiffAt v w
  rw [fderiv_affineVector, leviForm_log_norm_sq_apply h0, Function.comp_def] at hlevi
  rw [ddbarForm_apply_of_contMDiffAt (contDiff_log_norm_sq_affineVector k).contDiffAt.contMDiffAt,
    manifoldLeviForm_eq_leviForm, eval₂_fubiniStudyForm_mfderiv_affineParam]
  -- `hlevi` is stated for vectors of `Fin n → ℂ`, and the goal for tangent vectors of that space at
  -- `z`, which are the same by definition, so `hlevi` is applied by congruence.
  refine (congrArg (fun a : ℂ ↦ 2 * a.im) hlevi).trans ?_
  simp only [im_ofReal_mul]
  ring

end TauCeti.ComplexProjectiveSpace
