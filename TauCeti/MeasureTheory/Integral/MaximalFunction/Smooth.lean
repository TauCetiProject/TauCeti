/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The smooth maximal function

Given a profile `φ : E → ℝ` on a real normed space `E` of dimension `n = Module.finrank ℝ E`
equipped with a measure `μ`, the **smooth maximal function** of `f : E → F` is

`M_φ f(x) = ⨆ t > 0, ‖∫ y, (t⁻ⁿ φ(t⁻¹ • (x - y))) • f y ∂μ‖ₑ`.

In Grafakos (*Modern Fourier Analysis*, §6.4) and Stein (*Harmonic Analysis*, Ch. III), this
maximal operator characterizes the real Hardy space `H¹(ℝⁿ)` when `φ` is a Schwartz function with
nonzero integral, and appears in the Coifman–Lions–Meyer–Semmes div–curl and Jacobian estimates.

## Main declarations

* `TauCeti.MaximalFunction.smoothMaximalFunction`: the smooth maximal function `M_φ f`.
* `TauCeti.MaximalFunction.smoothMaximalFunction_def`: unfolding lemma.
* `TauCeti.MaximalFunction.enorm_integral_dilate_le_smoothMaximalFunction`: introduction rule
  at any scale `t > 0`.
* `TauCeti.MaximalFunction.smoothMaximalFunction_le`: elimination rule.
* `TauCeti.MaximalFunction.smoothMaximalFunction_zero`,
  `TauCeti.MaximalFunction.smoothMaximalFunction_const_smul`,
  `TauCeti.MaximalFunction.smoothMaximalFunction_congr_ae`: basic algebraic and
  a.e.-congruence properties.

## References

* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250 (2014), §6.4.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*,
  Princeton University Press (1993), Ch. III.
-/

public section

namespace TauCeti.MaximalFunction

open _root_.MeasureTheory Module
open scoped ENNReal

section SmoothMaximalFunction

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The smooth maximal function of `f : E → F` with respect to a profile `φ : E → ℝ` and
measure `μ`: the supremum over scales `t > 0` of the extended norm of the dilated convolution
`∫ y, (t⁻ⁿ φ(t⁻¹ • (x - y))) • f y ∂μ`, where `n = Module.finrank ℝ E`. -/
noncomputable def smoothMaximalFunction (μ : Measure E) (φ : E → ℝ) (f : E → F) (x : E) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t),
    ‖∫ y, (t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • f y ∂μ‖ₑ

/-- Unfolding lemma for `TauCeti.MaximalFunction.smoothMaximalFunction`. -/
theorem smoothMaximalFunction_def (μ : Measure E) (φ : E → ℝ) (f : E → F) (x : E) :
    smoothMaximalFunction μ φ f x =
      ⨆ (t : ℝ) (_ : 0 < t),
        ‖∫ y, (t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • f y ∂μ‖ₑ :=
  (rfl)

/-- At every positive scale `t`, the dilated convolution is bounded by the smooth maximal
function. -/
theorem enorm_integral_dilate_le_smoothMaximalFunction (μ : Measure E) (φ : E → ℝ) (f : E → F)
    (x : E) {t : ℝ} (ht : 0 < t) :
    ‖∫ y, (t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • f y ∂μ‖ₑ ≤
      smoothMaximalFunction μ φ f x :=
  le_iSup₂_of_le t ht le_rfl

/-- To bound `smoothMaximalFunction μ φ f x` by `a`, it suffices to bound the dilated
convolution at every scale `t > 0`. -/
theorem smoothMaximalFunction_le {μ : Measure E} {φ : E → ℝ} {f : E → F} {x : E} {a : ℝ≥0∞}
    (h : ∀ t > 0, ‖∫ y, (t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • f y ∂μ‖ₑ ≤ a) :
    smoothMaximalFunction μ φ f x ≤ a :=
  iSup₂_le h

/-- The smooth maximal function of the zero map is zero. -/
@[simp]
theorem smoothMaximalFunction_zero (μ : Measure E) (φ : E → ℝ) (x : E) :
    smoothMaximalFunction μ φ (0 : E → F) x = 0 := by
  simp [smoothMaximalFunction]

/-- Scalar multiplication pulls out of the smooth maximal function as `‖c‖ₑ`. -/
theorem smoothMaximalFunction_const_smul (μ : Measure E) (φ : E → ℝ) (c : ℝ) (f : E → F)
    (x : E) :
    smoothMaximalFunction μ φ (fun y => c • f y) x =
      ‖c‖ₑ * smoothMaximalFunction μ φ f x := by
  simp only [smoothMaximalFunction, ENNReal.mul_iSup]
  congr 1 with t
  congr 1 with _
  have hsmul :
      (fun y => (t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • (c • f y)) =
        fun y => c • ((t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • f y) := by
    ext y
    rw [smul_comm]
  rw [hsmul, integral_smul, eNorm_smul]

/-- Almost everywhere equal functions have the same smooth maximal function. -/
theorem smoothMaximalFunction_congr_ae {μ : Measure E} {φ : E → ℝ} {f g : E → F}
    (h : f =ᵐ[μ] g) (x : E) :
    smoothMaximalFunction μ φ f x = smoothMaximalFunction μ φ g x := by
  simp only [smoothMaximalFunction]
  congr 1 with t
  congr 1 with _
  congr 1
  exact integral_congr_ae (h.mono fun y hy => by dsimp only; rw [hy])

end SmoothMaximalFunction

end TauCeti.MaximalFunction
