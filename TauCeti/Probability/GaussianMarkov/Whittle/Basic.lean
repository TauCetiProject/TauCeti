/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Whittle's equation in spectral form

Whittle's equation `(κ² - Δ)^{α/2} x = W` on `ℝ^d`, with `W` Gaussian white noise and
`α = ν + d/2`, links the Matérn fields to Gaussian Markov random fields. The operator
`(κ² - Δ)^{α/2}` is the Fourier multiplier `(κ² + ‖k‖²)^{α/2}` and the spectral measure of white
noise is `(2π)^{-d}` times Lebesgue measure, so a stationary field with spectral measure `F`
solves the equation when `(κ² + ‖k‖²)^α F = (2π)^{-d} dk`. This file states that spectral form
and solves it: for `κ ≠ 0`, the only solution is the measure with the Whittle density
`(2π)^{-d} (κ² + ‖k‖²)^{-α}`.

## Main definitions

* `TauCeti.Probability.whittleDensity d ν κ`: the spectral density
  `k ↦ (2π)^{-d} (κ² + ‖k‖²)^{-(ν + d/2)}` on `ℝ^d`.
* `TauCeti.Probability.IsWhittleSpectral d ν κ F`: the measure `F` solves Whittle's equation in
  spectral form.

## Main results

* `TauCeti.Probability.isWhittleSpectral_iff`: for `κ ≠ 0`, a measure solves Whittle's equation
  in spectral form if and only if it is the measure with density `whittleDensity d ν κ`.
* `TauCeti.Probability.IsWhittleSpectral.unique`: for `κ ≠ 0`, the solution is unique.

For a unit vector `e`, the exponentials `x ↦ exp (κ ⟪e, x⟫)` solve the integer-order equation
`(κ² - Δ) u = 0` (`TauCeti.helmholtz_exp_inner`), so for a positive integer `α/2` adding them to a
stationary solution gives nonstationary solutions.

## References

* F. Lindgren, H. Rue and J. Lindström, *An explicit link between Gaussian fields and Gaussian
  Markov random fields: the stochastic partial differential equation approach*, J. R. Stat. Soc.
  Ser. B 73 (2011), 423–498, equations (2)–(4), pp. 426–427.
* J.-P. Chilès and P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd ed., Wiley,
  2012, p. 91 and p. 213.

Adapted from `MSSS/Lattice/SPDE.lean` of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {d : ℕ} {ν κ : ℝ}

/-- The **Whittle spectral density** `(2π)^{-d} (κ² + ‖k‖²)^{-(ν + d/2)}` on `ℝ^d`. -/
def whittleDensity (d : ℕ) (ν κ : ℝ) (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ)) * (κ ^ 2 + ‖k‖ ^ 2) ^ (-(ν + d / 2))

/-- The defining formula of the Whittle density. -/
theorem whittleDensity_def (d : ℕ) (ν κ : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    whittleDensity d ν κ k = (2 * Real.pi) ^ (-(d : ℝ)) * (κ ^ 2 + ‖k‖ ^ 2) ^ (-(ν + d / 2)) :=
  (rfl)

/-- The Whittle density depends on `κ` only through `κ²`. -/
@[simp]
theorem whittleDensity_neg_kappa (d : ℕ) (ν κ : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    whittleDensity d ν (-κ) k = whittleDensity d ν κ k := by
  rw [whittleDensity_def, whittleDensity_def, neg_sq]

/-- The value of the Whittle density at the origin. -/
@[simp]
theorem whittleDensity_zero (d : ℕ) (ν κ : ℝ) :
    whittleDensity d ν κ 0 = (2 * Real.pi) ^ (-(d : ℝ)) * (κ ^ 2) ^ (-(ν + d / 2)) := by
  rw [whittleDensity_def, norm_zero, zero_pow two_ne_zero, add_zero]

/-- The Whittle density is nonnegative, for all parameters. -/
theorem whittleDensity_nonneg (d : ℕ) (ν κ : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    0 ≤ whittleDensity d ν κ k := by
  rw [whittleDensity_def]
  positivity

/-- The Whittle density is positive when `κ ≠ 0`. -/
theorem whittleDensity_pos (d : ℕ) (ν : ℝ) (hκ : κ ≠ 0) (k : EuclideanSpace ℝ (Fin d)) :
    0 < whittleDensity d ν κ k := by
  rw [whittleDensity_def]
  positivity

/-- The Whittle density is measurable, for all parameters. -/
@[fun_prop]
theorem measurable_whittleDensity (d : ℕ) (ν κ : ℝ) : Measurable (whittleDensity d ν κ) := by
  unfold whittleDensity
  fun_prop

/-- A measure `F` on `ℝ^d` **solves Whittle's equation in spectral form**:
`(κ² + ‖k‖²)^{ν + d/2} F = (2π)^{-d} dk`. -/
def IsWhittleSpectral (d : ℕ) (ν κ : ℝ) (F : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  F.withDensity (fun k ↦ ENNReal.ofReal ((κ ^ 2 + ‖k‖ ^ 2) ^ (ν + d / 2))) =
    ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) • volume

/-- The defining equation of `IsWhittleSpectral`. -/
theorem isWhittleSpectral_def (d : ℕ) (ν κ : ℝ) (F : Measure (EuclideanSpace ℝ (Fin d))) :
    IsWhittleSpectral d ν κ F ↔
      F.withDensity (fun k ↦ ENNReal.ofReal ((κ ^ 2 + ‖k‖ ^ 2) ^ (ν + d / 2))) =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) • volume :=
  Iff.rfl

/-- **For `κ ≠ 0`, the spectral equation has a unique solution**: a measure solves Whittle's
equation in spectral form if and only if it has the density `whittleDensity d ν κ`. -/
theorem isWhittleSpectral_iff (hκ : κ ≠ 0) (F : Measure (EuclideanSpace ℝ (Fin d))) :
    IsWhittleSpectral d ν κ F ↔
      F = volume.withDensity fun k ↦ ENNReal.ofReal (whittleDensity d ν κ k) := by
  have hpos (k : EuclideanSpace ℝ (Fin d)) : 0 < (κ ^ 2 + ‖k‖ ^ 2) ^ (ν + d / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hm : Measurable fun k : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((κ ^ 2 + ‖k‖ ^ 2) ^ (ν + d / 2)) := by fun_prop
  have h0 (k : EuclideanSpace ℝ (Fin d)) :
      ENNReal.ofReal ((κ ^ 2 + ‖k‖ ^ 2) ^ (ν + d / 2)) ≠ 0 := (ENNReal.ofReal_pos.2 (hpos k)).ne'
  have hw : (fun k ↦ ENNReal.ofReal (whittleDensity d ν κ k)) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) •
        fun k : EuclideanSpace ℝ (Fin d) ↦
          (ENNReal.ofReal ((κ ^ 2 + ‖k‖ ^ 2) ^ (ν + d / 2)))⁻¹ := by
    funext k
    rw [Pi.smul_apply, smul_eq_mul, whittleDensity_def, ENNReal.ofReal_mul (by positivity),
      Real.rpow_neg (add_nonneg (sq_nonneg κ) (sq_nonneg ‖k‖)),
      ENNReal.ofReal_inv_of_pos (hpos k)]
  rw [isWhittleSpectral_def, withDensity_eq_iff_eq_withDensity_inv hm.aemeasurable
    hm.aemeasurable (.of_forall h0) (.of_forall fun _ ↦ ENNReal.ofReal_ne_top),
    withDensity_smul_measure, hw,
    withDensity_smul _ (by fun_prop)]

/-- For `κ ≠ 0`, Whittle's equation in spectral form has at most one solution. -/
theorem IsWhittleSpectral.unique (hκ : κ ≠ 0) {F G : Measure (EuclideanSpace ℝ (Fin d))}
    (hF : IsWhittleSpectral d ν κ F) (hG : IsWhittleSpectral d ν κ G) : F = G := by
  rw [(isWhittleSpectral_iff hκ F).1 hF, (isWhittleSpectral_iff hκ G).1 hG]

/-- If a finite scalar multiple of `F` solves Whittle's equation, then `F` is the Whittle
measure scaled by the reciprocal scalar. The equation forces the scalar to be nonzero. -/
theorem IsWhittleSpectral.eq_inv_smul (hκ : κ ≠ 0) {c : ℝ≥0∞} (hc : c ≠ ∞)
    {F : Measure (EuclideanSpace ℝ (Fin d))} (hF : IsWhittleSpectral d ν κ (c • F)) :
    F = c⁻¹ • volume.withDensity (fun k ↦ ENNReal.ofReal (whittleDensity d ν κ k)) := by
  have heq := (isWhittleSpectral_iff hκ _).1 hF
  have hc₀ : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at heq
    obtain ⟨k, hk⟩ := (withDensity_eq_zero (by fun_prop) heq.symm).exists
    exact (ENNReal.ofReal_pos.2 (whittleDensity_pos d ν hκ k)).ne' hk
  rw [← heq, smul_smul, ENNReal.inv_mul_cancel hc₀ hc, one_smul]

end TauCeti.Probability
