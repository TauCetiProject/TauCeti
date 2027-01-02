/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.NumberTheory.Height.Adelic.GeneralLinear
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.MeasureTheory.Integral.ModerateGrowth
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Determinant

/-!
# Integrals of rapidly decreasing functions on `GL_ι(𝔸_K)` against powers of the determinant

Let `K` be a number field with adeles `𝔸`, `ι` a finite type, `μ` a measure on `GL_ι(𝔸)` and `F` a
function for which `H ^ N F` is integrable for every natural number `N`, where `H` is the
dual-augmented height (`Matrix.GeneralLinearGroup.dualAugmentedHeight`). Cusp forms on suitable
domains have this property. Since the powers of `|det g|` have moderate growth, the period
`∫ F(g) |det g| ^ s dμ(g)` converges for every complex `s`, and it is an entire function of `s`.

## Main results

* `Matrix.GeneralLinearGroup.integrable_mul_ideleNorm_det_cpow`: absolute convergence for every `s`.
* `Matrix.GeneralLinearGroup.differentiable_integral_mul_ideleNorm_det_cpow`: the period is entire.

## References

* J. W. Cogdell, *Lectures on `L`-functions, converse theorems, and functoriality for `GL_n`*,
  in *Lectures on Automorphic `L`-functions*, Fields Institute Monographs 20 (2004).
-/

public section

open MeasureTheory NumberField TauCeti TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing NNReal MatrixGroups

namespace Matrix.GeneralLinearGroup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (GL ι 𝔸[K])] [BorelSpace (GL ι 𝔸[K])] {μ : Measure (GL ι 𝔸[K])}
  {F : GL ι 𝔸[K] → ℂ}

/-- If `F` times every power of the height is integrable, then `F |det| ^ s` is integrable for
every `s`. -/
theorem integrable_mul_ideleNorm_det_cpow
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) (s : ℂ) :
    Integrable (fun g ↦ F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s) μ := by
  have h : HasModerateGrowth (dualAugmentedHeight : GL ι 𝔸[K] → ℝ)
      fun g ↦ (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s :=
    (hasModerateGrowth_ideleNorm_det_rpow s.re).of_norm_le fun g ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (coe_ideleNorm_pos _)]
      exact Real.le_norm_self _
  simpa only [smul_eq_mul] using
    h.integrable_smul (continuous_ideleNorm_det_cpow s).aestronglyMeasurable hF

/-- If `F` times every power of the height is integrable, then `∫ F |det| ^ s dμ` is an entire
function of `s`. -/
theorem differentiable_integral_mul_ideleNorm_det_cpow
    (hF : ∀ N : ℕ, Integrable (fun g ↦ dualAugmentedHeight g ^ N • F g) μ) :
    Differentiable ℂ fun s : ℂ ↦ ∫ g, F g * (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s ∂μ := by
  have h (σ : ℝ) : Integrable
      (fun g ↦ F g * ((((ideleNorm (det g) : ℝ≥0) : ℝ) ^ σ : ℝ) : ℂ)) μ := by
    simpa only [Complex.ofReal_cpow (NNReal.coe_nonneg _)] using
      integrable_mul_ideleNorm_det_cpow hF σ
  exact (integrable_and_differentiable_integral_mul_cpow (fun g ↦ coe_ideleNorm_pos (det g))
    (.of_forall h) (.of_forall h)).2

end Matrix.GeneralLinearGroup
