/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.Distributions.Gaussian.Stein.Wasserstein
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Cauchy
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Real
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PositivePart
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Checks for the Wasserstein bound through the Stein class

Let `γ = gaussianReal 0 1`. The bound
`W₁(μ, γ) ≤ ⨆ f ∈ steinClass, |∫ (f′(x) - x f(x)) dμ(x)|` of
`TauCeti.Probability.wassersteinEDist_le_iSup_steinClass` is tested on three laws.

* The unit mass at `0`: `W₁(δ₀, γ) = E|Z| = √(2/π)`, and the Stein operator integrates to `f′(0)`,
  which is at most `√(2/π)` on the Stein class. So the bound holds with equality, and both sides
  are `√(2/π)`.
* The Rademacher law, with masses `1/2` at `±1`: its `W₁` distance from `γ` is
  `E | |Z| - 1 | = 4Φ(1) + 4φ(1) - 2φ(0) - 3`, numerically `0.53538`, where `Φ` and `φ` are the
  distribution function and the density of `γ`.
* A Cauchy law of positive scale has no finite first moment, so the supremum over the Stein class
  is infinite, and so is its `W₁` distance from `γ`.
-/

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal

public section

namespace TauCeti.Examples.SteinWasserstein

/-- **The unit mass at `0`: the bound through the Stein class is an equality.** Both sides are
`E|Z| = √(2/π)`: the Stein operator integrates to `f′(0)` against the unit mass, and
`|f′(0)| ≤ √(2/π)` on the Stein class. -/
example :
    wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (gaussianReal 0 1) = ENNReal.ofReal √(2 / π) ∧
      ⨆ f ∈ steinClass, ‖∫ x, (deriv f x - x * f x) ∂Measure.dirac (0 : ℝ)‖ₑ =
        ENNReal.ofReal √(2 / π) := by
  have hW : wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (gaussianReal 0 1) =
      ENNReal.ofReal √(2 / π) := by
    simpa using wassersteinEDist_dirac_gaussianReal 0 1
  refine ⟨hW, le_antisymm (iSup₂_le fun f hf => ?_) (hW ▸ wassersteinEDist_le_iSup_steinClass _)⟩
  rw [integral_dirac, zero_mul, sub_zero, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal ((mem_steinClass.1 hf).2.2.1 0)

/-- **The Rademacher law.** Its `W₁` distance from `γ` is
`E | |Z| - 1 | = 4Φ(1) + 4φ(1) - 2φ(0) - 3`. The optimal plan sends each half-line to the atom of
the same sign. -/
example :
    wassersteinEDist 1 rademacherMeasure (gaussianReal 0 1) =
      ENNReal.ofReal (4 * cdf (gaussianReal 0 1) 1 + 4 * gaussianPDFReal 0 1 1 -
        2 * gaussianPDFReal 0 1 0 - 3) := by
  rw [wassersteinEDist_rademacherMeasure_gaussianReal]
  congr 1
  have hi : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  -- `E (-Z - 1)⁺ = E (Z - 1)⁺` by symmetry, and `E|Z| = √(2/π) = 2 φ(0)`
  have hneg : ∫ x, max (-x - 1) 0 ∂gaussianReal 0 1 = ∫ x, max (x - 1) 0 ∂gaussianReal 0 1 :=
    integral_neg_eq_self (fun x => max (x - 1) 0) _
  have habs : ∫ x, |x| ∂gaussianReal 0 1 = 2 * gaussianPDFReal 0 1 0 := by
    have harg : (2 : ℝ) / π = 2 ^ 2 / (2 * π) := by field_simp
    rw [integral_abs_gaussianReal, NNReal.coe_one, mul_one, harg,
      Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two, gaussianPDFReal_def]
    simp [div_eq_mul_inv]
  have h₁ : Integrable (fun x : ℝ => 1 - |x|) (gaussianReal 0 1) :=
    (integrable_const 1).sub hi.abs
  have h₂ : Integrable (fun x : ℝ => 2 * max (x - 1) 0) (gaussianReal 0 1) :=
    (hi.sub (integrable_const 1)).pos_part.const_mul 2
  have h₃ : Integrable (fun x : ℝ => 2 * max (-x - 1) 0) (gaussianReal 0 1) :=
    (hi.neg.sub (integrable_const 1)).pos_part.const_mul 2
  -- `| |x| - 1 | = 1 - |x| + 2 (x - 1)⁺ + 2 (-x - 1)⁺`, on each interval cut out by `-1`, `0`, `1`
  have hpoint (x : ℝ) : |(|x| - 1)| = 1 - |x| + 2 * max (x - 1) 0 + 2 * max (-x - 1) 0 := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_right (by linarith : -x - 1 ≤ 0)]
      rcases le_total 1 x with h1 | h1
      · rw [abs_of_nonneg (by linarith : 0 ≤ x - 1), max_eq_left (by linarith : 0 ≤ x - 1)]
        ring
      · rw [abs_of_nonpos (by linarith : x - 1 ≤ 0), max_eq_right (by linarith : x - 1 ≤ 0)]
        ring
    · rw [abs_of_nonpos hx, max_eq_right (by linarith : x - 1 ≤ 0)]
      rcases le_total 1 (-x) with h1 | h1
      · rw [abs_of_nonneg (by linarith : 0 ≤ -x - 1), max_eq_left (by linarith : 0 ≤ -x - 1)]
        ring
      · rw [abs_of_nonpos (by linarith : -x - 1 ≤ 0), max_eq_right (by linarith : -x - 1 ≤ 0)]
        ring
  simp_rw [hpoint]
  rw [integral_add (f := fun x => 1 - |x| + 2 * max (x - 1) 0) (h₁.add h₂) h₃,
    integral_add h₁ h₂, integral_sub (integrable_const 1) hi.abs, integral_const_mul,
    integral_const_mul, hneg, integral_max_sub_gaussianReal, habs,
    Measure.measureReal_Ioi_eq_one_sub_cdf, integral_const, probReal_univ, smul_eq_mul]
  ring

/-- **A Cauchy law of positive scale.** It has no finite first moment, so its `W₁` distance from
`γ` and the supremum of the Stein operator over the Stein class are both infinite. -/
example (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0) :
    wassersteinEDist 1 (cauchyMeasure m s) (gaussianReal 0 1) = ∞ ∧
      ⨆ f ∈ steinClass, ‖∫ x, (deriv f x - x * f x) ∂cauchyMeasure m s‖ₑ = ∞ :=
  ⟨wassersteinEDist_cauchyMeasure_gaussianReal le_rfl m hs 0 1,
    iSup_steinClass_eq_top_of_not_hasFiniteMoment (by simpa using hs)⟩

end TauCeti.Examples.SteinWasserstein
