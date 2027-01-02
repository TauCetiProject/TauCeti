/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.DarmoisSkitovich
import TauCeti.Probability.Distributions.Gaussian.KacBernstein
import TauCeti.Probability.Distributions.Rademacher.Gaussian
import TauCeti.Probability.Independence.FinTwo

/-!
# Checks for the Darmois–Skitovich and Kac–Bernstein theorems

* For independent `X ∼ N(0, 1)` and `Y ∼ N(0, 4)`, the linear forms `2 X + Y` and `2 X - Y` are
  independent. So normal variables with different variances satisfy the hypothesis of the
  theorem.
* The coefficients must be nonzero. The linear forms with coefficients `(1, 0)` and `(0, 1)` are the
  two variables, which are independent without being normal.
* For independent normal `X` and `Y`, the forms `X + Y` and `X - Y` are independent exactly when the
  variances are equal. So they are not for `X ∼ N(0, 1)` and `Y ∼ N(0, 4)`, nor for the point mass
  `X = 1` and `Y ∼ N(0, 1)`: normality of the variables does not suffice.
* The variables must be independent. If `X = Y` is a fair random sign, then `X + Y` and `X - Y = 0`
  are independent, and `X` is not normal.

The first is deduced from the characterization of independent linear forms, and the third from its
special case, the Kac–Bernstein theorem.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.DarmoisSkitovich

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

/-- The forms `2 X + Y` and `2 X - Y` in independent `X ∼ N(0, 1)` and `Y ∼ N(0, 4)` are
independent. -/
example (hXY : X ⟂ᵢ[P] Y) (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 4) P) :
    (fun ω ↦ 2 * X ω + Y ω) ⟂ᵢ[P] fun ω ↦ 2 * X ω - Y ω := by
  have := hX.hasGaussianLaw.isProbabilityMeasure
  have hind : iIndepFun (![X, Y] : Fin 2 → Ω → ℝ) P := Probability.iIndepFun_fin_two_iff.2 hXY
  have h := hind.indepFun_sum_mul_iff (a := ![2, 1]) (b := ![2, -1])
    (by simpa [Fin.forall_fin_two] using ⟨hX.aemeasurable, hY.aemeasurable⟩)
    (by simp [Fin.forall_fin_two]) (by simp [Fin.forall_fin_two])
  norm_num [Fin.forall_fin_two, Fin.sum_univ_two, ← sub_eq_add_neg, hX.variance_eq,
    hY.variance_eq, hX.hasGaussianLaw, hY.hasGaussianLaw] at h
  exact h

/-- The linear forms with coefficients `(1, 0)` and `(0, 1)` in two independent variables are
independent, whatever the laws. Two independent fair random signs are not normal, so the
Darmois–Skitovich theorem needs the coefficients to be nonzero. -/
example {Z : Fin 2 → Ω → ℝ} (hZ : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) rademacherMeasure P) :
    ((fun ω ↦ ∑ i, (![1, 0] : Fin 2 → ℝ) i * Z i ω) ⟂ᵢ[P]
        fun ω ↦ ∑ i, (![0, 1] : Fin 2 → ℝ) i * Z i ω) ∧
      ∀ i, ¬ HasGaussianLaw (Z i) P :=
  ⟨by simpa [Fin.sum_univ_two] using hZ.indepFun zero_ne_one,
    fun i h ↦ not_isGaussian_rademacherMeasure ((hlaw i).map_eq ▸ h.isGaussian_map)⟩

/-- The sum and the difference of independent normal variables are independent exactly when the
variances are equal. -/
theorem indepFun_add_sub_iff_of_hasLaw_gaussianReal {m n : ℝ} {v w : ℝ≥0} (hXY : X ⟂ᵢ[P] Y)
    (hX : HasLaw X (gaussianReal m v) P) (hY : HasLaw Y (gaussianReal n w) P) :
    ((fun ω ↦ X ω + Y ω) ⟂ᵢ[P] fun ω ↦ X ω - Y ω) ↔ v = w := by
  have := hX.isProbabilityMeasure
  rw [hXY.indepFun_add_sub_iff hX.aemeasurable hY.aemeasurable, hX.variance_eq, hY.variance_eq]
  simp [hX.hasGaussianLaw, hY.hasGaussianLaw]

/-- The forms `X + Y` and `X - Y` in independent `X ∼ N(0, 1)` and `Y ∼ N(0, 4)` are not
independent. -/
example (hXY : X ⟂ᵢ[P] Y) (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 4) P) :
    ¬ (fun ω ↦ X ω + Y ω) ⟂ᵢ[P] fun ω ↦ X ω - Y ω := by
  rw [indepFun_add_sub_iff_of_hasLaw_gaussianReal hXY hX hY]
  norm_num

/-- The forms `1 + Y` and `1 - Y` in `Y ∼ N(0, 1)` are not independent, although a point mass counts
as normal: its variance is `0`, and that of `Y` is `1`. -/
example (hY : HasLaw Y (gaussianReal 0 1) P) : ¬ (fun ω ↦ 1 + Y ω) ⟂ᵢ[P] fun ω ↦ 1 - Y ω := by
  have := hY.isProbabilityMeasure
  have hX : HasLaw (fun _ : Ω ↦ (1 : ℝ)) (gaussianReal 1 0) P := by
    rw [gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq .rfl
  rw [indepFun_add_sub_iff_of_hasLaw_gaussianReal (indepFun_const_left 1 Y) hX hY]
  exact zero_ne_one

/-- For a fair random sign `X`, the sum `X + X` and the difference `X - X` are independent, and `X`
is not normal. So the Kac–Bernstein theorem needs the two variables to be independent. -/
example (hX : HasLaw X rademacherMeasure P) :
    ((fun ω ↦ X ω + X ω) ⟂ᵢ[P] fun ω ↦ X ω - X ω) ∧ ¬ HasGaussianLaw X P := by
  have := hX.isProbabilityMeasure
  refine ⟨?_, fun h ↦ not_isGaussian_rademacherMeasure (hX.map_eq ▸ h.isGaussian_map)⟩
  simpa using indepFun_const_right (fun ω ↦ X ω + X ω) (0 : ℝ)

end TauCeti.Examples.DarmoisSkitovich
