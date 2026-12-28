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
import TauCeti.Probability.Independence.FinTwo

/-!
# Checks for the Darmois–Skitovich theorem

* For independent `X ∼ N(0, 1)` and `Y ∼ N(0, 4)`, the linear forms `2 X + Y` and `2 X - Y` are
  independent. So normal variables with different variances satisfy the hypothesis of the
  theorem.
* For the same variables, `X + Y` and `X - Y` are not independent: normality of the variables does
  not suffice.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Examples.DarmoisSkitovich

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

/-- For independent `X ∼ N(0, 1)` and `Y ∼ N(0, 4)`, the forms `c X + Y` and `c X - Y` with `c ≠ 0`
are independent if and only if `c ^ 2 = 4`. -/
theorem _root_.ProbabilityTheory.IndepFun.indepFun_mul_add_mul_sub_iff_of_hasLaw_gaussianReal
    (hXY : X ⟂ᵢ[P] Y) (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 4) P) {c : ℝ} (hc : c ≠ 0) :
    ((fun ω ↦ c * X ω + Y ω) ⟂ᵢ[P] fun ω ↦ c * X ω - Y ω) ↔ c ^ 2 = 4 := by
  have := hX.hasGaussianLaw.isProbabilityMeasure
  have hind : iIndepFun (![X, Y] : Fin 2 → Ω → ℝ) P := Probability.iIndepFun_fin_two_iff.2 hXY
  have h := hind.indepFun_sum_mul_iff (a := ![c, 1]) (b := ![c, -1])
    (by simpa [Fin.forall_fin_two] using ⟨hX.aemeasurable, hY.aemeasurable⟩)
    (by simpa [Fin.forall_fin_two] using hc) (by simpa [Fin.forall_fin_two] using hc)
  simpa [Fin.forall_fin_two, Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero, ← sq,
    hX.variance_eq, hY.variance_eq, hX.hasGaussianLaw, hY.hasGaussianLaw] using h

/-- The forms `2 X + Y` and `2 X - Y` in independent `X ∼ N(0, 1)` and `Y ∼ N(0, 4)` are
independent. -/
example (hXY : X ⟂ᵢ[P] Y) (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 4) P) :
    (fun ω ↦ 2 * X ω + Y ω) ⟂ᵢ[P] fun ω ↦ 2 * X ω - Y ω :=
  (hXY.indepFun_mul_add_mul_sub_iff_of_hasLaw_gaussianReal hX hY two_ne_zero).2 (by norm_num)

/-- The forms `X + Y` and `X - Y` in independent `X ∼ N(0, 1)` and `Y ∼ N(0, 4)` are not
independent. -/
example (hXY : X ⟂ᵢ[P] Y) (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 4) P) :
    ¬ (fun ω ↦ X ω + Y ω) ⟂ᵢ[P] fun ω ↦ X ω - Y ω := by
  have h := hXY.indepFun_mul_add_mul_sub_iff_of_hasLaw_gaussianReal hX hY one_ne_zero
  norm_num at h
  exact h

end TauCeti.Examples.DarmoisSkitovich
