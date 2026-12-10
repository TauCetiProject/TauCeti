/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Uniform.Sphere.Norm

/-!
# The mean absolute value of a linear observable on the unit sphere

Let `E` be a real inner product space of finite dimension `d` and let `σ` be the uniform law on
its unit sphere. For every `v : E`,

`∫ |⟪v, u⟫| dσ(u) = m_d ‖v‖`, where `m_d = Γ(d / 2) / (√π Γ((d + 1) / 2))`

(`TauCeti.Probability.sphereAbsMean`). Thus `m_d` is the average of `|⟪e, u⟫|` over the sphere
for a unit vector `e`. The values are `m_1 = 1`, `m_2 = 2 / π` and `m_3 = 1 / 2`. In dimension
zero the sphere is empty, `σ = 0`, and `m_0 = 0` since `Γ(0) = 0` in Mathlib.

The proof uses the polar factorization of the standard Gaussian law
(`TauCeti.Probability.integral_uniformSphereMeasure_of_posHomog`): the spherical average of the
positively homogeneous function `|⟪v, ·⟫|` is its Gaussian mean `√(2 / π) ‖v‖` divided by the
chi mean `√2 Γ((d + 1) / 2) / Γ(d / 2)`.

## Main definitions

* `TauCeti.Probability.sphereAbsMean n`: the constant `Γ(n / 2) / (√π Γ((n + 1) / 2))`.

## Main statements

* `TauCeti.Probability.integral_abs_inner_uniformSphereMeasure`:
  `∫ |⟪v, u⟫| dσ(u) = sphereAbsMean d * ‖v‖`.

-/

public section

noncomputable section

open MeasureTheory Metric Module Real
open scoped RealInnerProductSpace

namespace TauCeti.Probability

/-- The constant `m_n = Γ(n / 2) / (√π Γ((n + 1) / 2))`. It is the average of `|⟪e, u⟫|` over the
unit sphere of an `n`-dimensional real inner product space, for a unit vector `e`
(`TauCeti.Probability.integral_abs_inner_uniformSphereMeasure`). Since `Γ(0) = 0` in Mathlib,
`m_0 = 0`. -/
def sphereAbsMean (n : ℕ) : ℝ :=
  Gamma (n / 2) / (√π * Gamma ((n + 1) / 2))

/-- The defining formula for `sphereAbsMean`. -/
theorem sphereAbsMean_def (n : ℕ) :
    sphereAbsMean n = Gamma (n / 2) / (√π * Gamma ((n + 1) / 2)) := (rfl)

-- The values `m₂ = 2 / π` and `m₃ = 1 / 2` from the Gamma formula.
example : sphereAbsMean 2 = 2 / π := by
  have hπ : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  rw [sphereAbsMean_def, Nat.cast_ofNat, div_self two_ne_zero, Gamma_one,
    show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num, Gamma_three_halves]
  field_simp
  rw [Real.sq_sqrt pi_pos.le]

example : sphereAbsMean 3 = 1 / 2 := by
  have hπ : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  rw [sphereAbsMean_def, Nat.cast_ofNat, show ((3 : ℝ) + 1) / 2 = 2 by norm_num, Gamma_two,
    Gamma_three_halves]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The average of `|⟪v, u⟫|` over the unit sphere for the uniform law is `m_d ‖v‖`, where
`d = finrank ℝ E` and `m_d = sphereAbsMean d`. This includes dimension zero, where both sides
vanish. -/
theorem integral_abs_inner_uniformSphereMeasure (v : E) :
    ∫ u : sphere (0 : E) 1, |⟪v, (u : E)⟫| ∂uniformSphereMeasure E =
      sphereAbsMean (finrank ℝ E) * ‖v‖ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · obtain rfl := Subsingleton.elim v 0
    simp
  rw [integral_uniformSphereMeasure_of_posHomog (f := fun x : E ↦ |⟪v, x⟫|) (by fun_prop)
      fun hr x ↦ by rw [inner_smul_right, abs_mul, abs_of_pos hr, smul_eq_mul],
    integral_abs_inner_stdGaussian, integral_id_chiMeasure (Nat.cast_nonneg _) one_pos,
    sphereAbsMean_def, smul_eq_mul, Real.sqrt_div' _ pi_pos.le]
  field_simp

end TauCeti.Probability
