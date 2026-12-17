/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.ComplexMGF

/-!
# The complex moment-generating function of the Poisson distribution

The real-valued Poisson law of rate `r` has complex moment-generating function
`z ↦ exp (r * (exp z - 1))` at every complex `z`. It specializes to the moment-generating function
on the real axis and to the characteristic function on the imaginary axis, and it is the scalar
input to the exponential formulas for integrals against a Poisson random measure.

The series calculation follows that of `ProbabilityTheory.charFun_map_cast_poissonMeasure` in
Mathlib.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal Nat

namespace TauCeti.Probability

/-- The complex moment-generating function of a real-valued Poisson law of rate `r` is
`z ↦ exp (r * (exp z - 1))`. -/
@[simp]
theorem complexMGF_id_map_cast_poissonMeasure (r : ℝ≥0) :
    complexMGF (fun x : ℝ ↦ x) Po(ℝ, r) = fun z ↦ cexp ((r : ℝ) * (cexp z - 1)) := by
  ext z
  rw [complexMGF, integral_map .of_discrete (by fun_prop), integral_poissonMeasure r]
  calc ∑' n : ℕ, (Real.exp (-r) * r ^ n / n ! : ℝ) • cexp (z * (n : ℝ))
  _ = ∑' n : ℕ, (Real.exp (-r) : ℂ) * (((r : ℝ) * cexp z) ^ n / n !) := by
      congr with n
      rw [Complex.real_smul, mul_pow, ← Complex.exp_natCast_mul]
      push_cast
      ring_nf
  _ = (Real.exp (-r) : ℂ) * cexp ((r : ℝ) * cexp z) := by
      rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * cexp z)).tsum_eq,
        exp_eq_exp_ℂ]
  _ = cexp ((r : ℝ) * (cexp z - 1)) := by
      rw [ofReal_exp, ← Complex.exp_add]
      push_cast
      ring_nf

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open MeasureTheory TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r : ℝ≥0}

/-- The complex moment-generating function of a Poisson random variable of rate `r` is
`z ↦ exp (r * (exp z - 1))`. -/
theorem complexMGF_map_cast_poissonMeasure (hX : HasLaw X Po(ℝ, r) P) :
    complexMGF X P = fun z ↦ cexp ((r : ℝ) * (cexp z - 1)) := by
  rw [← complexMGF_id_map hX.aemeasurable, hX.map_eq]
  exact complexMGF_id_map_cast_poissonMeasure r

grind_pattern complexMGF_map_cast_poissonMeasure => HasLaw X Po(ℝ, r) P, complexMGF X P

end ProbabilityTheory.HasLaw
