/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Analytic Nahm sums on the upper half-plane

The restriction of a real Nahm sum to the upper half-plane is holomorphic.
For rational data, every denominator of the full exponent gives a period
and hence a choice of width for the Laurent expansion at infinity.
-/

public section

open Complex UpperHalfPlane
open scoped Real Manifold

namespace TauCeti

variable {ι : Type*} [Fintype ι] (D : NahmDatum ℝ ι)

/-- Holomorphy of the Nahm sum in the upper half-plane manifold. -/
theorem mdifferentiable_analyticNahmSum : MDiff (fun τ : ℍ ↦ analyticNahmSum D τ) :=
  fun τ ↦ ((differentiableOn_analyticNahmSum D).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)).mdifferentiableAt.comp τ τ.mdifferentiable_coe

variable (R : NahmDatum ℚ ι) {d : ℕ}

/-- Any denominator of the full quadratic exponent is a period of each summand.
The translation acts on the constant term as well as on the other terms of the exponent. -/
theorem periodic_nahmSummand (hd : IsQuadraticDenominator R.A R.B R.C d) (n : ι → ℕ) :
    Function.Periodic (nahmSummand R.toReal n) d := by
  obtain ⟨k, hk⟩ := hd.exists_intCast_eq fun i ↦ (n i : ℤ)
  have hQ := R.quadraticExponent_toReal fun i ↦ (n i : ℚ)
  simp only [Function.comp_def, Int.cast_natCast, Rat.cast_natCast] at hQ hk
  have hk' : ((quadraticExponent R.toReal.A R.toReal.B R.toReal.C
      (fun i ↦ (n i : ℝ)) : ℝ) : ℂ) * d = k := by
    rw [hQ, mul_comm]
    exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) hk.symm
  intro τ
  have hq : cexp (2 * π * I * (τ + d)) = cexp (2 * π * I * τ) := by
    simpa only [Int.cast_natCast] using exp_two_pi_mul_I_mul_add_intCast τ (d : ℤ)
  simp only [nahmSummand_def, hq, mul_assoc (2 * π * I)]
  rw [mul_add _ τ, hk', exp_two_pi_mul_I_mul_add_intCast]

/-- Periodicity in the upper half-plane coordinate of width `d`. -/
theorem periodic_analyticNahmSum_comp_ofComplex
    (hd : IsQuadraticDenominator R.A R.B R.C d) :
    Function.Periodic ((fun τ : ℍ ↦ analyticNahmSum R.toReal τ) ∘ ofComplex) d := by
  apply UpperHalfPlane.periodic_comp_ofComplex
  intro τ
  rw [coe_vadd, add_comm, ofReal_natCast, analyticNahmSum_def, analyticNahmSum_def]
  exact tsum_congr fun n ↦ periodic_nahmSummand R hd n τ

end TauCeti
