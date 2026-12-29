/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Functoriality
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.QExpansion
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# The theta series of the integers

The theta series of `ℤ ∙ 1 ⊆ ℝ` is Mathlib's `jacobiTheta`, with exponent `π i n² τ`.
Consequently the theta series of `√2 ℤ` is `jacobiTheta (2 τ)`. The period-two expansion
has constant coefficient one, coefficient two at each positive square, and zero elsewhere.
The coefficient two counts the two signs of a nonzero integer, as in Mathlib's
`hasSum_nat_jacobiTheta`.

For `jacobiTheta` itself, the period-two cusp function is analytic at `0`
(`TauCeti.analyticAt_cuspFunction_two_jacobiTheta`), with value `jacobiTheta τ` at `exp (π i τ)`
(`TauCeti.cuspFunction_two_jacobiTheta_qParam`), and the expansion is the integral power series
`1 + 2 ∑_{n ≥ 1} q^{n²}` (`TauCeti.qExpansion_two_jacobiTheta`).

The comparison reindexes by `LinearEquiv.toSpanNonzeroSingleton`; the analytic series and its
positive-square summation formula are Mathlib's `jacobiTheta` and `hasSum_nat_jacobiTheta`.
For the lattice theta-series convention see Serre, *A Course in Arithmetic*, Ch. VII §6,
and Ebeling, *Lattices and Codes*, Ch. 2.
-/

public section

open Complex Function Submodule
open UpperHalfPlane (cuspFunction qExpansion)
open scoped Real UpperHalfPlane Pointwise

namespace ZLattice

/-- The theta series of the integer lattice, with exponent `π i n² τ`, is Jacobi's theta
function. -/
theorem thetaSeries_span_one (τ : ℍ) :
    thetaSeries (span ℤ {1} : Submodule ℤ ℝ) τ = jacobiTheta τ := by
  rw [thetaSeries_apply, jacobiTheta,
    ← (LinearEquiv.toSpanNonzeroSingleton ℤ ℝ 1 one_ne_zero).toEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Scaling the integer lattice by `√2` gives Jacobi's theta function at `2τ`. -/
theorem thetaSeries_sqrt_two_smul_span_one (τ : ℍ) :
    thetaSeries (Real.sqrt 2 • (span ℤ {1} : Submodule ℤ ℝ)) τ = jacobiTheta (2 * (τ : ℂ)) := by
  rw [thetaSeries_smul _ (Real.sqrt_ne_zero'.mpr two_pos), thetaSeries_span_one]
  congr 1
  simp [Complex.real_smul]

/-- The period-two coefficients of the rank-one lattice theta series, explicitly supported at
the squares. -/
theorem qExpansion_two_thetaSeries_span_one_coeff (m : ℕ) :
    (qExpansion 2 (thetaSeries (span ℤ {1} : Submodule ℤ ℝ))).coeff m =
      if m = 0 then 1 else if IsSquare m then 2 else 0 := by
  rw [isUnimodular_span_one.isIntegral.qExpansion_two_thetaSeries_coeff,
    representationNumber_span_one]
  split_ifs <;> norm_num

/-- The lattice theta series has the period-two square-supported power series, so its terms
have exactly the same multiplicities as Jacobi's positive-square expansion. -/
theorem hasSum_thetaSeries_span_one_qParam (τ : ℍ) :
    HasSum (fun m : ℕ ↦
      (if m = 0 then 1 else if IsSquare m then 2 else 0 : ℂ) * Periodic.qParam 2 τ ^ m)
      (thetaSeries (span ℤ {1} : Submodule ℤ ℝ) τ) := by
  classical
  simpa only [representationNumber_span_one, smul_eq_mul, Nat.cast_ite, Nat.cast_one,
    Nat.cast_ofNat, Nat.cast_zero] using
    isUnimodular_span_one.isIntegral.hasSum_thetaSeries_qParam_two τ

end ZLattice

namespace TauCeti

/-- The period-two cusp function of Jacobi's theta function, in `q = exp (π i τ)`, is analytic at
`q = 0`. -/
theorem analyticAt_cuspFunction_two_jacobiTheta :
    AnalyticAt ℂ (cuspFunction 2 fun τ : ℍ ↦ jacobiTheta τ) 0 := by
  simp only [← ZLattice.thetaSeries_span_one, ← ZLattice.thetaCoset_zero]
  refine ZLattice.analyticAt_cuspFunction_thetaCoset two_pos fun v hv ↦ ?_
  obtain ⟨m, hm⟩ := ZLattice.isIntegral_iff.mp ZLattice.isUnimodular_span_one.isIntegral v hv v hv
  exact ⟨m, by rw [zero_add, ← real_inner_self_eq_norm_sq, hm]⟩

/-- The period-two cusp function of Jacobi's theta function takes the value `jacobiTheta τ` at
`q = exp (π i τ)`. -/
@[simp]
theorem cuspFunction_two_jacobiTheta_qParam (τ : ℍ) :
    cuspFunction 2 (fun τ : ℍ ↦ jacobiTheta τ) (Periodic.qParam 2 τ) = jacobiTheta τ :=
  UpperHalfPlane.eq_cuspFunction τ two_ne_zero (UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    simpa [add_comm] using periodic_jacobiTheta (τ : ℂ))

/-- The period-two `q`-expansion of Jacobi's theta function, in `q = exp (π i τ)`, is the integral
power series `1 + 2 ∑_{n ≥ 1} q^{n²}`. -/
theorem qExpansion_two_jacobiTheta :
    qExpansion 2 (fun τ : ℍ ↦ jacobiTheta τ) =
      (PowerSeries.mk fun m ↦ if m = 0 then 1 else if IsSquare m then 2 else 0 :
        PowerSeries ℤ).map (Int.castRingHom ℂ) := by
  ext m
  simp only [← ZLattice.thetaSeries_span_one]
  rw [ZLattice.qExpansion_two_thetaSeries_span_one_coeff, PowerSeries.coeff_map,
    PowerSeries.coeff_mk]
  split_ifs <;> simp

end TauCeti
