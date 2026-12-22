/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Functoriality
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.QExpansion
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# The theta series of the integers

The theta series of `ℤ ∙ 1 ⊆ ℝ` is Mathlib's `jacobiTheta`, with exponent `π i n² τ`.
Consequently the theta series of `√2 ℤ` is `jacobiTheta (2 τ)`. The period-two expansion
has constant coefficient one, coefficient two at each positive square, and zero elsewhere.
The coefficient two counts the two signs of a nonzero integer, as in Mathlib's
`hasSum_nat_jacobiTheta`.

The comparison reindexes by `LinearEquiv.toSpanNonzeroSingleton`; the analytic series and its
positive-square summation formula are Mathlib's `jacobiTheta` and `hasSum_nat_jacobiTheta`.
For the lattice theta-series convention see Serre, *A Course in Arithmetic*, Ch. VII §6,
and Ebeling, *Lattices and Codes*, Ch. 2.

Restricted to the upper half-plane, the theta constants `θ₃(0|τ) = jacobiTheta τ` and
`θ₄(0|τ) = θ₃(0|τ + 1)` are holomorphic, bounded at `i∞` and `2`-periodic, so they have
convergent period-two `q`-expansions, `q = e^{π i τ}`. The coefficients of `θ₃(0|·)` are those of
the rank-one lattice above, and translation by `1` multiplies the `n`-th coefficient by `(-1)ⁿ`.

## Main results

* `ZLattice.qExpansion_two_thetaSeries_span_one_coeff`: the period-two coefficients of the
  rank-one lattice theta series.
* `TauCeti.qExpansion_jacobiThetaThree_coeff`, `TauCeti.qExpansion_jacobiThetaFour_coeff`: the
  period-two `q`-coefficients of `θ₃(0|·)` and `θ₄(0|·)`.
* `TauCeti.analyticAt_cuspFunction_jacobiThetaThree`,
  `TauCeti.analyticAt_cuspFunction_jacobiThetaFour`: their cusp functions are analytic at `0`.
-/

public section

open Complex Function Submodule
open UpperHalfPlane (qExpansion)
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

open UpperHalfPlane hiding qExpansion
open scoped Manifold

/-! ### The theta constants `θ₃(0|·)` and `θ₄(0|·)` on the upper half-plane -/

/-- `θ₃(0|·)`, restricted to the upper half-plane, is `2`-periodic. -/
theorem periodic_comp_ofComplex_jacobiThetaThree :
    Periodic ((fun z : ℍ ↦ jacobiThetaThree 0 z) ∘ ofComplex) 2 :=
  periodic_comp_ofComplex fun z ↦ by
    simpa [coe_vadd, add_comm] using jacobiThetaThree_add_two 0 (z : ℂ)

/-- `θ₄(0|·)`, restricted to the upper half-plane, is `2`-periodic. -/
theorem periodic_comp_ofComplex_jacobiThetaFour :
    Periodic ((fun z : ℍ ↦ jacobiThetaFour 0 z) ∘ ofComplex) 2 :=
  periodic_comp_ofComplex fun z ↦ by
    simpa [coe_vadd, add_comm] using jacobiThetaFour_add_two 0 (z : ℂ)

/-- `θ₃(0|·)` is holomorphic on the upper half-plane. -/
theorem mdifferentiable_jacobiThetaThree_zero :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ jacobiThetaThree 0 z) := by
  convert mdifferentiable_jacobiTheta using 1
  funext z
  exact jacobiThetaThree_zero z

/-- `θ₃(0|·)` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_jacobiThetaThree_zero :
    IsBoundedAtImInfty (fun z : ℍ ↦ jacobiThetaThree 0 z) := by
  rw [show (fun z : ℍ ↦ jacobiThetaThree 0 z) = fun z : ℍ ↦ jacobiTheta z from
    funext fun z ↦ jacobiThetaThree_zero z]
  exact (tendsto_jacobiTheta_comap_im_atTop.comp tendsto_coe_atImInfty).isBigO_one ℝ

/-- `θ₄(0|τ)` is `θ₃(0|τ + 1)`. -/
private theorem jacobiThetaFour_zero_eq_vadd (z : ℍ) :
    jacobiThetaFour 0 z = jacobiThetaThree 0 (((1 : ℝ) +ᵥ z : ℍ) : ℂ) := by
  rw [coe_vadd]
  simpa [add_comm] using (jacobiThetaThree_add_one (0 : ℂ) (z : ℂ)).symm

/-- `θ₄(0|·)` is holomorphic on the upper half-plane. -/
theorem mdifferentiable_jacobiThetaFour_zero :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ jacobiThetaFour 0 z) := by
  simp only [jacobiThetaFour_zero_eq_vadd]
  simpa only [upperRightHom_smul, Function.comp_def] using
    mdifferentiable_jacobiThetaThree_zero.comp
      (mdifferentiable_smul (g := Matrix.GeneralLinearGroup.upperRightHom 1) (by simp))

/-- `θ₄(0|·)` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_jacobiThetaFour_zero :
    IsBoundedAtImInfty (fun z : ℍ ↦ jacobiThetaFour 0 z) := by
  obtain ⟨M, A, hMA⟩ := isBoundedAtImInfty_iff.mp isBoundedAtImInfty_jacobiThetaThree_zero
  refine isBoundedAtImInfty_iff.mpr ⟨M, A, fun z hz ↦ ?_⟩
  rw [jacobiThetaFour_zero_eq_vadd]
  exact hMA ((1 : ℝ) +ᵥ z) (by simpa using hz)

/-- The cusp function of `θ₃(0|·)` of width `2` is analytic at `0`. -/
theorem analyticAt_cuspFunction_jacobiThetaThree :
    AnalyticAt ℂ (cuspFunction 2 (fun z : ℍ ↦ jacobiThetaThree 0 z)) 0 :=
  analyticAt_cuspFunction_zero two_pos periodic_comp_ofComplex_jacobiThetaThree
    mdifferentiable_jacobiThetaThree_zero isBoundedAtImInfty_jacobiThetaThree_zero

/-- The cusp function of `θ₄(0|·)` of width `2` is analytic at `0`. -/
theorem analyticAt_cuspFunction_jacobiThetaFour :
    AnalyticAt ℂ (cuspFunction 2 (fun z : ℍ ↦ jacobiThetaFour 0 z)) 0 :=
  analyticAt_cuspFunction_zero two_pos periodic_comp_ofComplex_jacobiThetaFour
    mdifferentiable_jacobiThetaFour_zero isBoundedAtImInfty_jacobiThetaFour_zero

/-- **The `q`-coefficients of `θ₃(0|·)`**: in `q = e^{π i τ}`, `θ₃(0|τ) = 1 + 2 ∑_{n ≥ 1} q^{n²}`,
so the `n`-th coefficient is `1` at `n = 0`, `2` at a positive square and `0` otherwise. -/
theorem qExpansion_jacobiThetaThree_coeff (n : ℕ) :
    (qExpansion 2 (fun z : ℍ ↦ jacobiThetaThree 0 z)).coeff n =
      if n = 0 then 1 else if IsSquare n then 2 else 0 := by
  have h : (fun z : ℍ ↦ jacobiThetaThree 0 z) =
      ZLattice.thetaSeries (span ℤ {1} : Submodule ℤ ℝ) := by
    funext z
    rw [ZLattice.thetaSeries_span_one, jacobiThetaThree_zero]
  rw [h, ZLattice.qExpansion_two_thetaSeries_span_one_coeff]

/-- **The `q`-coefficients of `θ₄(0|·)`**: `θ₄(0|τ) = θ₃(0|τ + 1)`, so the `n`-th period-two
coefficient is `(-1)ⁿ` times that of `θ₃(0|·)`. -/
theorem qExpansion_jacobiThetaFour_coeff (n : ℕ) :
    (qExpansion 2 (fun z : ℍ ↦ jacobiThetaFour 0 z)).coeff n =
      (-1) ^ n * if n = 0 then 1 else if IsSquare n then 2 else 0 := by
  have hshift : (fun z : ℍ ↦ jacobiThetaFour 0 z) =
      fun z : ℍ ↦ jacobiThetaThree 0 ((1 : ℝ) +ᵥ z) :=
    funext jacobiThetaFour_zero_eq_vadd
  rw [hshift, qExpansion_coeff_comp_vadd two_pos periodic_comp_ofComplex_jacobiThetaThree
    mdifferentiable_jacobiThetaThree_zero isBoundedAtImInfty_jacobiThetaThree_zero,
    qExpansion_jacobiThetaThree_coeff]
  -- `𝕢 2 n = e^{π i n} = (-1)ⁿ`
  have hq (x : ℂ) (hx : x = n) : Function.Periodic.qParam 2 x = (-1) ^ n := by
    rw [hx, ← Periodic.exp_pi_mul_I_mul_eq_qParam_two, mul_comm, Complex.exp_natCast_mul,
      Complex.exp_pi_mul_I]
  rw [hq _ (by push_cast; ring)]

end TauCeti
