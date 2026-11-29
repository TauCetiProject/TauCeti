/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.InvariantDifferential

/-!
# The formal exponential of a Weierstrass curve

Over a `ℚ`-algebra, `derivative_exp_formalGroup` expresses the derivative of `FormalGroup.exp`
using the denominator of the invariant differential, `formalInvariantDifferentialDenom`
(Silverman, *The Arithmetic of Elliptic Curves*, IV.5).
The rules `coeff_two_exp_formalGroup` and `coeff_three_exp_formalGroup` give the next two
coefficients after the normalized linear term.
-/

public section

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] [Algebra ℚ R] (W : WeierstrassCurve R)

/-- Over a `ℚ`-algebra, the derivative of the formal exponential of `W` is the denominator
of the invariant differential evaluated at the exponential. -/
theorem derivative_exp_formalGroup :
    PowerSeries.derivative (formalGroup W).exp =
      PowerSeries.subst (formalGroup W).exp W.formalInvariantDifferentialDenom := by
  rw [FormalGroup.derivative_exp, W.subst_pderiv_formalGroup]

/-- Over a `ℚ`-algebra, the quadratic coefficient of the formal exponential of `W` is
`-a₁ / 2`. -/
@[simp]
theorem coeff_two_exp_formalGroup :
    PowerSeries.coeff 2 (formalGroup W).exp = (-1 / 2 : ℚ) • W.a₁ := by
  have h : (2 : ℚ) • PowerSeries.coeff 2 (formalGroup W).exp = -W.a₁ := by
    have hODE := congrArg (PowerSeries.coeff 1) W.derivative_exp_formalGroup
    -- Express the derivative multiplier as a rational scalar so it can be inverted.
    rw [PowerSeries.coeff_derivative, ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul ℚ] at hODE
    rw [PowerSeries.coeff_one_subst (formalGroup W).constantCoeff_exp] at hODE
    simpa only [coeff_one_formalInvariantDifferentialDenom, FormalGroup.coeff_one_exp,
      Algebra.algebraMap_self, RingHom.id_apply, mul_one, Nat.succ_eq_add_one, Nat.reduceAdd,
      Nat.cast_ofNat] using hODE
  have hscale := congrArg (fun x : R ↦ (1 / 2 : ℚ) • x) h
  rw [smul_smul] at hscale
  norm_num only [smul_neg, neg_smul, one_smul] at hscale ⊢
  exact hscale

/-- Over a `ℚ`-algebra, the cubic coefficient of the formal exponential of `W` is
`a₁² / 6 - a₂ / 3`. -/
@[simp]
theorem coeff_three_exp_formalGroup :
    PowerSeries.coeff 3 (formalGroup W).exp = (1 / 6 : ℚ) • (W.a₁ ^ 2) - (1 / 3 : ℚ) • W.a₂ := by
  have hsq : PowerSeries.coeff 2 ((formalGroup W).exp ^ 2) = 1 := by
    simp [pow_two, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h : (3 : ℚ) • PowerSeries.coeff 3 (formalGroup W).exp =
      -W.a₁ * PowerSeries.coeff 2 (formalGroup W).exp - W.a₂ := by
    have hODE := congrArg (PowerSeries.coeff 2) W.derivative_exp_formalGroup
    -- Express the derivative multiplier as a rational scalar so it can be inverted.
    rw [PowerSeries.coeff_derivative, ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul ℚ] at hODE
    rw [PowerSeries.coeff_subst_eq_sum_range _ (formalGroup W).constantCoeff_exp] at hODE
    simpa only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_ofNat, Finset.sum_range_succ,
      Finset.sum_range_zero,
      pow_zero, pow_one, PowerSeries.coeff_one, Nat.reduceEqDiff, ite_false, smul_zero,
      zero_add, coeff_one_formalInvariantDifferentialDenom,
      coeff_two_formalInvariantDifferentialDenom,
      hsq, smul_eq_mul, mul_zero, mul_one, ← sub_eq_add_neg] using hODE
  -- Divide by three and use the quadratic coefficient to collect the square of a₁.
  have hscale := congrArg (fun x : R ↦ (1 / 3 : ℚ) • x) h
  rw [smul_smul, coeff_two_exp_formalGroup, smul_sub] at hscale
  rw [mul_smul_comm, smul_smul, neg_mul, smul_neg, ← pow_two] at hscale
  norm_num only [neg_smul, neg_neg, one_smul] at hscale
  exact hscale

end WeierstrassCurve
