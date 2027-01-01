/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Coefficients of `p(-X)`

The coefficients of `p(-X)` are those of `p` with alternating signs
(`Polynomial.coeff_comp_neg_X`), and erasing the leading term commutes with `X ↦ -X`
(`Polynomial.eraseLead_comp_neg_X`). So `p(-X)` is monic of degree `n` exactly when `p` has degree
`n` and leading coefficient `(-1) ^ n` (`Polynomial.isMonicOfDegree_comp_neg_X_iff`). Comparing
the lowest nonzero coefficients shows that if `p(-X) = c p` for a nonzero `p` over a domain, then
`c = (-1) ^ m`, where `m` is the multiplicity of `0` as a root of `p`
(`Polynomial.neg_one_pow_rootMultiplicity_zero_of_comp_neg_X_eq`): an even or odd polynomial
vanishes at `0` to even or odd order.
-/

public section

namespace Polynomial

variable {R : Type*} [Ring R]

/-- The coefficients of `p(-X)` are those of `p` with alternating signs. -/
@[simp]
theorem coeff_comp_neg_X (p : R[X]) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1) ^ n * p.coeff n := by
  have hX : (-X : R[X]) = C (-1) * X := by simp
  rw [hX, comp_C_mul_X_coeff, ((Commute.neg_one_left _).pow_left n).eq]

/-- Erasing the leading term commutes with the substitution `X ↦ -X`. -/
@[simp]
theorem eraseLead_comp_neg_X (p : R[X]) : (p.comp (-X)).eraseLead = p.eraseLead.comp (-X) := by
  ext n
  simp only [eraseLead_coeff, coeff_comp_neg_X, natDegree_comp_neg_X]
  split_ifs <;> simp

/-- `p(-X)` is monic of degree `n` exactly when `(-1) ^ n p` is, that is, when `p` has degree `n`
and leading coefficient `(-1) ^ n`. -/
theorem isMonicOfDegree_comp_neg_X_iff {p : R[X]} {n : ℕ} :
    (p.comp (-X)).IsMonicOfDegree n ↔ ((-1) ^ n * p).IsMonicOfDegree n := by
  have hu : IsUnit ((-1 : R) ^ n) := isUnit_neg_one.pow n
  rw [show ((-1) ^ n : R[X]) = C ((-1) ^ n) by simp, isMonicOfDegree_iff', isMonicOfDegree_iff',
    natDegree_comp_neg_X, natDegree_C_mul_of_isUnit hu, Monic, Monic, comp_neg_X_leadingCoeff_eq,
    leadingCoeff_C_mul_of_isUnit hu]
  exact and_congr_right fun h ↦ by rw [h]

/-- If `p(-X) = c p` for a nonzero polynomial `p` over a domain, then `c = (-1) ^ m`, where `m` is
the multiplicity of `0` as a root of `p`. -/
theorem neg_one_pow_rootMultiplicity_zero_of_comp_neg_X_eq [IsDomain R] {p : R[X]} (hp : p ≠ 0)
    {c : R} (h : p.comp (-X) = C c * p) : (-1) ^ p.rootMultiplicity 0 = c := by
  have hk := congrArg (fun q : R[X] => q.coeff p.natTrailingDegree) h
  simp only [coeff_comp_neg_X, coeff_C_mul] at hk
  rw [rootMultiplicity_eq_natTrailingDegree']
  exact mul_right_cancel₀ (mt trailingCoeff_eq_zero.1 hp) hk

end Polynomial
