/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import TauCeti.NumberTheory.Padics.Coupling.NormalForm
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution
import TauCeti.RingTheory.MvPolynomial.JetPairing.Rescale
import TauCeti.RingTheory.MvPowerSeries.Rescale

/-!
# Jet bounds after an integral change of directions

An integral linear substitution that makes the couplings sufficiently small gives a
factorial gain for jets of the substituted series. If the transposed substitution sends
the integral differential operator to a scalar multiple of the original operator, the
same bound applies to the original jet multiplied by that scalar and the homogeneous
rescaling factor. In products of minors the scalar records determinant and row factors.

This is the jet comparison used in `New.norm_jet_columnDetProd_subst` in
`grh/src/New/Derivatives/Divisibility/Count.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
at revision `72fead1`.
-/

public section

open MvPolynomial
open scoped Padic

namespace MvPowerSeries

/-- Suppose `Q` is an integral homogeneous differential operator of degree `B`, and applying
`Aᵀ` to its variables gives `a • P`. If substituting the integral rows of `A` bounds the coupling
coefficients through degree `B` by a sufficiently small real number `r`, the original jet along `P`,
multiplied by `ϖ^B * a`, has the factorial bound in the new variables. Neither the matrix nor the
extracted scalar is required to be invertible. -/
theorem HasNormalForm.norm_jetPairing_le_of_aeval_transpose_eq_smul
    {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
    {Φ c τ : Type*} [Fintype Φ] [Fintype c] [Fintype τ]
    {S : Set ℕ} {pr : ℕ → Φ → Φ} {ϖ : K} {l : ℕ → ℕ → K} {F : MvPowerSeries (Φ × c) K}
    (hF : HasNormalForm p S pr ϖ l F) (hl : ∀ e j, ‖l e j‖ ≤ 1)
    (A : Matrix (Φ × c) τ K) (hA : ∀ i j, ‖A i j‖ ≤ 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hsmall : ‖ϖ ^ (p + 1) / p‖ * r ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {B : ℕ} {Q : MvPolynomial τ K} (hQ : Q.IsHomogeneous B)
    (hQint : ∀ d ∈ Q.support, ‖Q.coeff d‖ ≤ 1)
    {a : K} {P : MvPolynomial (Φ × c) K}
    (hP : MvPolynomial.aeval A.transpose.toMvPolynomial Q = a • P)
    (hΓ : ∀ e ∈ S, e ≤ p.log B → ∀ d : τ →₀ ℕ, d.degree ≤ B →
      ‖coeff d ((coupling p pr e : MvPowerSeries (Φ × c) K).subst
        (fun i ↦ (A.toMvPolynomial i : MvPowerSeries τ K)))‖ ≤ r) :
    ‖ϖ ^ B * a * jetPairing P F‖ ≤
      (p : ℝ) ^ ((Fintype.card τ : ℝ) * (p.log B + 1) - (B : ℝ) / (p - 1)) := by
  classical
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  let Z (i : Φ × c) := (A.toMvPolynomial i : MvPowerSeries τ K)
  have hZint (i : Φ × c) (d : τ →₀ ℕ) : ‖coeff d (Z i)‖ ≤ 1 := by
    simp only [Z, MvPolynomial.coeff_coe, Matrix.toMvPolynomial, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ by
      split_ifs <;> simp [hA]
  have hZ₀ (i : Φ × c) : constantCoeff (Z i) = 0 := by
    simp only [Z, ← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq]
    exact A.toMvPolynomial_constantCoeff i
  have hcoeff {d : τ →₀ ℕ} (hd : d.degree ≤ B) :=
    hF.norm_coeff_subst_le_one hl hr0 hr1 hsmall hZint hZ₀ hΓ hd
  have hEq : jetPairing Q (F.subst fun i ↦ ϖ • Z i) = ϖ ^ B * a * jetPairing P F := by
    have heq : (F.rescale fun _ ↦ ϖ).subst Z = F.subst (fun i ↦ ϖ • Z i) := by
      rw [subst_rescale _ _ (hasSubst_of_constantCoeff_zero hZ₀)]
      congr 1
    rw [← heq, jetPairing_subst_toMvPolynomial]
    have hhom := hQ.aeval A.transpose.toMvPolynomial A.transpose.toMvPolynomial_isHomogeneous
    rw [one_mul] at hhom
    rw [hhom.jetPairing_rescale, hP]
    simp [mul_assoc]
  rw [← hEq, jetPairing_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d hd ↦ ?_
  have hdeg : d.degree = B := by
    rw [Finsupp.degree_eq_weight_one]
    exact hQ (mem_support_iff.mp hd)
  rw [norm_mul, norm_mul, Finsupp.prod, ← Nat.cast_prod,
    TauCeti.norm_natCast_eq_norm_padic (p := p),
    Padic.norm_natCast_eq_zpow (by simp [Finset.prod_ne_zero_iff, Nat.factorial_ne_zero]),
    ← Real.rpow_intCast]
  simp only [Int.cast_neg, Int.cast_natCast, Nat.padicValNat_def]
  have hleg := TauCeti.div_sub_log_le_multiplicity_prod_factorial p d
  rw [hdeg] at hleg
  have hcard : (d.support.card : ℝ) ≤ Fintype.card τ := by exact_mod_cast d.support.card_le_univ
  have hloss : (d.support.card : ℝ) * (p.log B + 1) ≤ (Fintype.card τ : ℝ) * (p.log B + 1) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  calc
    _ ≤ (p : ℝ) ^ (-(multiplicity p (d.prod fun _ n ↦ n.factorial) : ℝ)) :=
      (mul_le_of_le_one_right (by positivity) (hcoeff hdeg.le)).trans
        (mul_le_of_le_one_left (by positivity) (hQint d hd))
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (Fact.out : p.Prime).one_le) (by linarith)

end MvPowerSeries
