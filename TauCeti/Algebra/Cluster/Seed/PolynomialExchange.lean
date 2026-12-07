/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Exchange
public import TauCeti.Algebra.Cluster.ExchangePolynomial.Polynomial
import Mathlib.Algebra.Group.Submonoid.Units
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Semiconj

/-!
# Central factors of polynomial exchange powers

Let β be the divided exchange column, α the exponent of the constant term of the
exchange relation, and ν = Λ(β,eₖ). The power of the exchanged coordinate is the
product of the exchange polynomials evaluated at the odd scalar shifts of M(β),
times M(α)ⁿ. The polynomial product is formed over the scalar semiring. Its evaluation
is central in any exponent subalgebra containing β and supported off the mutated row.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §5, for the binary quantum exchange power formula.
* L. Bai, X. Chen, M. Ding and F. Xu, *Generalized quantum cluster algebras: the Laurent
  phenomenon and upper bounds*, §4, for polynomial exchange factors.
* Tau Ceti's `SemiconjBy.smeval_right`, for moving polynomial evaluations past the
  constant-term monomial.
-/

public section

namespace TauCeti.Seed

open Polynomial

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

variable (s : Seed c row u B) (k : K)

local notation "β" => s.state.dividedColumnVector k
local notation "α" => s.state.exchangeExponent k 0
local notation "H" => ExchangePolynomial.map (s.state.polynomial k) c.toScalar

/-- The pairing of the divided column with the mutable basis vector. This is the compatibility
weight divided by the exchange degree and controls the shift of the exchange polynomial. -/
noncomputable def dividedColumnWeight : ℤ :=
  s.form β (Finsupp.single (row k) 1)

/-- The shift weight is the value of the form on the divided column and the mutable basis vector. -/
theorem dividedColumnWeight_def :
    s.dividedColumnWeight k = s.form β (Finsupp.single (row k) 1) := (rfl)

/-- The compatibility weight is the exchange degree times the shift weight. -/
theorem degree_mul_dividedColumnWeight :
    (s.state.polynomial k).degree * s.dividedColumnWeight k = s.weights k := by
  simp [dividedColumnWeight_def, degree_mul_form_dividedColumnVector]

/-- Every exchange degree divides its compatibility weight, even for zero weights. -/
theorem degree_dvd_weight : ((s.state.polynomial k).degree : ℤ) ∣ s.weights k :=
  ⟨s.dividedColumnWeight k, (s.degree_mul_dividedColumnWeight k).symm⟩

private theorem form_dividedColumnVector_exchangeExponent_zero :
    s.form β α = -s.dividedColumnWeight k := by
  have h := s.form_dividedColumnVector_eq_zero k
    (a := α + Finsupp.single (row k) 1) (by simp)
  rw [map_add, ← dividedColumnWeight_def, add_eq_zero_iff_eq_neg] at h
  exact h

private theorem val_monomial_exchangeExponent_zero_mul_dividedColumnVector :
    (s.chart.monomial α : B) * s.chart.monomial β =
      (↑(u ^ (2 * s.dividedColumnWeight k)) : R) •
        ((s.chart.monomial β : B) * s.chart.monomial α) := by
  rw [s.chart.val_monomial_mul_monomial_eq_smul_mul s.isAlt,
    ← s.isAlt.neg_eq β α, form_dividedColumnVector_exchangeExponent_zero, neg_neg]

/-- The exchanged coordinate is the realized polynomial evaluated at the shifted
divided-column monomial, times the monomial of the constant-term exponent. -/
theorem exchangeElement_eq_aeval_mul_monomial :
    s.exchangeElement k =
      aeval ((↑(u ^ s.dividedColumnWeight k) : R) • (s.chart.monomial β : B)) (H).toPolynomial *
        (s.chart.monomial α : B) := by
  rw [s.exchangeElement_def, aeval_def, ExchangePolynomial.eval₂_toPolynomial,
    Fin.sum_univ_eq_sum_range (fun l : ℕ ↦ algebraMap R B ((H).coeff l) *
      ((↑(u ^ s.dividedColumnWeight k) : R) • (s.chart.monomial β : B)) ^ l),
    ExchangePolynomial.degree_map, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hform : s.form ((l : ℤ) • β) α = -(s.dividedColumnWeight k * (l : ℤ)) := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, form_dividedColumnVector_exchangeExponent_zero]
    ring
  have hscalar : ((↑(u ^ s.dividedColumnWeight k) : R) ^ l) *
      (↑(u ^ (-(s.dividedColumnWeight k * (l : ℤ)))) : R) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  simp only [ExchangePolynomial.coeff_map, ← Algebra.smul_def, _root_.smul_pow, smul_mul_assoc,
    s.chart.val_monomial_pow s.isAlt β l, ← natCast_zsmul]
  -- The scalar from multiplying the monomials cancels the shift in the evaluated term.
  rw [s.chart.val_monomial_mul, hform, smul_smul ((↑(u ^ s.dividedColumnWeight k) : R) ^ l),
    hscalar, one_smul, s.state.exchangeExponent_eq_add_smul_dividedColumnVector k
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)), add_comm]

/-- The polynomial product for the nth power of the exchanged coordinate. The jth factor
substitutes the variable multiplied by the scalar unit with exponent (2j+1)ν. -/
noncomputable def exchangePowerPolynomial (n : ℕ) : R[X] :=
  ∏ j ∈ Finset.range n,
    ((H).dilate (u ^ ((2 * (j : ℤ) + 1) * s.dividedColumnWeight k))).toPolynomial

/-- The power polynomial is the scalar polynomial product of the dilated factors. -/
theorem exchangePowerPolynomial_def (n : ℕ) :
    s.exchangePowerPolynomial k n = ∏ j ∈ Finset.range n,
      ((H).dilate (u ^ ((2 * (j : ℤ) + 1) * s.dividedColumnWeight k))).toPolynomial := (rfl)

/-- The central polynomial factor of the nth exchange power evaluated in the chart. -/
noncomputable def exchangePowerFactor (n : ℕ) : B :=
  aeval (s.chart.monomial β : B) (s.exchangePowerPolynomial k n)

/-- The power factor evaluates the scalar polynomial at the divided-column monomial. -/
theorem exchangePowerFactor_def (n : ℕ) :
    s.exchangePowerFactor k n = aeval (s.chart.monomial β : B) (s.exchangePowerPolynomial k n) :=
  (rfl)

@[simp]
theorem exchangePowerFactor_zero : s.exchangePowerFactor k 0 = 1 := by
  simp [exchangePowerFactor_def, exchangePowerPolynomial_def]

/-- The next factor evaluates the exchange polynomial at the next odd scalar shift. -/
theorem exchangePowerFactor_succ (n : ℕ) :
    s.exchangePowerFactor k (n + 1) = s.exchangePowerFactor k n *
      aeval ((↑(u ^ ((2 * (n : ℤ) + 1) * s.dividedColumnWeight k)) : R) •
        (s.chart.monomial β : B)) (H).toPolynomial := by
  rw [exchangePowerFactor_def, exchangePowerPolynomial_def, Finset.prod_range_succ, map_mul,
    exchangePowerFactor_def, exchangePowerPolynomial_def, ExchangePolynomial.toPolynomial_dilate,
    Polynomial.aeval_comp, map_mul, aeval_C, aeval_X, ← Algebra.smul_def]

/-- The exchange power factor is the product of the evaluations at the successive odd shifts. -/
theorem exchangePowerFactor_eq_prod (n : ℕ) :
    s.exchangePowerFactor k n = ((List.range n).map fun j : ℕ ↦
      aeval ((↑(u ^ ((2 * (j : ℤ) + 1) * s.dividedColumnWeight k)) : R) •
        (s.chart.monomial β : B)) (H).toPolynomial).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [exchangePowerFactor_succ, List.range_succ, List.map_append, List.prod_append, ih]
    simp

private theorem semiconjBy_monomial_exchangeExponent_zero_pow (n : ℕ) :
    SemiconjBy ((s.chart.monomial α : B) ^ n)
      ((↑(u ^ s.dividedColumnWeight k) : R) • (s.chart.monomial β : B))
      ((↑(u ^ ((2 * (n : ℤ) + 1) * s.dividedColumnWeight k)) : R) • (s.chart.monomial β : B)) := by
  induction n with
  | zero => simp [SemiconjBy]
  | succ n ih =>
    have h : SemiconjBy (s.chart.monomial α : B) (s.chart.monomial β : B)
        ((↑(u ^ (2 * s.dividedColumnWeight k)) : R) • (s.chart.monomial β : B)) := by
      simpa only [SemiconjBy, smul_mul_assoc] using
        s.val_monomial_exchangeExponent_zero_mul_dividedColumnVector k
    have hh := h.smul_right (↑(u ^ ((2 * (n : ℤ) + 1) * s.dividedColumnWeight k)) : R)
    rw [smul_smul, ← Units.val_mul, ← zpow_add] at hh
    have hexp : (2 * (n : ℤ) + 1) * s.dividedColumnWeight k + 2 * s.dividedColumnWeight k =
        (2 * ((n + 1 : ℕ) : ℤ) + 1) * s.dividedColumnWeight k := by
      push_cast
      ring
    rw [hexp] at hh
    rw [pow_succ']
    exact hh.mul_left ih

/-- Every exchange power is the central polynomial factor times a power of the
constant-term monomial. -/
theorem exchangeElement_pow_eq (n : ℕ) :
    s.exchangeElement k ^ n =
      s.exchangePowerFactor k n * (s.chart.monomial α : B) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (s.semiconjBy_monomial_exchangeExponent_zero_pow k n).smeval_right (H).toPolynomial
    rw [← aeval_eq_smeval, ← aeval_eq_smeval] at h
    rw [pow_succ, ih, s.exchangeElement_eq_aeval_mul_monomial k, exchangePowerFactor_succ,
      pow_succ, mul_assoc, ← mul_assoc ((s.chart.monomial α : B) ^ n), h.eq]
    simp only [mul_assoc]

/-- If the divided column lies in the coefficient exponent monoid, the exchange power
factor lies in the associated chart subalgebra. -/
theorem exchangePowerFactor_mem_subalgebra (n : ℕ) (N : AddSubmonoid (I →₀ ℤ))
    (hβ : β ∈ N) : s.exchangePowerFactor k n ∈ s.chart.subalgebra N := by
  rw [exchangePowerFactor_def]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (s.chart.monomial_mem_subalgebra hβ))
    (Polynomial.aeval_mem_adjoin_singleton R _)

/-- The polynomial factor commutes with the entire coefficient subalgebra whenever its
exponents avoid the mutated row. -/
theorem exchangePowerFactor_mem_centralizer (n : ℕ) (N : AddSubmonoid (I →₀ ℤ))
    (hN : ∀ a ∈ N, a (row k) = 0) :
    s.exchangePowerFactor k n ∈
      Subalgebra.centralizer R (s.chart.subalgebra N : Set B) := by
  rw [exchangePowerFactor_def]
  refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
    (Polynomial.aeval_mem_adjoin_singleton R _)
  rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
  intro b hb
  rw [SetLike.mem_coe, s.chart.subalgebra_eq_adjoin] at hb
  have hb' := Algebra.adjoin_le_centralizer_centralizer R _ hb
  refine (((Subalgebra.mem_centralizer_iff R).mp hb') _ ?_).symm
  rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨a, ha, rfl⟩
  have hp := s.form_dividedColumnVector_eq_zero k (hN a ha)
  rw [s.chart.val_monomial_mul_monomial_eq_smul_mul s.isAlt, ← s.isAlt.neg_eq β a, hp]
  simp

/-- The ordered numerator product splits into the polynomial factor and the residual
monomial unit. The exchange product uses the right numerator, the new coordinate times
the old one. -/
theorem exchangeProduct_eq_exchangePowerFactor_mul {h : IsUnit (s.exchangeElement k)} (n : ℕ) :
    (↑(exchangeProduct (s.chart.monomial (Finsupp.single (row k) 1))
      (h.unit * s.chart.monomial (Finsupp.single (row k) 1)) n) : B) =
      s.exchangePowerFactor k n *
        (↑(s.chart.monomial α ^ n * s.chart.monomial (Finsupp.single (row k) 1) ^ n) : B) := by
  simp only [exchangeProduct_def, Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec,
    mul_assoc, Units.mul_inv, mul_one, s.exchangeElement_pow_eq k n]

/-- The monomial remaining in the ordered numerator product is a unit of the coefficient
subalgebra whenever the lattice contains the constant-term exponent with the mutated row
removed. -/
theorem exchangePowerMonomial_mem_units (n : ℕ) (N : AddSubgroup (I →₀ ℤ))
    (hα : α + Finsupp.single (row k) 1 ∈ N) :
    s.chart.monomial α ^ n * s.chart.monomial (Finsupp.single (row k) 1) ^ n ∈
      (s.chart.subalgebra N).toSubmonoid.units := by
  rw [s.chart.monomial_pow s.isAlt, s.chart.monomial_pow s.isAlt, s.chart.monomial_mul,
    ← nsmul_add]
  apply mul_mem
  · rw [Submonoid.mem_units_iff, ← map_inv, Units.coe_map, Units.coe_map]
    exact ⟨(s.chart.subalgebra N).algebraMap_mem _, (s.chart.subalgebra N).algebraMap_mem _⟩
  · rw [Submonoid.mem_units_iff, s.chart.monomial_inv s.isAlt]
    exact ⟨s.chart.monomial_mem_subalgebra (nsmul_mem hα n),
      s.chart.monomial_mem_subalgebra (neg_mem (nsmul_mem hα n))⟩

/-- The polynomial factor has a unit constant coefficient, since dilation fixes every
constant coefficient. -/
theorem isUnit_exchangePowerPolynomial_coeff_zero (n : ℕ) :
    IsUnit ((s.exchangePowerPolynomial k n).coeff 0) := by
  rw [exchangePowerPolynomial_def, Polynomial.coeff_zero_prod]
  exact IsUnit.prod_iff.mpr fun j _ ↦ by
    rw [ExchangePolynomial.coeff_toPolynomial]
    exact ExchangePolynomial.isUnit_coeff_zero _

/-- The polynomial factor has a unit leading coefficient. This also holds over
coefficient rings with zero divisors. -/
theorem isUnit_exchangePowerPolynomial_leadingCoeff (n : ℕ) :
    IsUnit ((s.exchangePowerPolynomial k n).leadingCoeff) := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (s.exchangePowerPolynomial k n).leadingCoeff 1]
    exact isUnit_one
  have h : IsUnit (∏ j ∈ Finset.range n,
      ((H).dilate (u ^ ((2 * (j : ℤ) + 1) * s.dividedColumnWeight k))).toPolynomial.leadingCoeff) :=
    IsUnit.prod_iff.mpr fun j _ ↦ by
      rw [ExchangePolynomial.leadingCoeff_toPolynomial]
      exact ExchangePolynomial.isUnit_coeff_degree _
  rw [exchangePowerPolynomial_def, Polynomial.leadingCoeff_prod' _ _ h.ne_zero]
  exact h

end TauCeti.Seed
