/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Basic
public import TauCeti.Algebra.Cluster.BasedChart.Subalgebra
public import TauCeti.Algebra.Cluster.OneExchange.Independence
public import TauCeti.Algebra.Cluster.ExchangePolynomial.Polynomial
import Mathlib.Algebra.Group.Submonoid.Units
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Group.Units.Basic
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
  rw [s.exchangeElement_def,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (H).natDegree_toPolynomial_le),
    ExchangePolynomial.degree_map, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hform : s.form ((l : ℤ) • β) α = -(s.dividedColumnWeight k * (l : ℤ)) := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, form_dividedColumnVector_exchangeExponent_zero]
    ring
  have hpow : (↑(u ^ s.dividedColumnWeight k) : R) ^ l =
      (↑(u ^ (s.dividedColumnWeight k * l)) : R) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
  simp only [ExchangePolynomial.coeff_toPolynomial, ExchangePolynomial.coeff_map, _root_.smul_pow,
    smul_mul_assoc, s.chart.val_monomial_pow s.isAlt β l, ← natCast_zsmul,
    s.chart.val_monomial_mul, hform, hpow]
  rw [Units.val_zpow_smul_val_zpow_smul,
    s.state.exchangeExponent_eq_add_smul_dividedColumnVector k
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)), add_comm]
  simp

/-- The polynomial product for the nth power of the exchanged coordinate. The jth factor
substitutes the variable multiplied by the scalar unit with exponent (2j+1)ν. -/
noncomputable def exchangePowerPolynomial (n : ℕ) : R[X] :=
  ∏ j ∈ Finset.range n,
    ((H).dilate (u ^ ((2 * (j : ℤ) + 1) * s.dividedColumnWeight k))).toPolynomial

/-- The power polynomial is the scalar polynomial product of the dilated factors. -/
theorem exchangePowerPolynomial_def (n : ℕ) :
    s.exchangePowerPolynomial k n = ∏ j ∈ Finset.range n,
      ((H).dilate (u ^ ((2 * (j : ℤ) + 1) * s.dividedColumnWeight k))).toPolynomial := (rfl)

@[simp]
theorem exchangePowerPolynomial_zero : s.exchangePowerPolynomial k 0 = 1 := by
  simp [exchangePowerPolynomial_def]

/-- The next exchange power polynomial multiplies by the exchange polynomial dilated by the
next odd scalar shift. -/
theorem exchangePowerPolynomial_succ (n : ℕ) :
    s.exchangePowerPolynomial k (n + 1) = s.exchangePowerPolynomial k n *
      ((H).dilate (u ^ ((2 * (n : ℤ) + 1) * s.dividedColumnWeight k))).toPolynomial := by
  rw [exchangePowerPolynomial_def, Finset.prod_range_succ, ← exchangePowerPolynomial_def]

/-- The polynomial factor of the `n`th exchange power evaluated in the chart; it commutes with
coefficient subalgebras supported off the mutated row
(see `exchangePowerFactor_mem_centralizer`), and is central in those whose exponent set also
contains the divided column (see `exchangePowerFactor_mem_subalgebra`). -/
noncomputable def exchangePowerFactor (n : ℕ) : B :=
  aeval (s.chart.monomial β : B) (s.exchangePowerPolynomial k n)

/-- The power factor evaluates the scalar polynomial at the divided-column monomial. -/
theorem exchangePowerFactor_def (n : ℕ) :
    s.exchangePowerFactor k n = aeval (s.chart.monomial β : B) (s.exchangePowerPolynomial k n) :=
  (rfl)

@[simp]
theorem exchangePowerFactor_zero : s.exchangePowerFactor k 0 = 1 := by
  simp [exchangePowerFactor_def]

/-- The next factor evaluates the exchange polynomial at the next odd scalar shift. -/
theorem exchangePowerFactor_succ (n : ℕ) :
    s.exchangePowerFactor k (n + 1) = s.exchangePowerFactor k n *
      aeval ((↑(u ^ ((2 * (n : ℤ) + 1) * s.dividedColumnWeight k)) : R) •
        (s.chart.monomial β : B)) (H).toPolynomial := by
  rw [exchangePowerFactor_def, exchangePowerPolynomial_succ, map_mul,
    ← exchangePowerFactor_def, ExchangePolynomial.toPolynomial_dilate,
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
    rw [Units.val_zpow_smul_val_zpow_smul] at hh
    have hexp : (2 * (n : ℤ) + 1) * s.dividedColumnWeight k + 2 * s.dividedColumnWeight k =
        (2 * ((n + 1 : ℕ) : ℤ) + 1) * s.dividedColumnWeight k := by
      push_cast
      ring
    rw [hexp] at hh
    rw [pow_succ']
    exact hh.mul_left ih

/-- Every exchange power is the polynomial factor times a power of the constant-term monomial. -/
theorem exchangeElement_pow_eq_exchangePowerFactor_mul (n : ℕ) :
    s.exchangeElement k ^ n =
      s.exchangePowerFactor k n * (s.chart.monomial α : B) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (s.semiconjBy_monomial_exchangeExponent_zero_pow k n).smeval_right (H).toPolynomial
    rw [← aeval_eq_smeval, ← aeval_eq_smeval] at h
    calc
      s.exchangeElement k ^ (n + 1)
        = s.exchangePowerFactor k n *
            ((s.chart.monomial α : B) ^ n *
              aeval ((↑(u ^ s.dividedColumnWeight k) : R) • (s.chart.monomial β : B))
                (H).toPolynomial) * (s.chart.monomial α : B) := by
          rw [pow_succ, ih, s.exchangeElement_eq_aeval_mul_monomial k]
          simp only [mul_assoc]
      _ = s.exchangePowerFactor k n *
            (aeval ((↑(u ^ ((2 * (n : ℤ) + 1) * s.dividedColumnWeight k)) : R) •
              (s.chart.monomial β : B)) (H).toPolynomial * (s.chart.monomial α : B) ^ n) *
            (s.chart.monomial α : B) := by
          rw [h.eq]
      _ = s.exchangePowerFactor k (n + 1) * (s.chart.monomial α : B) ^ (n + 1) := by
          rw [exchangePowerFactor_succ, pow_succ]
          simp only [mul_assoc]

/-- The exchange power factor lies in the subalgebra generated by the divided-column monomial. -/
theorem exchangePowerFactor_mem_adjoin (n : ℕ) :
    s.exchangePowerFactor k n ∈ Algebra.adjoin R {(s.chart.monomial β : B)} := by
  rw [exchangePowerFactor_def]
  exact Polynomial.aeval_mem_adjoin_singleton R _

/-- If the divided column lies in `N`, the exchange power factor lies in the associated chart
subalgebra. -/
theorem exchangePowerFactor_mem_subalgebra {S : Type*} [SetLike S (I →₀ ℤ)] (n : ℕ) (N : S)
    (hβ : β ∈ N) : s.exchangePowerFactor k n ∈ s.chart.subalgebra N :=
  Algebra.adjoin_le (Set.singleton_subset_iff.mpr (s.chart.monomial_mem_subalgebra hβ))
    (s.exchangePowerFactor_mem_adjoin k n)

/-- The polynomial factor commutes with the coefficient subalgebra of `N` whenever every
exponent in `N` vanishes at the mutated row. -/
theorem exchangePowerFactor_mem_centralizer {S : Type*} [SetLike S (I →₀ ℤ)] (n : ℕ) (N : S)
    (hN : ∀ a ∈ N, a (row k) = 0) :
    s.exchangePowerFactor k n ∈
      Subalgebra.centralizer R (s.chart.subalgebra N : Set B) := by
  refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
    (s.exchangePowerFactor_mem_adjoin k n)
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

/-- The residual monomial unit accompanying the exchange power factor in the ordered exchange
product. -/
noncomputable def exchangePowerMonomial (n : ℕ) : Bˣ :=
  s.chart.monomial α ^ n * s.chart.monomial (Finsupp.single (row k) 1) ^ n

/-- The exchange power monomial is the product of the nth powers of the constant-term monomial
and the mutated coordinate. -/
theorem exchangePowerMonomial_def (n : ℕ) :
    s.exchangePowerMonomial k n =
      s.chart.monomial α ^ n * s.chart.monomial (Finsupp.single (row k) 1) ^ n := (rfl)

@[simp]
theorem exchangePowerMonomial_zero : s.exchangePowerMonomial k 0 = 1 := by
  simp [exchangePowerMonomial_def]

/-- The exchange power monomial is a unit-power scalar multiple of the chart monomial at
`n • (α + e_k)`. -/
theorem exchangePowerMonomial_eq_mul_monomial (n : ℕ) :
    s.exchangePowerMonomial k n =
      Units.map (algebraMap R B)
          (u ^ s.form (n • α) (n • Finsupp.single (row k) 1)) *
        s.chart.monomial (n • (α + Finsupp.single (row k) 1)) := by
  rw [exchangePowerMonomial_def, s.chart.monomial_pow s.isAlt, s.chart.monomial_pow s.isAlt,
    s.chart.monomial_mul, ← nsmul_add]

/-- The power of the exchanged coordinate followed by the power of the original coordinate
factors into the exchange polynomial factor and the exchange power monomial. -/
theorem exchangeElement_pow_mul_coordinate_pow (n : ℕ) :
    s.exchangeElement k ^ n * (s.chart.monomial (Finsupp.single (row k) 1) : B) ^ n =
      s.exchangePowerFactor k n * (s.exchangePowerMonomial k n : B) := by
  rw [s.exchangeElement_pow_eq_exchangePowerFactor_mul k n, exchangePowerMonomial_def,
    Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, mul_assoc]

/-- The ordered numerator product splits into the polynomial factor and the exchange power
monomial. The exchange product uses the right numerator, the new coordinate times the old
one. -/
theorem exchangeProduct_eq_exchangePowerFactor_mul (h : IsUnit (s.exchangeElement k)) (n : ℕ) :
    (↑(exchangeProduct (s.chart.monomial (Finsupp.single (row k) 1))
      (h.unit * s.chart.monomial (Finsupp.single (row k) 1)) n) : B) =
      s.exchangePowerFactor k n * (s.exchangePowerMonomial k n : B) := by
  simpa only [exchangeProduct_def, Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec,
    mul_assoc, Units.mul_inv, mul_one] using s.exchangeElement_pow_mul_coordinate_pow k n

/-- The exchange power monomial is a unit of the coefficient subalgebra of `N` whenever `N`
contains the constant-term exponent with the mutated row removed. -/
theorem exchangePowerMonomial_mem_units {S : Type*} [SetLike S (I →₀ ℤ)]
    [AddSubgroupClass S (I →₀ ℤ)] (n : ℕ) (N : S)
    (hα : α + Finsupp.single (row k) 1 ∈ N) :
    s.exchangePowerMonomial k n ∈ (s.chart.subalgebra N).toSubmonoid.units := by
  rw [exchangePowerMonomial_eq_mul_monomial]
  exact s.chart.algebraMap_mul_monomial_mem_subalgebra_units s.isAlt _ (nsmul_mem hα n)

/-- The exchange power monomial is a unit of the coordinate subalgebra on `S` if `S`
contains the support of the divided column. -/
theorem exchangePowerMonomial_mem_units_of_support_subset (n : ℕ) {S : Set I}
    (hS : ((s.state.dividedColumnVector k).support : Set I) ⊆ S) :
    s.exchangePowerMonomial k n ∈
      (s.chart.subalgebra (Finsupp.supported ℤ ℤ S)).toSubmonoid.units := by
  apply s.exchangePowerMonomial_mem_units k n
  exact (Finsupp.mem_supported ℤ _).mpr fun _ hi ↦
    hS (s.state.support_exchangeExponent_zero_add_single_subset k hi)

/-- The exchange power polynomial has a unit constant coefficient. -/
theorem isUnit_exchangePowerPolynomial_coeff_zero (n : ℕ) :
    IsUnit ((s.exchangePowerPolynomial k n).coeff 0) := by
  rw [exchangePowerPolynomial_def, Polynomial.coeff_zero_prod]
  exact IsUnit.prod_iff.mpr fun j _ ↦ by
    rw [ExchangePolynomial.coeff_toPolynomial]
    exact ExchangePolynomial.isUnit_coeff_zero _

/-- The exchange power polynomial has a unit leading coefficient. This also holds over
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

/-- Over a nontrivial coefficient semiring, the exchange power polynomial has degree
`n` times the degree of the exchange polynomial. -/
@[simp]
theorem natDegree_exchangePowerPolynomial [Nontrivial R] (n : ℕ) :
    (s.exchangePowerPolynomial k n).natDegree = n * (s.state.polynomial k).degree := by
  induction n with
  | zero => simp
  | succ n ih =>
    let p := (H).dilate (u ^ ((2 * (n : ℤ) + 1) * s.dividedColumnWeight k))
    have h : IsUnit p.toPolynomial.leadingCoeff := by
      rw [ExchangePolynomial.leadingCoeff_toPolynomial]
      exact p.isUnit_coeff_degree
    rw [exchangePowerPolynomial_succ,
      Polynomial.natDegree_mul' ((s.isUnit_exchangePowerPolynomial_leadingCoeff k n).mul h).ne_zero]
    simp only [ih, ExchangePolynomial.natDegree_toPolynomial, p, ExchangePolynomial.degree_dilate,
      ExchangePolynomial.degree_map, Nat.succ_mul]

end TauCeti.Seed
