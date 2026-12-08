/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeData.Numerator
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Order.Preorder.Finsupp

import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Abel

/-!
# Absorbing frozen rows into exchange coefficients

When a block of frozen coordinates is central, its Laurent monomials can be treated as
scalars. Absorbing the block replaces an exchange polynomial `H(T)` by
`z^(r • γ⁻) H(z^γ T)`, where `r` is the exchange degree and `γ` is the frozen part
of the divided column. Reversal commutes with this substitution. In every other
direction the propagation law differs by the scalar monomial determined by the
change in the negative part of the frozen column.

The dilation uses the polynomial exchange convention of Nakanishi,
*Structure of seeds in generalized cluster algebras*, §2, (2.5)–(2.6).
-/

public section

namespace TauCeti.ExchangeData

open AddMonoidAlgebra

variable {R I J K : Type*} [CommSemiring R] [Finite J] {row : K ↪ I}

local notation "zMon" => MonoidHom.toHomUnits (of R (J →₀ ℤ))

variable (d : ExchangeData R (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)))

/-- The frozen part of a divided column, for the distinguished right summand of the rows. -/
noncomputable def frozenDividedColumn (k : K) : J →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm (fun j ↦ d.dividedColumn k (Sum.inr j))

@[simp]
theorem frozenDividedColumn_apply (k : K) (j : J) :
    d.frozenDividedColumn k j = d.dividedColumn k (Sum.inr j) := by
  simp [frozenDividedColumn]

/-- View the frozen monomials as units in the coefficient ring and retain the left block of rows. -/
noncomputable def absorbFrozen :
    ExchangeData (LaurentRing R J) row where
  exchange := d.exchange.submatrix (row' := row) Sum.inl id (fun _ ↦ by simp)
  polynomial k := ((d.polynomial k).map (algebraMap R (LaurentRing R J)).toMonoidWithZeroHom
      |>.dilate (zMon (Multiplicative.ofAdd (d.frozenDividedColumn k))))
      |>.scale (zMon (Multiplicative.ofAdd ((d.polynomial k).degree • (d.frozenDividedColumn k)⁻)))
  degree_dvd i k := by
    rw [ExchangePolynomial.degree_scale, ExchangePolynomial.degree_dilate,
      ExchangePolynomial.degree_map, ExchangeMatrix.submatrix_matrix, Matrix.submatrix_apply]
    exact d.degree_dvd (Sum.inl i) k

@[simp]
theorem absorbFrozen_exchange :
    d.absorbFrozen.exchange =
      d.exchange.submatrix (row' := row) Sum.inl id (fun _ ↦ by simp) := (rfl)

/-- Absorbing frozen rows gives a monomial dilation followed by a monomial scaling. -/
theorem absorbFrozen_polynomial (k : K) :
    let γ := d.frozenDividedColumn k
    d.absorbFrozen.polynomial k =
      (((d.polynomial k).map (algebraMap R (LaurentRing R J)).toMonoidWithZeroHom).dilate
        (zMon (Multiplicative.ofAdd γ))).scale
        (zMon (Multiplicative.ofAdd ((d.polynomial k).degree • γ⁻))) := (rfl)

@[simp]
theorem degree_absorbFrozen_polynomial (k : K) :
    (d.absorbFrozen.polynomial k).degree = (d.polynomial k).degree := by
  simp [absorbFrozen_polynomial]

@[simp]
theorem dividedColumn_absorbFrozen (k : K) (i : I) :
    d.absorbFrozen.dividedColumn k i = d.dividedColumn k (Sum.inl i) := by
  rw [dividedColumn_def, absorbFrozen_exchange, ExchangeMatrix.submatrix_matrix,
    Matrix.submatrix_apply, degree_absorbFrozen_polynomial, dividedColumn_def, id_eq]

/-- The coefficient of a retained exchange term includes exactly its frozen monomial. -/
theorem coeff_absorbFrozen_polynomial (k : K) {l : ℕ} (hl : l ≤ (d.polynomial k).degree) :
    (d.absorbFrozen.polynomial k).coeff l =
      single (l • (d.frozenDividedColumn k)⁺ +
        ((d.polynomial k).degree - l) • (d.frozenDividedColumn k)⁻)
        ((d.polynomial k).coeff l) := by
  rw [absorbFrozen_polynomial]
  simp only [ExchangePolynomial.coeff_scale, ExchangePolynomial.coeff_dilate,
    ExchangePolynomial.coeff_map, RingHom.coe_toMonoidWithZeroHom,
    ← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul]
  rw [← mul_assoc, ← Units.val_mul, ← map_mul, ← ofAdd_add]
  have hexp : (d.polynomial k).degree • (d.frozenDividedColumn k)⁻ + l • d.frozenDividedColumn k =
      l • (d.frozenDividedColumn k)⁺ +
        ((d.polynomial k).degree - l) • (d.frozenDividedColumn k)⁻ := by
    calc
      _ = (d.polynomial k).degree • (d.frozenDividedColumn k)⁻ +
          l • ((d.frozenDividedColumn k)⁺ - (d.frozenDividedColumn k)⁻) := by
            rw [posPart_sub_negPart]
      _ = _ := by
        conv_lhs => rw [← Nat.sub_add_cancel hl, add_nsmul, nsmul_sub]
        abel
  rw [hexp]
  simp [of_apply, coe_algebraMap]

local notation "φ" => RingHom.toMonoidWithZeroHom (algebraMap R (LaurentRing R J))

/-- Absorption multiplies the constant endpoint by the monomial from the negative part. -/
@[simp]
theorem constantUnit_absorbFrozen_polynomial (k : K) :
    (d.absorbFrozen.polynomial k).constantUnit =
      zMon (Multiplicative.ofAdd ((d.polynomial k).degree • (d.frozenDividedColumn k)⁻)) *
        Units.map (MonoidWithZeroHom.toMonoidHom φ) (d.polynomial k).constantUnit := by
  simp [absorbFrozen_polynomial]

/-- Absorption multiplies the leading endpoint by the monomial from the positive part. -/
@[simp]
theorem leadingUnit_absorbFrozen_polynomial (k : K) :
    (d.absorbFrozen.polynomial k).leadingUnit =
      zMon (Multiplicative.ofAdd ((d.polynomial k).degree • (d.frozenDividedColumn k)⁺)) *
        Units.map (MonoidWithZeroHom.toMonoidHom φ) (d.polynomial k).leadingUnit := by
  simp only [absorbFrozen_polynomial, ExchangePolynomial.leadingUnit_scale,
    ExchangePolynomial.leadingUnit_dilate, ExchangePolynomial.degree_map,
    ExchangePolynomial.leadingUnit_map, ← mul_assoc, ← map_pow, ← ofAdd_nsmul,
    ← map_mul, ← ofAdd_add, ← nsmul_add]
  rw [(sub_eq_iff_eq_add).mp (posPart_sub_negPart (d.frozenDividedColumn k)), add_comm]

/-- The exchange exponent splits into its retained part and the monomial absorbed into the
coefficient. -/
theorem exchangeExponent_eq_sumElim_absorbFrozen [Finite I] (k : K) (l : ℕ) :
    d.exchangeExponent k l =
      (d.absorbFrozen.exchangeExponent k l).sumElim
        (l • (d.frozenDividedColumn k)⁺ +
          ((d.polynomial k).degree - l) • (d.frozenDividedColumn k)⁻) := by
  ext i
  cases i with
  | inl i =>
    by_cases hi : i = row k
    · subst i
      simpa using d.exchangeExponent_apply_row_self k l
    · rw [exchangeExponent_apply_of_ne d k l (by simpa using hi), Finsupp.sumElim_inl,
        exchangeExponent_apply_of_ne _ k l hi]
      simp
  | inr j =>
    rw [exchangeExponent_apply_of_ne d k l (by simp)]
    simp [Finsupp.sumElim_inr, posPart_def, negPart_def, Finsupp.sup_apply]

/-- With the degree diagonal in the additional frozen rows, the absorbed polynomial is
`H_k(z_k T)`. -/
theorem absorbFrozen_polynomial_of_diagonal [Finite K] [DecidableEq K]
    (d : ExchangeData R (row.trans (Function.Embedding.inl : I ↪ I ⊕ K))) (k : K)
    (h : ∀ j, d.exchange.matrix (Sum.inr j) k =
      Matrix.diagonal (fun i ↦ ((d.polynomial i).degree : ℤ)) j k) :
    d.absorbFrozen.polynomial k =
      ((d.polynomial k).map
        (algebraMap R (LaurentRing R K)).toMonoidWithZeroHom).dilate (LaurentRing.unitX k) := by
  have hc : d.frozenDividedColumn k = Finsupp.single k 1 := by
    ext j
    rw [frozenDividedColumn_apply, ← mul_right_inj' (d.degree_ne_zero_int k), mul_dividedColumn, h]
    by_cases hj : j = k
    · subst j
      simp
    · simp [Matrix.diagonal_apply_ne _ hj, Finsupp.single_eq_of_ne hj]
  have hnonneg : (0 : K →₀ ℤ) ≤ Finsupp.single k 1 := Finsupp.single_nonneg.mpr zero_le_one
  have hu : (of R (K →₀ ℤ)).toHomUnits (Multiplicative.ofAdd (Finsupp.single k 1)) =
      LaurentRing.unitX (R := R) k := Units.ext (by simp [of_apply, LaurentRing.X_def])
  rw [absorbFrozen_polynomial, hc, negPart_eq_zero.mpr hnonneg, nsmul_zero]
  simp only [hu, ofAdd_zero, map_one, ExchangePolynomial.scale_one]

section Mutation

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

local notation "c" => CoefficientSystem.trivial R
local notation "cL" => CoefficientSystem.trivial (LaurentRing R J)

/-- Mutating a frozen column in its own direction negates the whole column. -/
@[simp]
theorem frozenDividedColumn_mutation_self (k : K) :
    (d.mutation c k).frozenDividedColumn k = -d.frozenDividedColumn k := by
  ext i
  simp

/-- The extra frozen exponent in direction `j` is the difference of the two propagation
terms from the frozen part of column `k`. -/
theorem frozenDividedColumn_mutation_of_ne {k j : K} (hj : j ≠ k) :
    (d.mutation c k).frozenDividedColumn j =
      d.frozenDividedColumn j +
        (d.dividedColumn j (Sum.inl (row k)))⁺ •
          ((d.polynomial k).degree • (d.frozenDividedColumn k)⁺) -
        (d.dividedColumn j (Sum.inl (row k)))⁻ •
          ((d.polynomial k).degree • (d.frozenDividedColumn k)⁻) := by
  ext i
  simp [dividedColumn_mutation, hj, posPart_def, negPart_def, Finsupp.sup_apply, mul_comm]

/-- Deleting the absorbed rows commutes with mutation of the exchange matrix. -/
theorem absorbFrozen_mutation_exchange (k : K) :
    (d.mutation c k).absorbFrozen.exchange = (d.absorbFrozen.mutation cL k).exchange := by
  simpa only [absorbFrozen_exchange, mutation_exchange, id_eq] using
    d.exchange.submatrix_mutation (row' := row) (g := id) Sum.inl_injective (fun _ ↦ by simp) k

/-- The selected polynomial reverses after absorption just as it does before absorption. -/
@[simp]
theorem absorbFrozen_mutation_polynomial_self (k : K) :
    (d.mutation c k).absorbFrozen.polynomial k = (d.absorbFrozen.polynomial k).reverse := by
  simp only [absorbFrozen_polynomial, mutation_polynomial, mutatedPolynomial_self,
    ExchangePolynomial.degree_reverse, frozenDividedColumn_mutation_self, negPart_neg,
    ExchangePolynomial.map_reverse, ExchangePolynomial.reverse_scale,
    ExchangePolynomial.reverse_dilate, ExchangePolynomial.degree_map,
    ExchangePolynomial.scale_scale, ← map_inv, ← ofAdd_neg, ← map_pow, ← ofAdd_nsmul,
    ← map_mul, ← ofAdd_add]
  rw [← nsmul_add, add_comm (d.frozenDividedColumn k)⁻,
    ← (sub_eq_iff_eq_add.mp (posPart_sub_negPart (d.frozenDividedColumn k)))]

/-- The dilation in the smaller matrix includes exactly the shift of the frozen column. -/
theorem dilationFactor_absorbFrozen_polynomial {k j : K} (hj : j ≠ k) :
    (d.absorbFrozen.polynomial k).dilationFactor (d.absorbFrozen.dividedColumn j (row k)) =
      zMon (Multiplicative.ofAdd
        ((d.mutation c k).frozenDividedColumn j - d.frozenDividedColumn j)) *
        Units.map (MonoidWithZeroHom.toMonoidHom φ)
          ((d.polynomial k).dilationFactor (d.dividedColumn j (Sum.inl (row k)))) := by
  rw [frozenDividedColumn_mutation_of_ne d hj]
  simp only [dividedColumn_absorbFrozen, ExchangePolynomial.dilationFactor_def,
    leadingUnit_absorbFrozen_polynomial, constantUnit_absorbFrozen_polynomial,
    mul_zpow, mul_inv_rev, map_mul, map_inv, map_zpow]
  rw [add_sub_assoc, add_sub_cancel_left, sub_eq_add_neg, ofAdd_add, ofAdd_neg, ofAdd_zsmul,
    ofAdd_zsmul]
  simp only [map_mul, map_inv, map_zpow]
  rw [mul_comm (_⁻¹) (_⁻¹), mul_mul_mul_comm]

/-- In a direction other than the selected one, absorption after mutation differs from scalar
mutation after absorption by the monomial measuring the change in the negative frozen exponent. -/
theorem absorbFrozen_mutation_polynomial_of_ne {k j : K} (hj : j ≠ k) :
    (d.mutation c k).absorbFrozen.polynomial j =
      ((d.absorbFrozen.mutation cL k).polynomial j).scale
        (zMon (Multiplicative.ofAdd ((d.polynomial j).degree •
          (((d.mutation c k).frozenDividedColumn j)⁻ - (d.frozenDividedColumn j)⁻)))) := by
  rw [mutation_polynomial, mutatedPolynomial_of_ne _ _ hj, CoefficientSystem.trivial_normalize,
    dilationFactor_absorbFrozen_polynomial d hj]
  simp only [absorbFrozen_polynomial, mutation_polynomial, mutatedPolynomial_of_ne _ _ hj,
    CoefficientSystem.trivial_normalize, ExchangePolynomial.map_dilate,
    ExchangePolynomial.degree_dilate, ExchangePolynomial.dilate_scale,
    ExchangePolynomial.dilate_dilate, ExchangePolynomial.scale_scale]
  simp only [← map_mul, ← ofAdd_add, nsmul_sub, sub_add_cancel,
    Function.Embedding.trans_apply, Function.Embedding.inl_apply]
  congr 2
  rw [mul_right_comm, ← map_mul, ← ofAdd_add, sub_add_cancel]

end Mutation

end TauCeti.ExchangeData
