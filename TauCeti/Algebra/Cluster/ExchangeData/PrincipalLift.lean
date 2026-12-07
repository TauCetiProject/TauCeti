/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeData.Numerator
public import TauCeti.Algebra.Cluster.ExchangeMatrix.PrincipalDegrees
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Rank

/-!
# Central principal lifts of exchange data

Adjoining a frozen row for every mutable direction, with the exchange degrees on the
new diagonal block, gives independent columns while preserving column divisibility.
Deleting the added rows commutes with polynomial mutation, including the dilation
and normalization of coefficients.
-/

public section

namespace TauCeti.ExchangeData

variable {𝕂 R I I' K : Type*} [CommMonoidWithZero 𝕂] {row : K ↪ I}
  [CommSemiring R] {c : CoefficientSystem 𝕂 R}

variable (e : I ↪ I') in
/-- Restrict the rows of an exchange datum along an embedding containing all mutable rows.
The coefficients and column labels are unchanged. -/
def restrictRows (d : ExchangeData 𝕂 (row.trans e)) : ExchangeData 𝕂 row where
  exchange := d.exchange.submatrix e id (by intro k; simp)
  polynomial := d.polynomial
  degree_dvd i k := by
    simpa only [ExchangeMatrix.submatrix_matrix, Matrix.submatrix_apply, id_eq] using
      d.degree_dvd (e i) k

/-- Row restriction takes the corresponding submatrix. -/
@[simp]
theorem restrictRows_exchange (e : I ↪ I') (d : ExchangeData 𝕂 (row.trans e)) :
    (d.restrictRows e).exchange = d.exchange.submatrix e id (by intro k; simp) :=
  (rfl)

/-- Row restriction leaves the exchange polynomials unchanged. -/
@[simp]
theorem restrictRows_polynomial (e : I ↪ I') (d : ExchangeData 𝕂 (row.trans e)) :
    (d.restrictRows e).polynomial = d.polynomial :=
  (rfl)

/-- Dividing columns commutes with row restriction. -/
@[simp]
theorem restrictRows_dividedColumn (e : I ↪ I') (d : ExchangeData 𝕂 (row.trans e))
    (k : K) (i : I) : (d.restrictRows e).dividedColumn k i = d.dividedColumn k (e i) := by
  simp [dividedColumn_def, ExchangeMatrix.submatrix_matrix]

/-- Restricting an exchange exponent to the retained rows gives the exponent of the restricted
datum. -/
@[simp]
theorem comapDomain_exchangeExponent_restrictRows [Finite I] [Finite I']
    (e : I ↪ I') (d : ExchangeData 𝕂 (row.trans e)) (k : K) (l : ℕ) :
    Finsupp.comapDomain e (d.exchangeExponent k l) e.injective.injOn =
      (d.restrictRows e).exchangeExponent k l := by
  classical
  ext i
  simp only [Finsupp.comapDomain_apply, exchangeExponent_apply,
    restrictRows_dividedColumn, restrictRows_polynomial, Function.Embedding.trans_apply,
    e.injective.eq_iff]

section Mutation

variable [DecidableEq I] [DecidableEq I'] [DecidableEq K]

/-- Restricting rows which retain every mutable row commutes with polynomial mutation. -/
@[simp]
theorem restrictRows_mutation (e : I ↪ I') (d : ExchangeData 𝕂 (row.trans e)) (k : K) :
    (d.mutation c k).restrictRows e = (d.restrictRows e).mutation c k := by
  ext : 1
  · simpa only [restrictRows_exchange, mutation_exchange, id_eq] using
      d.exchange.submatrix_mutation (g := id) e.injective (by intro k; simp) k
  · funext j
    obtain rfl | hj := eq_or_ne j k
    · simp
    · simp [mutatedPolynomial_of_ne _ _ hj]

/-- The upper blocks of all mutated exchange data can be computed without the added frozen
rows. -/
@[simp]
theorem restrictRows_mutationWord (e : I ↪ I') (d : ExchangeData 𝕂 (row.trans e))
    (w : List K) :
    (d.mutationWord c w).restrictRows e = (d.restrictRows e).mutationWord c w := by
  induction w generalizing d with
  | nil => simp
  | cons k w ih => simp only [mutationWord_cons, ih, restrictRows_mutation]

end Mutation

variable [DecidableEq K]

/-- Append the diagonal block of exchange degrees as frozen rows on a second copy of the
mutable label set. -/
def centralPrincipalLift (d : ExchangeData 𝕂 row) :
    ExchangeData 𝕂 (row.trans (Function.Embedding.inl : I ↪ I ⊕ K)) where
  exchange :=
    { matrix := Matrix.fromRows d.exchange.matrix
        (Matrix.diagonal fun k ↦ ((d.polynomial k).degree : ℤ))
      symmetrizer := d.exchange.symmetrizer
      isSkewSymmetrizer := d.exchange.isSkewSymmetrizer }
  polynomial := d.polynomial
  degree_dvd i k := by
    cases i with
    | inl i => exact d.degree_dvd i k
    | inr i => by_cases h : i = k <;> simp [h]

/-- The principal lift keeps the exchange polynomials. -/
@[simp]
theorem centralPrincipalLift_polynomial (d : ExchangeData 𝕂 row) :
    d.centralPrincipalLift.polynomial = d.polynomial :=
  (rfl)

/-- The principal lift keeps the original matrix above the new diagonal block. -/
theorem centralPrincipalLift_matrix (d : ExchangeData 𝕂 row) :
    d.centralPrincipalLift.exchange.matrix = Matrix.fromRows d.exchange.matrix
      (Matrix.diagonal fun k ↦ ((d.polynomial k).degree : ℤ)) :=
  (rfl)

/-- Each new frozen row has the corresponding exchange degree on its diagonal. -/
@[simp]
theorem centralPrincipalLift_matrix_inr (d : ExchangeData 𝕂 row) (i k : K) :
    d.centralPrincipalLift.exchange.matrix (Sum.inr i) k =
      Matrix.diagonal (fun j ↦ ((d.polynomial j).degree : ℤ)) i k :=
  (rfl)

/-- Forgetting the added frozen rows recovers the original data. -/
@[simp]
theorem restrictRows_centralPrincipalLift (d : ExchangeData 𝕂 row) :
    (d.centralPrincipalLift).restrictRows Function.Embedding.inl = d := by
  ext : 1
  · ext : 1
    · ext i k
      simp [ExchangeMatrix.submatrix_matrix, centralPrincipalLift_matrix]
    · rw [restrictRows_exchange, ExchangeMatrix.submatrix_symmetrizer]
      rfl
  · rfl

/-- The frozen diagonal gives rationally independent columns, even when the original
extended exchange matrix has zero or dependent columns. -/
theorem linearIndependent_centralPrincipalLift (d : ExchangeData 𝕂 row) :
    LinearIndependent ℚ (d.centralPrincipalLift.exchange.matrix.map ((↑) : ℤ → ℚ)).col := by
  let e : K ⊕ K → I ⊕ K := Sum.map row id
  apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ e)
  convert d.exchange.principal.linearIndependent_degreePrincipalExtension
    (fun k ↦ ((d.polynomial k).degree : ℤ))
    (R := ℚ) (fun k ↦ IsRegular.right (isRegular_iff_ne_zero.mpr
      (by exact_mod_cast d.degree_ne_zero_int k))) using 1
  ext k (i | i) <;>
    simp [e, LinearMap.funLeft_apply, centralPrincipalLift_matrix, ExchangeMatrix.principal_matrix]

/-- Rational column independence of the central principal lift persists along all words. -/
theorem linearIndependent_mutationWord_centralPrincipalLift [DecidableEq I] [Finite I]
    (d : ExchangeData 𝕂 row) (w : List K) :
    LinearIndependent ℚ
      (((d.centralPrincipalLift.mutationWord c w).exchange.matrix).map ((↑) : ℤ → ℚ)).col := by
  let : Finite K := Finite.of_injective row row.injective
  rw [mutationWord_exchange, ExchangeMatrix.mutationWord_matrix,
    ExchangeMatrix.linearIndependent_col_matrixMutationWord_iff]
  exact d.linearIndependent_centralPrincipalLift

end TauCeti.ExchangeData
