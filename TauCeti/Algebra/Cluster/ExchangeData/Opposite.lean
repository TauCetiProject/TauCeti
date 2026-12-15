/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeData.Numerator

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Opposite exchange data

Negating an extended exchange matrix reverses the positive and negative parts of each
divided column. Reversing the exchange polynomials at the same time preserves the exchange
terms up to their order. Scalar-system mutation commutes with the matrix negation, while
the polynomial comparison has a unit factor coming from reversal of the dilation.
-/

public section

namespace TauCeti.ExchangeData

variable {𝕂 I K : Type*} [CommMonoidWithZero 𝕂] {row : K ↪ I}

/-- Negate the extended exchange matrix and reverse each exchange polynomial. -/
noncomputable def opposite (d : ExchangeData 𝕂 row) : ExchangeData 𝕂 row where
  exchange :=
    { matrix := -d.exchange.matrix
      symmetrizer := d.exchange.symmetrizer
      isSkewSymmetrizer := d.exchange.isSkewSymmetrizer.neg }
  polynomial k := (d.polynomial k).reverse
  degree_dvd i k := by simpa using d.degree_dvd i k

@[simp]
theorem opposite_matrix (d : ExchangeData 𝕂 row) :
    d.opposite.exchange.matrix = -d.exchange.matrix := (rfl)

@[simp]
theorem opposite_symmetrizer (d : ExchangeData 𝕂 row) :
    d.opposite.exchange.symmetrizer = d.exchange.symmetrizer := (rfl)

@[simp]
theorem opposite_polynomial (d : ExchangeData 𝕂 row) (k : K) :
    d.opposite.polynomial k = (d.polynomial k).reverse := (rfl)

/-- Negating the matrix and reversing all the polynomials twice recovers the data. -/
@[simp]
theorem opposite_opposite (d : ExchangeData 𝕂 row) : d.opposite.opposite = d := by
  apply ExchangeData.ext
  · exact ExchangeMatrix.ext (by simp) (by simp)
  · funext k
    simp

@[simp]
theorem dividedColumn_opposite (d : ExchangeData 𝕂 row) (k : K) (i : I) :
    d.opposite.dividedColumn k i = -d.dividedColumn k i := by
  apply (mul_right_inj' (d.degree_ne_zero_int k)).mp
  simpa only [mul_neg, mul_dividedColumn, opposite_polynomial,
    ExchangePolynomial.degree_reverse, opposite_matrix, Matrix.neg_apply] using
    d.opposite.mul_dividedColumn k i

/-- Opposite data reverse the order of the exponents in each exchange sum. -/
theorem exchangeExponent_opposite [Finite I] (d : ExchangeData 𝕂 row)
    {k : K} {l : ℕ} (hl : l ≤ (d.polynomial k).degree) :
    d.opposite.exchangeExponent k l = d.exchangeExponent k ((d.polynomial k).degree - l) := by
  ext i
  classical
  by_cases hi : i = row k <;>
    simp [hi, exchangeExponent_apply_of_ne, posPart_neg, negPart_neg, Nat.sub_sub_self hl, add_comm]

/-- The unit factor introduced in direction `j` when reversing exchange data before mutating
at `k`: the inverse `(d.polynomial j).degree`-th power of the propagation factor from `k` to
`j`. -/
noncomputable def reversalUnit (d : ExchangeData 𝕂 row) (k j : K) : 𝕂ˣ :=
  ((d.polynomial k).dilationFactor (d.dividedColumn j (row k)) ^ (d.polynomial j).degree)⁻¹

theorem reversalUnit_def (d : ExchangeData 𝕂 row) (k j : K) :
    d.reversalUnit k j =
      ((d.polynomial k).dilationFactor (d.dividedColumn j (row k)) ^
        (d.polynomial j).degree)⁻¹ :=
  (rfl)

@[simp]
theorem reversalUnit_self (d : ExchangeData 𝕂 row) (k : K) : d.reversalUnit k k = 1 := by
  simp [reversalUnit_def]

@[simp]
theorem reversalUnit_opposite (d : ExchangeData 𝕂 row) (k j : K) :
    d.opposite.reversalUnit k j = (d.reversalUnit k j)⁻¹ := by
  simp [reversalUnit_def]

/-- An endpoint-one exchange polynomial produces trivial reversal units in every direction. -/
theorem reversalUnit_of_isEndpointOne (d : ExchangeData 𝕂 row) {k : K}
    (hk : (d.polynomial k).IsEndpointOne) (j : K) : d.reversalUnit k j = 1 := by
  simp [reversalUnit_def, hk.dilationFactor]

variable {R : Type*} [CommSemiring R] {c : CoefficientSystem 𝕂 R}

/-- Reversal preserves normalized exchange data. -/
protected theorem IsNormalized.opposite {d : ExchangeData 𝕂 row} (h : d.IsNormalized c) :
    d.opposite.IsNormalized c := by
  rw [isNormalized_iff]
  intro k
  simpa [CoefficientSystem.isNormalized_iff] using h.apply k

/-- Opposite data have the same scalar coefficient sum in each direction. -/
@[simp]
theorem valueAtOne_opposite (d : ExchangeData 𝕂 row) (k : K) :
    d.opposite.valueAtOne c k = d.valueAtOne c k := by
  simpa only [valueAtOne_def, opposite_polynomial, ExchangePolynomial.degree_reverse] using
    (d.polynomial k).sum_reverse_coeff c.toScalar

variable [DecidableEq I] [DecidableEq K]

/-- In the scalar system, reversing before mutating scales each unselected polynomial by
`d.reversalUnit k j`, the inverse degree power of the original dilation factor. -/
theorem mutation_opposite_polynomial_of_ne (d : ExchangeData R row) {k j : K} (hj : j ≠ k) :
    (d.opposite.mutation (CoefficientSystem.trivial R) k).polynomial j =
      ((d.mutation (CoefficientSystem.trivial R) k).opposite.polynomial j).scale
        (d.reversalUnit k j) := by
  simp [reversalUnit_def, mutatedPolynomial_of_ne _ _ hj, ExchangePolynomial.reverse_dilate]

/-- The two orders give equal scalar-system exchange data exactly when `d.reversalUnit k j = 1`
for every `j ≠ k`. -/
theorem mutation_opposite_eq_iff (d : ExchangeData R row) (k : K) :
    d.opposite.mutation (CoefficientSystem.trivial R) k =
      (d.mutation (CoefficientSystem.trivial R) k).opposite ↔
      ∀ j ≠ k, d.reversalUnit k j = 1 := by
  constructor
  · intro heq j hj
    have hp := congrArg (fun q : ExchangeData R row ↦ q.polynomial j) heq
    rw [d.mutation_opposite_polynomial_of_ne hj] at hp
    exact ExchangePolynomial.scale_right_injective _ (hp.trans
      (ExchangePolynomial.scale_one _).symm)
  · intro h
    apply ExchangeData.ext
    · exact ExchangeMatrix.ext (by simp) (by simp)
    · funext j
      obtain rfl | hj := eq_or_ne j k
      · simp
      · simp [mutation_opposite_polynomial_of_ne d hj, h j hj]

section Example

open Matrix

/-- Rank-two data with matrix entries $b_{01}=1$, $b_{10}=-1$ and polynomials
$1-T$ and $1+T$. -/
private def rankTwoData : ExchangeData ℤ (Function.Embedding.refl (Fin 2)) where
  exchange := ⟨!![0, 1; -1, 0], ![1, 1], ⟨by decide, by decide⟩⟩
  polynomial := ![ExchangePolynomial.binomial (-1), ExchangePolynomial.binary]
  degree_dvd _ k := by
    fin_cases k <;> simp

/-- The sign from reversing a dilation can be nontrivial, even for rank-two binomials. -/
example : rankTwoData.opposite.mutation (CoefficientSystem.trivial ℤ) 0 ≠
    (rankTwoData.mutation (CoefficientSystem.trivial ℤ) 0).opposite := by
  intro h
  have he := (rankTwoData.mutation_opposite_eq_iff 0).mp h 1 (by decide)
  have hH₀ : rankTwoData.polynomial 0 = ExchangePolynomial.binomial (-1) := rfl
  have hH₁ : rankTwoData.polynomial 1 = ExchangePolynomial.binary := rfl
  have hmatrix : rankTwoData.exchange.matrix 0 1 = 1 := by decide
  have hentry : rankTwoData.dividedColumn 1 0 = 1 := by
    simp [dividedColumn_def, hH₁, hmatrix]
  have hfactor :
      (rankTwoData.polynomial 0).dilationFactor (rankTwoData.dividedColumn 1 0) = -1 := by
    rw [hH₀, hentry, ExchangePolynomial.dilationFactor_of_nonneg _ (by decide : (0 : ℤ) ≤ 1)]
    simp
  simp [reversalUnit_def, hH₁, hfactor] at he

end Example

end TauCeti.ExchangeData
