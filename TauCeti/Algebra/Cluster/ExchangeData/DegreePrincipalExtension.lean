/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeData.Basic
public import TauCeti.Algebra.Cluster.ExchangeMatrix.PrincipalDegrees
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Rank

/-!
# Degree-principal extensions of exchange data

Adjoining a frozen row for every mutable direction, with the exchange degrees on the
new diagonal block, gives independent columns while preserving column divisibility.
Deleting the added rows commutes with polynomial mutation and recovers the original
exchange data.
-/

public section

namespace TauCeti.ExchangeData

variable {𝕂 R I K : Type*} [CommMonoidWithZero 𝕂] {row : K ↪ I}
  [CommSemiring R] {c : CoefficientSystem 𝕂 R} [DecidableEq K]

/-- Append the diagonal block of exchange degrees as frozen rows on a second copy of the
mutable label set. -/
def degreePrincipalExtension (d : ExchangeData 𝕂 row) :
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

/-- The degree-principal extension keeps the exchange polynomials. -/
@[simp]
theorem degreePrincipalExtension_polynomial (d : ExchangeData 𝕂 row) :
    d.degreePrincipalExtension.polynomial = d.polynomial :=
  (rfl)

/-- The degree-principal extension keeps the original matrix above the new diagonal block. -/
@[simp]
theorem degreePrincipalExtension_matrix (d : ExchangeData 𝕂 row) :
    d.degreePrincipalExtension.exchange.matrix = Matrix.fromRows d.exchange.matrix
      (Matrix.diagonal fun k ↦ ((d.polynomial k).degree : ℤ)) :=
  (rfl)

/-- Each original row of the degree-principal extension agrees with the original matrix. -/
@[simp]
theorem degreePrincipalExtension_matrix_inl (d : ExchangeData 𝕂 row) (i : I) (k : K) :
    d.degreePrincipalExtension.exchange.matrix (Sum.inl i) k = d.exchange.matrix i k :=
  (rfl)

/-- Each new frozen row has the corresponding exchange degree on its diagonal. -/
@[simp]
theorem degreePrincipalExtension_matrix_inr (d : ExchangeData 𝕂 row) (i k : K) :
    d.degreePrincipalExtension.exchange.matrix (Sum.inr i) k =
      Matrix.diagonal (fun j ↦ ((d.polynomial j).degree : ℤ)) i k :=
  (rfl)

/-- The degree-principal extension keeps the original exchange symmetrizer. -/
@[simp]
theorem degreePrincipalExtension_symmetrizer (d : ExchangeData 𝕂 row) :
    d.degreePrincipalExtension.exchange.symmetrizer = d.exchange.symmetrizer :=
  (rfl)

/-- Forgetting the added frozen rows recovers the original data. -/
@[simp]
theorem restrictRows_degreePrincipalExtension (d : ExchangeData 𝕂 row) :
    (d.degreePrincipalExtension).restrictRows Function.Embedding.inl = d := by
  ext : 1
  · ext : 1
    · ext i k
      simp [ExchangeMatrix.submatrix_matrix]
    · rw [restrictRows_exchange, ExchangeMatrix.submatrix_symmetrizer]
      simp
  · simp

/-- The frozen diagonal gives rationally independent columns, even when the original
extended exchange matrix has zero or dependent columns. -/
theorem linearIndependent_degreePrincipalExtension (d : ExchangeData 𝕂 row) :
    LinearIndependent ℚ (d.degreePrincipalExtension.exchange.matrix.map ((↑) : ℤ → ℚ)).col := by
  let e : K ⊕ K → I ⊕ K := Sum.map row id
  apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ e)
  convert d.exchange.principal.linearIndependent_degreePrincipalExtension
    (fun k ↦ ((d.polynomial k).degree : ℤ))
    (R := ℚ) (fun k ↦ IsRegular.right (isRegular_iff_ne_zero.mpr
      (by exact_mod_cast d.degree_ne_zero_int k))) using 1
  ext k (i | i) <;>
    simp [e, LinearMap.funLeft_apply, ExchangeMatrix.principal_matrix]

/-- Rational column independence of the degree-principal extension persists along all words. -/
theorem linearIndependent_mutationWord_degreePrincipalExtension [DecidableEq I] [Finite I]
    (d : ExchangeData 𝕂 row) (w : List K) :
    LinearIndependent ℚ
      (((d.degreePrincipalExtension.mutationWord c w).exchange.matrix).map ((↑) : ℤ → ℚ)).col := by
  let : Finite K := Finite.of_injective row row.injective
  rw [mutationWord_exchange, ExchangeMatrix.mutationWord_matrix,
    ExchangeMatrix.linearIndependent_col_matrixMutationWord_iff]
  exact d.linearIndependent_degreePrincipalExtension

end TauCeti.ExchangeData
