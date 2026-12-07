/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeData.Normalized
public import TauCeti.Algebra.Cluster.YSeed.Word

/-!
# Normalized binomial mutation and Y-seeds

Polynomial mutation and finite mutation words on normalized binomial exchange data
(`ExchangeData.ofNormalizedBinomials`) transport to extended exchange matrix mutation together with
principal-block `YSeed` mutation, both forward on `ofNormalizedBinomials` and backward through
`ExchangeData.normalizedBinomialEquiv`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, J. Amer. Math. Soc. 15 (2002), §5.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007), §2.
-/

public section

namespace TauCeti.ExchangeData

open CoefficientSemifield CoefficientSystem ExchangePolynomial

variable {P R I K : Type*} [CoefficientSemifield P] [CommSemiring R] {row : K ↪ I}
  [DecidableEq I] [DecidableEq K] (B : ExchangeMatrix row) (φ : P →* Rˣ) (y : K → P)

/-- Polynomial mutation on normalized binomials is extended matrix mutation together with
Y-seed mutation in the principal block. -/
theorem mutation_ofNormalizedBinomials (k : K) :
    (ofNormalizedBinomials B y).mutation (ofCoefficientSemifield φ) k =
      ofNormalizedBinomials (B.mutation k) ((YSeed.mk y B.principal).mutation k).coefficient := by
  refine ExchangeData.ext (by simp) (funext fun j ↦ ?_)
  rw [mutation_polynomial]
  obtain rfl | hj := eq_or_ne j k
  · rw [mutatedPolynomial_self, ofNormalizedBinomials_polynomial_eq_normalize φ,
      ofNormalizedBinomials_polynomial_eq_normalize φ, YSeed.mutation_coefficient_self]
    simp
  · rw [mutatedPolynomial_of_ne _ _ hj, ofNormalizedBinomials_dividedColumn,
      ofNormalizedBinomials_polynomial_eq_normalize φ,
      ofNormalizedBinomials_polynomial_eq_normalize φ,
      ofNormalizedBinomials_polynomial_eq_normalize φ,
      dilationFactor_normalize_ofCoefficientSemifield_binomial,
      normalize_dilate_normalize_ofSemifield_binomial, YSeed.mutation_coefficient_of_ne _ hj]
    simp [ExchangeMatrix.principal_matrix, map_mul, mul_left_comm, mul_comm]

/-- Along any finite mutation word, the extended matrix and the principal-block Y-seed
recover the resulting normalized exchange data. -/
theorem mutationWord_ofNormalizedBinomials (w : List K) :
    (ofNormalizedBinomials B y).mutationWord (ofCoefficientSemifield φ) w =
      ofNormalizedBinomials (B.mutationWord w)
        ((YSeed.mk y B.principal).mutationWord w).coefficient := by
  induction w generalizing B y with
  | nil => simp
  | cons k w ih =>
    rw [mutationWord_cons, mutation_ofNormalizedBinomials, ih, ExchangeMatrix.mutationWord_cons,
      YSeed.mutationWord_cons]
    have hstep : YSeed.mk ((YSeed.mk y B.principal).mutation k).coefficient
        (B.mutation k).principal = (YSeed.mk y B.principal).mutation k :=
      YSeed.ext rfl (by simp)
    rw [hstep]

/-- Reading coefficients back after mutating arbitrary normalized degree-one data gives the
mutated extended matrix and the principal-block Y-seed mutation of the extracted coefficients. -/
theorem normalizedBinomialEquiv_symm_mutation
    (d : {d : ExchangeData (WithZero P) row //
      d.IsNormalized (ofCoefficientSemifield φ) ∧ ∀ k, (d.polynomial k).degree = 1}) (k : K) :
    (normalizedBinomialEquiv φ).symm
        ⟨d.val.mutation (ofCoefficientSemifield φ) k,
          d.property.1.mutation k,
          fun j ↦ by simp [d.property.2 j]⟩ =
      (d.val.exchange.mutation k,
        ((YSeed.mk ((normalizedBinomialEquiv φ).symm d).2
          d.val.exchange.principal).mutation k).coefficient) := by
  obtain ⟨⟨B, y⟩, rfl⟩ := (normalizedBinomialEquiv φ).surjective d
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  simpa only [coe_normalizedBinomialEquiv_apply, Equiv.symm_apply_apply,
    ofNormalizedBinomials_exchange] using mutation_ofNormalizedBinomials B φ y k

/-- Reading coefficients back after a finite mutation word on arbitrary normalized degree-one
data gives the word-mutated extended matrix and the principal-block Y-seed word mutation of the
extracted coefficients. -/
theorem normalizedBinomialEquiv_symm_mutationWord
    (d : {d : ExchangeData (WithZero P) row //
      d.IsNormalized (ofCoefficientSemifield φ) ∧ ∀ k, (d.polynomial k).degree = 1})
    (w : List K) :
    (normalizedBinomialEquiv φ).symm
        ⟨d.val.mutationWord (ofCoefficientSemifield φ) w,
          d.property.1.mutationWord w,
          fun j ↦ by simp [d.property.2 j]⟩ =
      (d.val.exchange.mutationWord w,
        ((YSeed.mk ((normalizedBinomialEquiv φ).symm d).2
          d.val.exchange.principal).mutationWord w).coefficient) := by
  obtain ⟨⟨B, y⟩, rfl⟩ := (normalizedBinomialEquiv φ).surjective d
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  simpa only [coe_normalizedBinomialEquiv_apply, Equiv.symm_apply_apply,
    ofNormalizedBinomials_exchange] using mutationWord_ofNormalizedBinomials B φ y w

end TauCeti.ExchangeData
