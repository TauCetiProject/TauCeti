/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.CoefficientSystem.Normalized
public import TauCeti.Algebra.Cluster.ExchangeData.Numerator
public import TauCeti.Algebra.Cluster.YSeed.Word

/-!
# Normalized binomial exchange data and Y-seeds

Degree-one exchange data for the normalized coefficient system are equivalent to an extended
exchange matrix and a coefficient in the semifield at each mutable index. The coefficient is
recovered as the ratio of the linear and constant coefficients of the polynomial before applying
the scalar realization. Under polynomial mutation the extended matrix mutates, and the coefficient
family mutates as a Y-seed with the principal block. This identification also intertwines
relabeling and finite mutation words.

The corresponding formal Laurent numerator is the sum of the negative-column monomial and the
coefficient times the positive-column monomial, scaled by the realized inverse of the auxiliary sum
of the coefficient and one.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, J. Amer. Math. Soc. 15 (2002), §5.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007), §2.
-/

public section

namespace TauCeti.ExchangeData

open CoefficientSemifield CoefficientSystem ExchangePolynomial

variable {P R I K : Type*} [CoefficientSemifield P] [CommSemiring R] {row : K ↪ I}

/-- Attach the normalized binomial `(y_k + 1)⁻¹ (1 + y_k T)` to each mutable column of `B`.
The auxiliary addition is taken in `P`. -/
noncomputable def ofNormalizedBinomials (B : ExchangeMatrix row) (φ : P →* Rˣ) (y : K → P) :
    ExchangeData (WithZero P) row where
  exchange := B
  polynomial k :=
    (ofCoefficientSemifield φ).normalize (binomial (unitsWithZeroRingEquiv.symm (y k)))
  degree_dvd _ _ := by simp

variable (B : ExchangeMatrix row) (φ : P →* Rˣ) (y : K → P)

@[simp] theorem ofNormalizedBinomials_exchange : (ofNormalizedBinomials B φ y).exchange = B :=
  (rfl)

@[simp] theorem ofNormalizedBinomials_polynomial (k : K) :
    (ofNormalizedBinomials B φ y).polynomial k =
      (ofCoefficientSemifield φ).normalize (binomial (unitsWithZeroRingEquiv.symm (y k))) :=
  (rfl)

@[simp] theorem isNormalized_ofNormalizedBinomials :
    (ofNormalizedBinomials B φ y).IsNormalized (ofCoefficientSemifield φ) :=
  isNormalized_iff.mpr fun _ ↦ isNormalized_normalize _ _

@[simp] theorem ofNormalizedBinomials_dividedColumn (k : K) (i : I) :
    (ofNormalizedBinomials B φ y).dividedColumn k i = B.matrix i k := by
  simp [dividedColumn_def]

/-- Every normalized degree-one state is uniquely specified by its extended exchange matrix and
its coefficient family in `P`. Its coefficients are recovered without applying `φ`. -/
noncomputable def normalizedBinomialEquiv :
    ExchangeMatrix row × (K → P) ≃
      {d : ExchangeData (WithZero P) row //
        d.IsNormalized (ofCoefficientSemifield φ) ∧ ∀ k, (d.polynomial k).degree = 1} :=
  let e := unitsWithZeroRingEquiv.toEquiv.symm.trans
    (ofSemifieldBinomialEquiv (WithZero.lift' ((Units.coeHom R).comp φ)))
  { toFun := fun p ↦ ⟨ofNormalizedBinomials p.1 φ p.2,
      isNormalized_ofNormalizedBinomials p.1 φ p.2, fun _ ↦ by simp⟩
    invFun := fun d ↦ (d.val.exchange, fun k ↦ e.symm
      ⟨d.val.polynomial k, d.property.1.apply k, d.property.2 k⟩)
    left_inv := by
      intro p
      refine Prod.ext rfl (funext fun k ↦ (congrArg e.symm ?_).trans (e.symm_apply_apply (p.2 k)))
      apply Subtype.ext
      simp [e]
    right_inv := by
      intro d
      refine Subtype.ext <| ExchangeData.ext rfl <| funext fun k ↦ ?_
      let H : {H : ExchangePolynomial (WithZero P) //
          (ofCoefficientSemifield φ).IsNormalized H ∧ H.degree = 1} :=
        ⟨d.val.polynomial k, d.property.1.apply k, d.property.2 k⟩
      have h := congrArg Subtype.val (e.apply_symm_apply H)
      simp only [e, Equiv.trans_apply, coe_ofSemifieldBinomialEquiv_apply] at h
      rw [ofNormalizedBinomials_polynomial]
      exact h }

@[simp] theorem coe_normalizedBinomialEquiv_apply (p : ExchangeMatrix row × (K → P)) :
    ((normalizedBinomialEquiv φ p) : ExchangeData (WithZero P) row) =
      ofNormalizedBinomials p.1 φ p.2 :=
  (rfl)

@[simp] theorem normalizedBinomialEquiv_symm_fst
    (d : {d : ExchangeData (WithZero P) row //
      d.IsNormalized (ofCoefficientSemifield φ) ∧ ∀ k, (d.polynomial k).degree = 1}) :
    ((normalizedBinomialEquiv φ).symm d).1 = d.val.exchange :=
  (rfl)

/-- Reading the coefficient of a normalized binomial divides its leading coefficient by
its constant coefficient, using the original coefficient semifield. -/
theorem normalizedBinomialEquiv_symm_snd
    (d : {d : ExchangeData (WithZero P) row //
      d.IsNormalized (ofCoefficientSemifield φ) ∧ ∀ k, (d.polynomial k).degree = 1}) (k : K) :
    ((normalizedBinomialEquiv φ).symm d).2 k =
      unitsWithZeroRingEquiv
        ((d.val.polynomial k).leadingUnit / (d.val.polynomial k).constantUnit) := by
  simp [normalizedBinomialEquiv]

/-- Compatible relabeling of normalized binomial data relabels the extended matrix and coefficients
together. -/
@[simp] theorem reindex_ofNormalizedBinomials {I' K' : Type*} {row' : K' ↪ I'}
    (eI : I ≃ I') (eK : K ≃ K') (h : ∀ k, eI (row k) = row' (eK k)) :
    reindex eI eK h (ofNormalizedBinomials B φ y) =
      ofNormalizedBinomials (ExchangeMatrix.reindex eI eK h B) φ (y ∘ eK.symm) := by
  exact ExchangeData.ext (by simp) (funext fun k ↦ by simp)

/-- Polynomial mutation on normalized binomials is extended matrix mutation together with
Y-seed mutation in the principal block. -/
theorem mutation_ofNormalizedBinomials [DecidableEq I] [DecidableEq K] (k : K) :
    (ofNormalizedBinomials B φ y).mutation (ofCoefficientSemifield φ) k =
      ofNormalizedBinomials (B.mutation k) φ ((YSeed.mk y B.principal).mutation k).coefficient := by
  refine ExchangeData.ext (mutation_exchange ..) (funext fun j ↦ ?_)
  rw [mutation_polynomial, ofNormalizedBinomials_polynomial]
  obtain rfl | hj := eq_or_ne j k
  · rw [mutatedPolynomial_self, ofNormalizedBinomials_polynomial, YSeed.mutation_coefficient_self]
    simp
  · rw [mutatedPolynomial_of_ne _ _ hj, ofNormalizedBinomials_dividedColumn,
      ofNormalizedBinomials_polynomial, ofNormalizedBinomials_polynomial,
      dilationFactor_normalize_ofCoefficientSemifield_binomial,
      normalize_dilate_normalize_ofSemifield_binomial, YSeed.mutation_coefficient_of_ne _ hj]
    simp [ExchangeMatrix.principal_matrix, map_mul, mul_left_comm, mul_comm]

/-- Along any finite mutation word, the extended matrix and the principal-block Y-seed
recover the resulting normalized exchange data. -/
theorem mutationWord_ofNormalizedBinomials [DecidableEq I] [DecidableEq K] (w : List K) :
    (ofNormalizedBinomials B φ y).mutationWord (ofCoefficientSemifield φ) w =
      ofNormalizedBinomials (B.mutationWord w) φ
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

/-- The normalized binomial exchange numerator uses the realized coefficient and the realized
inverse normalizer from `P`, with the two monomials of the extended column. -/
theorem exchangeNumerator_ofNormalizedBinomials [Finite I] (k : K) :
    (ofNormalizedBinomials B φ y).exchangeNumerator (ofCoefficientSemifield φ) k =
      (φ (y k + 1)⁻¹ : R) •
        ((φ (y k) : R) • (ofNormalizedBinomials B φ y).posMonomial R k +
          (ofNormalizedBinomials B φ y).negMonomial R k) := by
  rw [exchangeNumerator_def]
  simp only [ofNormalizedBinomials_polynomial, degree_normalize, degree_binomial,
    Finset.sum_range_succ, Finset.sum_range_zero, add_zero, coeff_normalize,
    normalizer_ofCoefficientSemifield_binomial, val_unitsWithZeroRingEquiv_symm_apply,
    coeff_binomial_zero, coeff_binomial_one, map_one, mul_one, map_mul,
    ofCoefficientSemifield, ofSemifield_toScalar, WithZero.lift'_coe, MonoidHom.coe_comp,
    Function.comp_apply, Units.coeHom_apply, pow_zero, pow_one, one_mul, Nat.reduceSub,
    smul_add, smul_smul, add_comm]

/-- On setting the two monomials to one, the numerator has scalar value
`φ((y_k + 1)⁻¹) (φ(y_k) + 1)`, with the first sum taken in `P` and the second in `R`. -/
theorem valueAtOne_ofNormalizedBinomials (k : K) :
    (ofNormalizedBinomials B φ y).valueAtOne (ofCoefficientSemifield φ) k =
      (φ (y k + 1)⁻¹ : R) * ((φ (y k) : R) + 1) := by
  rw [valueAtOne_def]
  simp only [ofNormalizedBinomials_polynomial, degree_normalize, degree_binomial,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_normalize,
    normalizer_ofCoefficientSemifield_binomial, val_unitsWithZeroRingEquiv_symm_apply,
    coeff_binomial_zero, coeff_binomial_one, map_one, mul_one, map_mul,
    ofCoefficientSemifield, ofSemifield_toScalar, WithZero.lift'_coe, MonoidHom.coe_comp,
    Function.comp_apply, Units.coeHom_apply, mul_add, add_comm]

/-- Regularity of the scalar numerator on a zero column is exactly regularity of
`φ(y_k) + 1` in the realized scalar semiring. -/
theorem isRegular_valueAtOne_ofNormalizedBinomials_iff (k : K) :
    IsRegular ((ofNormalizedBinomials B φ y).valueAtOne (ofCoefficientSemifield φ) k) ↔
      IsRegular ((φ (y k) : R) + 1) := by
  rw [valueAtOne_ofNormalizedBinomials, isRegular_mul_iff]
  exact and_iff_right (φ (y k + 1)⁻¹).isRegular

end TauCeti.ExchangeData
