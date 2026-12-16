/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.CoefficientSystem.Normalized
public import TauCeti.Algebra.Cluster.ExchangeData.Numerator

/-!
# Normalized binomial exchange data

Degree-one exchange data for the normalized coefficient system are equivalent to an extended
exchange matrix and a coefficient in the semifield at each mutable index. The constructor
`ofNormalizedBinomials` attaches the normalized binomial `(y_k + 1)⁻¹ (1 + y_k T)` to each
mutable column over `WithZero P`, independently of any scalar realization `φ`. Conversely,
`normalizedBinomialEquiv` identifies normalized degree-one exchange data with pairs `(B, y)`
by applying `CoefficientSystem.ofSemifieldBinomialEquiv` (composed with
`CoefficientSemifield.unitsWithZeroRingEquiv`) column by column, recovering each coefficient as
the ratio of the linear and constant coefficients of the polynomial before applying `φ`.

This identification intertwines compatible relabeling. The corresponding formal Laurent numerator
is the sum of the negative-column monomial and the coefficient times the positive-column monomial,
scaled by the realized inverse of the auxiliary sum of the coefficient and one, and `valueAtOne`
is that realized inverse times `φ(y_k) + 1`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, J. Amer. Math. Soc. 15 (2002), §5.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007), §2.
-/

public section

namespace TauCeti.ExchangeData

open CoefficientSemifield CoefficientSystem ExchangePolynomial

section Data

variable {P I K : Type*} [CoefficientSemifield P] {row : K ↪ I}

/-- Attach the normalized binomial `(y_k + 1)⁻¹ (1 + y_k T)` to each mutable column of `B`,
with the auxiliary addition taken in `P`, independently of any scalar realization. -/
noncomputable def ofNormalizedBinomials (B : ExchangeMatrix row) (y : K → P) :
    ExchangeData (WithZero P) row where
  exchange := B
  polynomial k :=
    (binomial (unitsWithZeroRingEquiv.symm (y k))).scale
      (unitsWithZeroRingEquiv.symm (y k + 1)⁻¹)
  degree_dvd _ _ := by simp

variable (B : ExchangeMatrix row) (y : K → P)

@[simp] theorem ofNormalizedBinomials_exchange : (ofNormalizedBinomials B y).exchange = B :=
  (rfl)

@[simp] theorem ofNormalizedBinomials_polynomial (k : K) :
    (ofNormalizedBinomials B y).polynomial k =
      (binomial (unitsWithZeroRingEquiv.symm (y k))).scale
        (unitsWithZeroRingEquiv.symm (y k + 1)⁻¹) :=
  (rfl)

@[simp] theorem ofNormalizedBinomials_dividedColumn (k : K) (i : I) :
    (ofNormalizedBinomials B y).dividedColumn k i = B.matrix i k := by
  simp [dividedColumn_def]

/-- Compatible relabeling of normalized binomial data relabels the extended matrix and coefficients
together. -/
@[simp] theorem reindex_ofNormalizedBinomials {I' K' : Type*} {row' : K' ↪ I'}
    (eI : I ≃ I') (eK : K ≃ K') (h : ∀ k, eI (row k) = row' (eK k)) :
    reindex eI eK h (ofNormalizedBinomials B y) =
      ofNormalizedBinomials (ExchangeMatrix.reindex eI eK h B) (y ∘ eK.symm) := by
  exact ExchangeData.ext (by simp) (funext fun k ↦ by simp)

/-- Mapping normalized binomial exchange data along a coefficient-semifield homomorphism maps the
coefficients pointwise. -/
@[simp] theorem map_ofNormalizedBinomials {Q : Type*} [CoefficientSemifield Q]
    (f : CoefficientSemifieldHom P Q) :
    (ofNormalizedBinomials B y).map f.withZeroMap.toMonoidWithZeroHom =
      ofNormalizedBinomials B (f ∘ y) := by
  refine ExchangeData.ext (by simp) (funext fun k ↦ ?_)
  simp only [map_polynomial, ofNormalizedBinomials_polynomial, ExchangePolynomial.map_scale,
    ExchangePolynomial.map_binomial]
  have hmap (a : P) :
      Units.map f.withZeroMap.toMonoidWithZeroHom.toMonoidHom (unitsWithZeroRingEquiv.symm a) =
        unitsWithZeroRingEquiv.symm (f a) :=
    Units.ext (by simp)
  rw [hmap, hmap, map_inv, map_add, map_one]
  simp only [Function.comp_apply]

end Data

section Realization

variable {P R I K : Type*} [CoefficientSemifield P] [CommSemiring R] {row : K ↪ I}
  (φ : P →* Rˣ)

/-- Each polynomial of `ofNormalizedBinomials B y` is the normalization of `1 + y_k T` in
`ofCoefficientSemifield φ`, independently of the scalar map `φ`. -/
theorem ofNormalizedBinomials_polynomial_eq_normalize (B : ExchangeMatrix row) (y : K → P)
    (k : K) :
    (ofNormalizedBinomials B y).polynomial k =
      (ofCoefficientSemifield φ).normalize
        (binomial (unitsWithZeroRingEquiv.symm (y k))) := by
  rw [ofNormalizedBinomials_polynomial, CoefficientSystem.normalize_def,
    normalizer_ofCoefficientSemifield_binomial]

@[simp] theorem isNormalized_ofNormalizedBinomials (B : ExchangeMatrix row) (y : K → P) :
    (ofNormalizedBinomials B y).IsNormalized (ofCoefficientSemifield φ) :=
  isNormalized_iff.mpr fun k ↦ by
    rw [ofNormalizedBinomials_polynomial_eq_normalize φ]
    exact (ofCoefficientSemifield φ).isNormalized_normalize _

/-- Every normalized degree-one state is uniquely specified by its extended exchange matrix and
its coefficient family in `P`. The equivalence applies `CoefficientSystem.ofSemifieldBinomialEquiv`
(composed with `CoefficientSemifield.unitsWithZeroRingEquiv`) column by column, recovering
coefficients without applying `φ`. -/
noncomputable def normalizedBinomialEquiv :
    ExchangeMatrix row × (K → P) ≃
      {d : ExchangeData (WithZero P) row //
        d.IsNormalized (ofCoefficientSemifield φ) ∧ ∀ k, (d.polynomial k).degree = 1} :=
  let e := unitsWithZeroRingEquiv.toEquiv.symm.trans
    (ofSemifieldBinomialEquiv (WithZero.lift' ((Units.coeHom R).comp φ)))
  ((Equiv.refl (ExchangeMatrix row)).prodCongr
      ((Equiv.piCongrRight fun _ ↦ e).trans Equiv.subtypePiEquivPi.symm)).trans
    { toFun := fun ⟨B, p⟩ ↦
        ⟨⟨B, p.val, fun _ k ↦ by simp [(p.property k).2]⟩,
          isNormalized_iff.mpr fun k ↦ (p.property k).1, fun k ↦ (p.property k).2⟩
      invFun := fun d ↦
        ⟨d.val.exchange,
          ⟨d.val.polynomial, fun k ↦ ⟨d.property.1.apply k, d.property.2 k⟩⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }

@[simp] theorem coe_normalizedBinomialEquiv_apply (p : ExchangeMatrix row × (K → P)) :
    ((normalizedBinomialEquiv φ p) : ExchangeData (WithZero P) row) =
      ofNormalizedBinomials p.1 p.2 :=
  ExchangeData.ext rfl <| funext fun k ↦ by
    simp [normalizedBinomialEquiv, Equiv.subtypePiEquivPi, CoefficientSystem.normalize_def]

@[simp] theorem normalizedBinomialEquiv_symm_fst
    (d : {d : ExchangeData (WithZero P) row //
      d.IsNormalized (ofCoefficientSemifield φ) ∧ ∀ k, (d.polynomial k).degree = 1}) :
    ((normalizedBinomialEquiv φ).symm d).1 = d.val.exchange :=
  (rfl)

/-- Reading the coefficient of a normalized binomial divides its leading coefficient by
its constant coefficient, using the original coefficient semifield. -/
@[simp] theorem normalizedBinomialEquiv_symm_snd
    (d : {d : ExchangeData (WithZero P) row //
      d.IsNormalized (ofCoefficientSemifield φ) ∧ ∀ k, (d.polynomial k).degree = 1}) (k : K) :
    ((normalizedBinomialEquiv φ).symm d).2 k =
      unitsWithZeroRingEquiv
        ((d.val.polynomial k).leadingUnit / (d.val.polynomial k).constantUnit) := by
  simp [normalizedBinomialEquiv, Equiv.subtypePiEquivPi, map_div]

/-- Reindexing normalized degree-one data relabels its extended matrix and extracted
coefficients together. -/
theorem normalizedBinomialEquiv_symm_reindex {I' K' : Type*} {row' : K' ↪ I'}
    (eI : I ≃ I') (eK : K ≃ K') (h : ∀ k, eI (row k) = row' (eK k))
    (d : {d : ExchangeData (WithZero P) row //
      d.IsNormalized (ofCoefficientSemifield φ) ∧ ∀ k, (d.polynomial k).degree = 1}) :
    (normalizedBinomialEquiv φ).symm
        ⟨reindex eI eK h d.val,
          (isNormalized_reindex_iff eI eK h _ _).mpr d.property.1,
          fun k' ↦ by simp [d.property.2]⟩ =
      (ExchangeMatrix.reindex eI eK h d.val.exchange,
        ((normalizedBinomialEquiv φ).symm d).2 ∘ eK.symm) := by
  obtain ⟨⟨B, y⟩, rfl⟩ := (normalizedBinomialEquiv φ).surjective d
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  simpa only [coe_normalizedBinomialEquiv_apply, Equiv.symm_apply_apply,
    ofNormalizedBinomials_exchange] using reindex_ofNormalizedBinomials B y eI eK h

/-- The normalized binomial exchange numerator uses the realized coefficient and the realized
inverse normalizer from `P`, with the two monomials of the extended column. -/
theorem exchangeNumerator_ofNormalizedBinomials [Finite I] (B : ExchangeMatrix row) (y : K → P)
    (k : K) :
    (ofNormalizedBinomials B y).exchangeNumerator (ofCoefficientSemifield φ) k =
      (φ (y k + 1)⁻¹ : R) •
        ((φ (y k) : R) • (ofNormalizedBinomials B y).posMonomial R k +
          (ofNormalizedBinomials B y).negMonomial R k) := by
  rw [(ofNormalizedBinomials B y).exchangeNumerator_of_scale_binomial
    (ofCoefficientSemifield φ) _ _ (ofNormalizedBinomials_polynomial B y k)]
  simp [ofCoefficientSemifield, ← WithZero.coe_inv, ← WithZero.coe_one, ← WithZero.coe_add,
    add_comm, smul_add]

/-- On setting the two monomials to one, the numerator has scalar value
`φ((y_k + 1)⁻¹) (φ(y_k) + 1)`, with the first sum taken in `P` and the second in `R`. -/
theorem valueAtOne_ofNormalizedBinomials (B : ExchangeMatrix row) (y : K → P) (k : K) :
    (ofNormalizedBinomials B y).valueAtOne (ofCoefficientSemifield φ) k =
      (φ (y k + 1)⁻¹ : R) * ((φ (y k) : R) + 1) := by
  rw [(ofNormalizedBinomials B y).valueAtOne_of_scale_binomial
    (ofCoefficientSemifield φ) _ _ (ofNormalizedBinomials_polynomial B y k)]
  simp [ofCoefficientSemifield, ← WithZero.coe_inv, ← WithZero.coe_one, ← WithZero.coe_add,
    add_comm]

end Realization

end TauCeti.ExchangeData
