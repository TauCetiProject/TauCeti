/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeData.Normalized
public import TauCeti.Algebra.Cluster.Seed.Mutation

import TauCeti.Algebra.Group.Units.Basic

/-!
# Exchange relations for normalized binomial seeds

In a commutative ambient algebra at unit parameter, multiplying the exchange element
`s.exchangeElement k` of a normalized binomial seed by the coordinate at `row k` yields the
Fomin–Zelevinsky two-monomial exchange numerator (which equals the product of the old and new
coordinates whenever a mutation target exists). The formal Laurent numerator evaluates at the
unchanged coordinates via `Seed.exchangeElement_mul_coordinate`. The same coefficient data
characterize admissibility in any ambient semiring algebra.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007), §2.
-/

public section

namespace TauCeti.Seed

open scoped BigOperators
open CoefficientSystem ExchangeData

variable {P R I K A : Type*} [CoefficientSemifield P] [CommSemiring R] [Fintype I]
  [DecidableEq I] {row : K ↪ I} {B : ExchangeMatrix row} {φ : P →* Rˣ} {y : K → P}

section Semiring

variable [Semiring A] [Algebra R A] {u : Rˣ}

/-- On zero columns, a normalized binomial seed is admissible exactly when the realized sums
`φ(y_k) + 1` are units in its ambient algebra. -/
theorem admissible_iff_isUnit_algebraMap_add_one_of_state_eq_ofNormalizedBinomials
    (s : Seed (ofCoefficientSemifield φ) row u A)
    (hs : s.state = ofNormalizedBinomials B y) :
    s.Admissible ↔ ∀ k, (∀ i, B.matrix i k = 0) →
      IsUnit (algebraMap R A ((φ (y k) : R) + 1)) := by
  simp only [admissible_iff, hs, ofNormalizedBinomials_exchange, valueAtOne_ofNormalizedBinomials,
    map_mul]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  exact Units.isUnit_units_mul (Units.map (algebraMap R A).toMonoidHom (φ (y k + 1)⁻¹)) _

end Semiring

section CommSemiring

variable [CommSemiring A] [Algebra R A]

/-- At unit parameter, the product of the exchange element and the coordinate at `row k` is the
usual two-monomial exchange numerator (so it equals the product of the old and new coordinates
whenever a mutation target exists). The proof specializes `Seed.exchangeElement_mul_coordinate`,
where `BasedChart.untwistedEquiv` and `LaurentRing.aeval_unique` identify the chart map with
Laurent evaluation at the seed coordinates, to
`ExchangeData.exchangeNumerator_ofNormalizedBinomials`. The auxiliary sum in the denominator is
formed in the coefficient semifield before its inverse is realized in the scalar semiring. -/
theorem exchangeElement_mul_coordinate_ofNormalizedBinomials
    (s : Seed (ofCoefficientSemifield φ) row 1 A)
    (hs : s.state = ofNormalizedBinomials B y) (k : K) :
    s.exchangeElement k * (s.chart.monomial (Finsupp.single (row k) 1) : A) =
      (φ (y k + 1)⁻¹ : R) •
        ((φ (y k) : R) •
            (∏ i : {i : I // i ≠ row k},
              (s.chart.monomial (Finsupp.single i.val 1) : A) ^ (B.matrix i.val k)⁺.toNat) +
          ∏ i : {i : I // i ≠ row k},
            (s.chart.monomial (Finsupp.single i.val 1) : A) ^ (B.matrix i.val k)⁻.toNat) := by
  rw [s.exchangeElement_mul_coordinate k, hs, exchangeNumerator_ofNormalizedBinomials]
  simp only [map_smul, map_add, posMonomial_def, negMonomial_def, LaurentRing.aeval_single,
    one_smul,
    Finsupp.prod_fintype _
      (fun (i : {i : I // i ≠ row k}) (n : ℤ) ↦ s.chart.monomial (Finsupp.single i.val 1) ^ n)
      (fun _ ↦ zpow_zero _),
    posExponent_apply, negExponent_apply, ofNormalizedBinomials_dividedColumn, Units.coe_prod,
    Units.val_zpow_eq_pow_toNat _ (posPart_nonneg _),
    Units.val_zpow_eq_pow_toNat _ (negPart_nonneg _)]

end CommSemiring

end TauCeti.Seed
