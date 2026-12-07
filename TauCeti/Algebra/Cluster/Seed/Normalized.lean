/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeData.Normalized
public import TauCeti.Algebra.Cluster.Seed.Mutation

/-!
# Exchange relations for normalized binomial seeds

In a commutative ambient algebra at unit parameter, the exchange element of a normalized
binomial seed satisfies the Fomin–Zelevinsky exchange relation. The formal Laurent numerator
evaluates at the unchanged coordinates, and the exchanged coordinate is obtained by dividing
by the old coordinate, which is a unit. The same coefficient data characterize admissibility
in any ambient algebra, including division rings and regular classical realizations.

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
theorem admissible_iff_ofNormalizedBinomials (s : Seed (ofCoefficientSemifield φ) row u A)
    (hs : s.state = ofNormalizedBinomials B φ y) :
    s.Admissible ↔ ∀ k, (∀ i, B.matrix i k = 0) →
      IsUnit (algebraMap R A ((φ (y k) : R) + 1)) := by
  simp only [admissible_iff, hs, ofNormalizedBinomials_exchange, valueAtOne_ofNormalizedBinomials,
    map_mul]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  exact Units.isUnit_units_mul (Units.map (algebraMap R A).toMonoidHom (φ (y k + 1)⁻¹)) _

end Semiring

section CommSemiring

variable [CommSemiring A] [Algebra R A]

/-- At unit parameter, the product of the old coordinate and its normalized binomial
replacement is the usual two-monomial exchange numerator. The auxiliary sum in the denominator
is formed in the coefficient semifield before its inverse is realized in the scalar semiring. -/
theorem exchangeElement_mul_coordinate_ofNormalizedBinomials
    (s : Seed (ofCoefficientSemifield φ) row 1 A)
    (hs : s.state = ofNormalizedBinomials B φ y) (k : K) :
    let x := fun i : I ↦ s.chart.monomial (Finsupp.single i 1)
    s.exchangeElement k * (x (row k) : A) = (φ (y k + 1)⁻¹ : R) •
      ((φ (y k) : R) • (∏ i : {i : I // i ≠ row k}, (x i.val : A) ^ (B.matrix i.val k)⁺.toNat) +
        ∏ i : {i : I // i ≠ row k}, (x i.val : A) ^ (B.matrix i.val k)⁻.toNat) := by
  intro x
  let f := (BasedChart.untwistedEquiv (fun _ _ ↦ one_zpow _) s.chart).val
  have hf : f = LaurentRing.aeval x :=
    LaurentRing.aeval_unique _ _ fun i ↦ by simp [f, x, LaurentRing.X_def]
  let E := s.state.exchangeNumerator (ofCoefficientSemifield φ) k
  have hex : s.exchangeElement k =
      f (LaurentRing.rename Subtype.val E *
        ((LaurentRing.unitX (R := R) (row k))⁻¹).val) := by
    rw [rename_exchangeNumerator_mul_inv_unitX, map_sum, s.exchangeElement_def]
    simp [f]
  have hnum : s.exchangeElement k * (x (row k) : A) =
      LaurentRing.aeval (x ∘ Subtype.val) E := by
    have hx : f (LaurentRing.X (row k)) = x (row k) := by rw [hf, LaurentRing.aeval_X]
    rw [hex, ← hx, ← map_mul, mul_assoc, ← LaurentRing.val_unitX, Units.inv_mul, mul_one,
      hf, LaurentRing.aeval_rename]
  rw [hnum]
  have hE : E = _ := congrArg (fun d : ExchangeData (WithZero P) row ↦
    d.exchangeNumerator (ofCoefficientSemifield φ) k) hs
  rw [hE, exchangeNumerator_ofNormalizedBinomials]
  have hz (a : ℤ) (ha : 0 ≤ a) (u : Aˣ) : (u ^ a : Aˣ).val = (u : A) ^ a.toNat := by
    simpa only [← zpow_natCast, Int.toNat_of_nonneg ha] using
      Units.val_pow_eq_pow_val u a.toNat
  simp only [map_smul, map_add, posMonomial_def, negMonomial_def, LaurentRing.aeval_single,
    one_smul, Function.comp_apply,
    Finsupp.prod_fintype _ (fun (i : {i : I // i ≠ row k}) (n : ℤ) ↦ x i.val ^ n)
      (fun _ ↦ zpow_zero _),
    posExponent_apply, negExponent_apply, ofNormalizedBinomials_dividedColumn, Units.coe_prod,
    hz _ (posPart_nonneg _), hz _ (negPart_nonneg _)]

end CommSemiring

end TauCeti.Seed
