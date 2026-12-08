/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import TauCeti.Algebra.MonoidAlgebra.Grading

/-!
# Weight valuations of additive monoid algebras

An additive weight on the exponents gives a valuation by taking the least weight of a
supported exponent. Its value at zero is `⊤`. Over a domain this valuation extends to
the fraction field, where the value of a nonzero fraction is the difference of the
least weights of its numerator and denominator.
-/

public section

noncomputable section

namespace AddMonoidAlgebra

open TauCeti.GradedAlgebra

variable {R M Γ : Type*} [CommRing R] [AddCommMonoid M]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

section Ring

variable [IsDomain (AddMonoidAlgebra R M)] (w : M →+ Γ)

/-- The additive valuation given by the least weight in the support. -/
def weightValuation : AddValuation (AddMonoidAlgebra R M) (WithTop Γ) :=
  AddValuation.of (fun p ↦ p.infDegree (fun m ↦ (w m : WithTop Γ)))
    (by simp [AddMonoidAlgebra.infDegree])
    (by
      have h : (1 : R) ≠ 0 := fun h ↦ one_ne_zero (α := AddMonoidAlgebra R M) <| by
        simp [AddMonoidAlgebra.one_def, h]
      simp [AddMonoidAlgebra.infDegree, AddMonoidAlgebra.one_def, h])
    (le_infDegree_add _)
    (by
      intro p q
      by_cases hp : p = 0
      · simp [hp, AddMonoidAlgebra.infDegree]
      by_cases hq : q = 0
      · simp [hq, AddMonoidAlgebra.infDegree]
      rw [infDegree_withTop_eq_minDeg_gradeBy w (mul_ne_zero hp hq),
        infDegree_withTop_eq_minDeg_gradeBy w hp, infDegree_withTop_eq_minDeg_gradeBy w hq,
        minDeg_mul _ hp hq, WithTop.coe_add])

/-- The weight valuation is the infimum of weights of supported exponents. -/
theorem weightValuation_apply (p : AddMonoidAlgebra R M) :
    weightValuation w p = p.infDegree (fun m ↦ (w m : WithTop Γ)) :=
  (rfl)

/-- A nonzero monoid-algebra element has value its least homogeneous degree. -/
theorem weightValuation_eq_minDeg {p : AddMonoidAlgebra R M} (hp : p ≠ 0) :
    weightValuation w p = ↑(minDeg (gradeBy R w) p) :=
  infDegree_withTop_eq_minDeg_gradeBy w hp

/-- The value of a nonzero monomial is the weight of its exponent. -/
@[simp]
theorem weightValuation_single (m : M) {r : R} (hr : r ≠ 0) :
    weightValuation w (single m r) = (w m : WithTop Γ) := by
  simp [weightValuation_apply, AddMonoidAlgebra.infDegree, hr]

end Ring

section FractionRing

variable [IsDomain (AddMonoidAlgebra R M)] (w : M →+ Γ)
  {F : Type*} [Field F] [Algebra (AddMonoidAlgebra R M) F]
  [IsFractionRing (AddMonoidAlgebra R M) F]

private theorem nonZeroDivisors_le_weightValuation_primeCompl :
    nonZeroDivisors (AddMonoidAlgebra R M) ≤
      (weightValuation (R := R) w).toValuation.supp.primeCompl := by
  intro p hp
  rw [Ideal.mem_primeCompl_iff]
  intro h
  have htop := (weightValuation (R := R) w).mem_supp_iff p |>.mp h
  rw [weightValuation_eq_minDeg w (nonZeroDivisors.ne_zero hp)] at htop
  exact WithTop.coe_ne_top htop

variable (R) in
/-- The valuation on a fraction field induced by the weight on exponents. -/
def fractionWeightValuation : AddValuation F (WithTop Γ) :=
  AddValuation.ofValuation <|
    (weightValuation (R := R) w).toValuation.extendToLocalization
      (nonZeroDivisors_le_weightValuation_primeCompl w) F

/-- The fraction-field valuation restricts to the weight valuation on the monoid algebra. -/
@[simp]
theorem fractionWeightValuation_algebraMap (p : AddMonoidAlgebra R M) :
    fractionWeightValuation R w (algebraMap (AddMonoidAlgebra R M) F p) =
      weightValuation w p := by
  simp only [fractionWeightValuation, AddValuation.ofValuation_apply,
    Valuation.extendToLocalization_apply_map_apply, AddValuation.toValuation_apply,
    toAdd_ofAdd, OrderDual.ofDual_toDual]

/-- The value of a nonzero fraction is the least weight in its numerator minus that in its
denominator. -/
theorem fractionWeightValuation_div {p q : AddMonoidAlgebra R M} (hp : p ≠ 0) (hq : q ≠ 0) :
    fractionWeightValuation R w
        (algebraMap (AddMonoidAlgebra R M) F p / algebraMap (AddMonoidAlgebra R M) F q) =
      ↑(minDeg (gradeBy R w) p - minDeg (gradeBy R w) q) := by
  rw [AddValuation.map_div, fractionWeightValuation_algebraMap,
    fractionWeightValuation_algebraMap, weightValuation_eq_minDeg w hp,
    weightValuation_eq_minDeg w hq, WithTop.LinearOrderedAddCommGroup.coe_sub]

end FractionRing

end AddMonoidAlgebra
