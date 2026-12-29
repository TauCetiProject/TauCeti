/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import TauCeti.Algebra.MonoidAlgebra.Grading

import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Weight valuations of additive monoid algebras

An additive weight on the exponents gives a valuation by taking the least weight of a
supported exponent. Its value at zero is `⊤`. Over a domain this valuation extends to
the fraction field, where the value of a nonzero fraction is the difference of the
least weights of its numerator and denominator. If a ring homomorphism multiplies each monomial
`r z^a` by `H ^ k a`, where `H` has value `γ`, then the value of the image of `f` is at least the
value of `f` for the shifted weight `w + γ • k`
(`AddMonoidAlgebra.weightValuation_le_fractionWeightValuation_of_map_single`).

For nonzero multivariate polynomials and the weight `-degree` on exponents, the valuation is minus
the total degree (`MvPolynomial.weightValuation_eq_neg_totalDegree`,
`MvPolynomial.neg_le_weightValuation_iff_totalDegree_le`).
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

/-- Let `φ : R[M] →+* F` multiply each monomial `r z^a` by `H ^ k a`, where `H` has value `γ`.
Then the `w`-value of `φ f` is at least the value of `f` for the shifted weight `w + γ • k`. -/
theorem weightValuation_le_fractionWeightValuation_of_map_single (k : M →+ ℤ) {H : F} {γ : Γ}
    (hH : fractionWeightValuation R w H = γ) (φ : AddMonoidAlgebra R M →+* F)
    (hφ : ∀ a r, φ (single a r) = algebraMap (AddMonoidAlgebra R M) F (single a r) * H ^ k a)
    (f : AddMonoidAlgebra R M) :
    weightValuation (w + (zmultiplesHom Γ γ).comp k) f ≤ fractionWeightValuation R w (φ f) := by
  conv_rhs => rw [← sum_coeff_single f, Finsupp.sum, map_sum]
  refine AddValuation.map_le_sum _ fun a ha ↦ ?_
  rw [hφ, AddValuation.map_mul, fractionWeightValuation_algebraMap,
    weightValuation_single _ _ (Finsupp.mem_support_iff.mp ha), AddValuation.map_zpow, hH]
  -- The value of the monomial is the shifted weight of its exponent; `WithTop.addHom` moves the
  -- integer multiple inside the coercion.
  have hk : ((k a • γ : Γ) : WithTop Γ) = k a • (γ : WithTop Γ) := by
    simpa using map_zsmul WithTop.addHom (k a) γ
  rw [weightValuation_apply]
  refine le_of_le_of_eq
    (Finset.inf_le (f := fun m ↦ ((w + (zmultiplesHom Γ γ).comp k) m : WithTop Γ)) ha) ?_
  simp [hk]

end FractionRing

end AddMonoidAlgebra

/-- For the weight `-degree` on exponents, the weight valuation of a multivariate polynomial `p` is
at least `-n` exactly when `p` has total degree at most `n`. -/
theorem MvPolynomial.neg_le_weightValuation_iff_totalDegree_le {σ R : Type*} [CommRing R]
    [IsDomain (MvPolynomial σ R)] {w : (σ →₀ ℕ) →+ ℤ} (hw : ∀ s, w s = -(s.degree : ℤ))
    {p : MvPolynomial σ R} {n : ℕ} :
    ((-n : ℤ) : WithTop ℤ) ≤ AddMonoidAlgebra.weightValuation w p ↔ p.totalDegree ≤ n := by
  -- both sides are bounds on the exponents in the support
  simp only [AddMonoidAlgebra.weightValuation_apply, AddMonoidAlgebra.infDegree,
    finsupp_support_eq_support, Finset.le_inf_iff, totalDegree, Finset.sup_le_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rw [hw, Finsupp.sum, ← Finsupp.degree_apply]
  norm_cast
  lia

/-- For the weight `-degree` on exponents, the weight valuation of a nonzero multivariate polynomial
is minus its total degree. -/
theorem MvPolynomial.weightValuation_eq_neg_totalDegree {σ R : Type*} [CommRing R]
    [IsDomain (MvPolynomial σ R)] {w : (σ →₀ ℕ) →+ ℤ} (hw : ∀ s, w s = -(s.degree : ℤ))
    {p : MvPolynomial σ R} (hp : p ≠ 0) :
    AddMonoidAlgebra.weightValuation w p = ((-p.totalDegree : ℤ) : WithTop ℤ) := by
  have hle (n : ℕ) := neg_le_weightValuation_iff_totalDegree_le hw (p := p) (n := n)
  refine le_antisymm ?_ ((hle _).2 le_rfl)
  rcases Nat.eq_zero_or_pos p.totalDegree with h0 | h0
  · -- a nonzero constant has value `0`
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have hc : p.coeff 0 ≠ 0 := fun h ↦ hp (by rw [h0, h, C_0])
    rw [h0, totalDegree_C, C_apply, ← single_eq_monomial,
      AddMonoidAlgebra.weightValuation_single w _ hc]
    simp
  · -- otherwise a larger value would bound the total degree by `p.totalDegree - 1`
    by_contra! h
    have := (hle (p.totalDegree - 1)).1 <| by
      rw [AddMonoidAlgebra.weightValuation_eq_minDeg w hp, WithTop.coe_lt_coe] at h
      rw [AddMonoidAlgebra.weightValuation_eq_minDeg w hp, WithTop.coe_le_coe]
      lia
    lia
