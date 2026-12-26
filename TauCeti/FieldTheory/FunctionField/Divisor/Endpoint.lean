/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.WeilReciprocity
public import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
public import TauCeti.FieldTheory.FunctionField.Divisor.Normalization
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Normalizing a principal divisor at two places

Prescribing a nonzero value at a rational place outside the support determines a
function with a given principal divisor uniquely. For a coordinate with divisor
`[P] - [Q]`, Weil reciprocity determines the value at the other end. This gives
the closed-point norm formula for a trivialization on a rational component of an
oriented nodal cycle.

## References

* M. Gross, P. Hacking and S. Keel, *Moduli of surfaces with an anti-canonical cycle*,
  Lemma 2.1 (1), for the orientation convention on rational components.
-/

public noncomputable section

namespace TauCeti.Divisor

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
  (hF : IsFunctionField k F) {D : Divisor k F} {P Q : Place k F}

/-- Prescribing both endpoint values on a rational component imposes precisely
the degree condition and the evaluation constraint. -/
theorem existsUnique_principal_eq_neg_and_values_iff (hg : genus k F = 0)
    (hQ : Q.degree = 1) (hD : D.coeff Q = 0) {t : Fˣ}
    (ht : principal hF t = WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q)
    (hu : IsUnitAtSupport D t) (a b : kˣ) :
    (∃! f, principal hF f = -D ∧ P.normResidueOrOne f = a ∧ Q.normResidueOrOne f = b) ↔
      degree D = 0 ∧ a / b = (eval D t)⁻¹ := by
  constructor
  · rintro ⟨f, ⟨hf, rfl, rfl⟩, -⟩
    refine ⟨?_, normResidueOrOne_div_eq_eval_inv hF ht hf hu⟩
    simpa [hf] using degree_principal hF f
  · rintro ⟨hd, hab⟩
    have hp : ∃ f, principal hF f = -D :=
      (exists_principal_eq_iff_degree_eq_zero_of_genus_eq_zero hF hg).mpr (by simp [hd])
    obtain ⟨f, ⟨hf, hb⟩, huniq⟩ := existsUnique_principal_eq_and_normResidueOrOne_eq
      hF hQ (by simp [hD] : (-D).coeff Q = 0) hp b
    have ha := normResidueOrOne_div_eq_eval_inv hF ht hf hu
    rw [hb, ← hab] at ha
    exact ⟨f, ⟨hf, div_left_inj.mp ha, hb⟩, fun g h ↦ huniq g ⟨h.1, h.2.2⟩⟩

/-- The normalized rational function with divisor `-A` and value one at infinity has
value at zero given by the inverse product of the norms of the closed-point coordinates. -/
theorem existsUnique_principal_eq_neg_and_normResidueOrOne_eq_prod_normResidue
    (A : Divisor k (RatFunc k)) (hA : degree A = 0)
    (hu : IsUnitAtSupport A (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero)) :
    ∃! f, principal (IsFunctionField.ratFunc k) f = -A ∧
      (Place.adicOfIrreducible (Polynomial.irreducible_X (R := k))).normResidueOrOne f =
        ∏ P : A.support, P.val.normResidue
          (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero)
          (isUnitAtSupport_iff.mp hu P.val P.property)
          ^ (-A.coeff P.val) ∧ (Place.infty k).normResidueOrOne f = 1 := by
  have hi : A.coeff (Place.infty k) = 0 := by
    by_contra hn
    have := isUnitAtSupport_iff.mp hu _ (WeilDivisor.mem_support_iff.mpr hn)
    simp [Place.ord_infty] at this
  rw [existsUnique_principal_eq_neg_and_values_iff (IsFunctionField.ratFunc k)
    (genus_ratFunc k) (Place.degree_infty k) hi principal_X hu]
  simp [hA, eval_eq_prod_normResidue hu, zpow_neg, Finset.prod_inv_distrib]

end TauCeti.Divisor
