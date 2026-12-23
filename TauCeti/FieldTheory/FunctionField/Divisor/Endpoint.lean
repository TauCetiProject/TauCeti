/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.WeilReciprocity
public import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.FieldTheory.FunctionField.Divisor.Normalization
import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue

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

private theorem normResidueOrOne_const_mul (hQ : Q.degree = 1) {f : Fˣ}
    (hf : Q.ord (f : F) = 0) (c : kˣ) :
    Q.normResidueOrOne (Units.map (algebraMap k F : k →* F) c * f) =
      c * Q.normResidueOrOne f := by
  rw [Place.normResidueOrOne_mul (Q.ord_algebraMap c) hf,
    Place.normResidueOrOne_map_algebraMap, hQ, pow_one]

/-- At a rational place away from the support one may prescribe any nonzero value
to remove the constant ambiguity of a function with a given divisor. -/
theorem existsUnique_principal_eq_and_normResidueOrOne_eq
    (hQ : Q.degree = 1) (hD : D.coeff Q = 0) (hp : ∃ f, principal hF f = D) (b : kˣ) :
    ∃! f, principal hF f = D ∧ Q.normResidueOrOne f = b := by
  obtain ⟨z, ⟨hz, hz1⟩, -⟩ :=
    existsUnique_principal_eq_and_valuation_sub_one_lt hF Q hQ hD hp
  have ho : Q.ord z = 0 := by rw [← coeff_principal hF, hz, hD]
  have hr : Q.residueUnit z ho = 1 := by
    apply Units.ext
    rw [Place.coe_residueUnit, Units.val_one, ← sub_eq_zero, ← map_one (IsLocalRing.residue _),
      ← map_sub, Place.residue_eq_zero_iff_valuation_lt_one]
    exact hz1
  have hex := Q.isIntegrallyClosedIn_of_degree_eq_one hQ
  let y := Units.map (algebraMap k F : k →* F) b * z
  have hy : principal hF y = D := by
    unfold y
    rw [principal_mul, (principal_eq_zero_iff hF hex _).mpr ⟨b, rfl⟩, zero_add, hz]
  have hb : Q.normResidueOrOne y = b := by
    unfold y
    rw [normResidueOrOne_const_mul hQ ho,
      ← Place.normUnits_residueUnit_eq_normResidueOrOne ho, hr, map_one, mul_one]
  refine ⟨y, ⟨hy, hb⟩, ?_⟩
  rintro f ⟨hf, hfb⟩
  obtain ⟨u, hu⟩ := exists_units_algebraMap_mul_of_principal_eq hF hex (hf.trans hy.symm)
  have he : f = Units.map (algebraMap k F : k →* F) u * y := Units.ext hu
  have ho : Q.ord y = 0 := by rw [← coeff_principal hF, hy, hD]
  rw [he, normResidueOrOne_const_mul hQ ho, hb] at hfb
  rw [he, mul_right_cancel (hfb.trans (one_mul b).symm), map_one, one_mul]

/-- The ratio of endpoint values of a trivialization with divisor `-D` is the inverse
evaluation of the coordinate on `D`. The two places may have higher degree, in which
case their values are taken with residue norms. -/
theorem normResidueOrOne_div_eq_eval_inv {t f : Fˣ}
    (ht : principal hF t = WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q)
    (hf : principal hF f = -D) (hu : IsUnitAtSupport D t) :
    P.normResidueOrOne f / Q.normResidueOrOne f = (eval D t)⁻¹ := by
  have hd : Disjoint (principal hF t).support (principal hF f).support := by
    rw [hf]
    exact ((isUnitAtSupport_iff_disjoint hF _ t).mp (isUnitAtSupport_neg_iff.mpr hu)).symm
  have he := eval_principal_comm hF hd
  rw [ht, hf, eval_neg, eval_sub, eval_ofPoint, eval_ofPoint] at he
  exact he.symm

/-- On a genus-zero field a divisor is principal exactly when its degree vanishes. -/
theorem exists_principal_eq_iff_degree_eq_zero_of_genus_eq_zero (hg : genus k F = 0) :
    (∃ f, principal hF f = D) ↔ degree D = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    exact degree_principal hF f
  · intro hd
    apply (one_le_dim_iff_exists_principal_eq_of_degree_eq_zero hF hd).mp
    have := degree_add_one_sub_genus_le_dim hF D
    rw [hd, hg] at this
    omega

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

open _root_.Polynomial

local notation "xUnit" => Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero
local notation "origin" => Place.adicOfIrreducible (irreducible_X (R := k))

/-- The normalized rational function with divisor `-A` and value one at infinity has
value at zero given by the inverse product of the norms of the closed-point coordinates. -/
theorem existsUnique_principal_eq_neg_and_normResidue_prod
    (A : Divisor k (RatFunc k)) (hA : degree A = 0) (hu : IsUnitAtSupport A xUnit) :
    ∃! f, principal (IsFunctionField.ratFunc k) f = -A ∧
      (origin).normResidueOrOne f =
        ∏ P : A.support, P.val.normResidue xUnit (isUnitAtSupport_iff.mp hu P.val P.property)
          ^ (-A.coeff P.val) ∧ (Place.infty k).normResidueOrOne f = 1 := by
  have hi : A.coeff (Place.infty k) = 0 := by
    by_contra hn
    have := isUnitAtSupport_iff.mp hu _ (WeilDivisor.mem_support_iff.mpr hn)
    simp [Place.ord_infty] at this
  rw [existsUnique_principal_eq_neg_and_values_iff (IsFunctionField.ratFunc k)
    (genus_ratFunc k) (Place.degree_infty k) hi principal_X hu]
  simp [hA, eval_eq_prod_normResidue hu, zpow_neg, Finset.prod_inv_distrib]

/-- For two closed points of equal degree away from the endpoints, the signs cancel.
The inverse evaluation for `[q] - [p]` is the constant term of `p` divided by that of `q`. -/
theorem coe_inv_eval_ofPoint_sub_ofPoint_X {p q : k[X]}
    (hp : Irreducible p) (hq : Irreducible q) (hpm : p.Monic) (hqm : q.Monic)
    (hp0 : ¬ p ∣ X) (hq0 : ¬ q ∣ X) (hd : p.natDegree = q.natDegree) :
    ((eval (WeilDivisor.ofPoint (Place.adicOfIrreducible hq) -
      WeilDivisor.ofPoint (Place.adicOfIrreducible hp)) xUnit)⁻¹ : kˣ).val =
        p.coeff 0 / q.coeff 0 := by
  rw [eval_sub, eval_ofPoint, eval_ofPoint, inv_div, Units.val_div_eq_div_val,
    Place.coe_normResidueOrOne_adicOfIrreducible_X hp hpm hp0,
    Place.coe_normResidueOrOne_adicOfIrreducible_X hq hqm hq0, hd,
    mul_div_mul_left _ _ (by simp)]

/-- In particular, the oriented ratio for the divisor `[b] - [a]` is `a / b`. -/
theorem coe_inv_eval_ofPoint_sub_ofPoint_X_sub_C (a b : kˣ) :
    ((eval (WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X_sub_C (b : k))) -
      WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X_sub_C (a : k))))
        xUnit)⁻¹ : kˣ).val = (a : k) / b := by
  have hn (u : kˣ) : ¬ (X - C (u : k)) ∣ X := by simp [dvd_iff_isRoot, IsRoot.def]
  rw [coe_inv_eval_ofPoint_sub_ofPoint_X _ _ (monic_X_sub_C _) (monic_X_sub_C _)
    (hn a) (hn b) (by simp)]
  simp

end TauCeti.Divisor
