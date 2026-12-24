/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Lie.Derivation.FirstOrder
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Ring.SquareZero

/-!
# Inner changes of first-order restrictions

For a square-zero scalar `e`, multiplication by `1 + e • b` compares restrictions along
the flows of `D` and `D + ad b`. The comparisons compose by addition of witnesses.
Inverse flows use the negated witness via `firstOrderInverseRestrictionInnerIso`.
The laws `firstOrderInverseRestrictionInnerIso_zero` and
`firstOrderInverseRestrictionInnerIso_trans` give the identity and composition comparisons.
-/

public section

namespace TauCeti.derivationLieAlgebra

open CategoryTheory ModuleCat

universe w
variable {K B : Type*} [CommRing K] [Ring B] [Algebra K B]
  {e : K} (he : e * e = 0) {D E : derivationLieAlgebra K B}

private def flowUnit (b : B) : Bˣ :=
  have hs : (e • b) * (e • b) = 0 := by rw [smul_mul_smul_comm, he, zero_smul]
  ⟨1 + e • b, 1 - e • b, one_add_mul_one_sub_of_mul_self_eq_zero hs,
    one_sub_mul_one_add_of_mul_self_eq_zero hs⟩

private theorem flowUnit_zero : flowUnit he (0 : B) = 1 := by
  ext
  simp [flowUnit]

private theorem flowUnit_mul (b c : B) :
    flowUnit he c * flowUnit he b = flowUnit he (b + c) := by
  apply Units.ext
  change (1 + e • c) * (1 + e • b) = 1 + e • (b + c)
  rw [one_add_mul, mul_add, mul_one, smul_mul_smul_comm]
  simp [he, smul_add, add_assoc]

private theorem flowUnit_intertwine (b : B) (h : E = D + innerDerivation K b) (a : B) :
    ↑(flowUnit he b) * (firstOrderAlgEquiv e he D).toRingHom a =
      (firstOrderAlgEquiv e he E).toRingHom a * ↑(flowUnit he b) :=
  firstOrderAlgEquiv_intertwine he b h a

/-- The natural comparison indexed by the actual element `b`, so that central changes
of the witness are retained even when the two derivations agree. -/
noncomputable def firstOrderRestrictionInnerIso (b : B) (h : E = D + innerDerivation K b) :
    restrictScalars.{w} (firstOrderAlgEquiv e he D).toRingHom ≅
      restrictScalars (firstOrderAlgEquiv e he E).toRingHom :=
  RingHom.restrictScalarsIsoOfUnit _ _ (flowUnit he b) (flowUnit_intertwine he b h)

@[simp↓]
theorem firstOrderRestrictionInnerIso_hom_app_apply (b : B) (h : E = D + innerDerivation K b)
    (M : ModuleCat B) (x : M) :
    (firstOrderRestrictionInnerIso he b h).hom.app M x = (1 + e • b) • x := by
  rw [firstOrderRestrictionInnerIso, RingHom.restrictScalarsIsoOfUnit_hom_app_apply]
  -- The value field of flowUnit is 1 + e • b on the original carrier M.
  rfl

@[simp↓]
theorem firstOrderRestrictionInnerIso_inv_app_apply (b : B) (h : E = D + innerDerivation K b)
    (M : ModuleCat B) (x : M) :
    (firstOrderRestrictionInnerIso he b h).inv.app M x = (1 - e • b) • x := by
  rw [firstOrderRestrictionInnerIso, RingHom.restrictScalarsIsoOfUnit_inv_app_apply]
  -- The inverse field of flowUnit is 1 - e • b on the original carrier M.
  rfl

/-- The zero witness gives the identity comparison. -/
@[simp]
theorem firstOrderRestrictionInnerIso_zero (D : derivationLieAlgebra K B) :
    firstOrderRestrictionInnerIso.{w} he 0 (D := D) (E := D) (by simp) = Iso.refl _ := by
  simp only [firstOrderRestrictionInnerIso, flowUnit_zero,
    RingHom.restrictScalarsIsoOfUnit_one]

/-- Composition adds the actual witnesses, before passing to inner derivations. -/
theorem firstOrderRestrictionInnerIso_trans {F : derivationLieAlgebra K B} (b c : B)
    (h : E = D + innerDerivation K b) (k : F = E + innerDerivation K c) :
    firstOrderRestrictionInnerIso.{w} he b h ≪≫ firstOrderRestrictionInnerIso he c k =
      firstOrderRestrictionInnerIso he (b + c) (by rw [k, h, map_add, add_assoc]) := by
  simp only [firstOrderRestrictionInnerIso, RingHom.restrictScalarsIsoOfUnit_trans,
    flowUnit_mul]

/-- The comparison on inverse flows acts by the unit `1 - e • b`. -/
noncomputable def firstOrderInverseRestrictionInnerIso (b : B) (h : E = D + innerDerivation K b) :
    restrictScalars.{w} (firstOrderAlgEquiv e he D).symm.toRingHom ≅
      restrictScalars (firstOrderAlgEquiv e he E).symm.toRingHom :=
  RingHom.restrictScalarsIsoOfUnit _ _ (flowUnit he (-b)) fun a => by
    rw [← AlgEquiv.aut_inv, ← AlgEquiv.aut_inv, ← firstOrderAlgEquiv_neg,
      ← firstOrderAlgEquiv_neg]
    exact flowUnit_intertwine he (-b) (D := -D) (E := -E)
      (by rw [h, map_neg, neg_add]) a

@[simp↓]
theorem firstOrderInverseRestrictionInnerIso_hom_app_apply (b : B)
    (h : E = D + innerDerivation K b) (M : ModuleCat B) (x : M) :
    (firstOrderInverseRestrictionInnerIso he b h).hom.app M x = (1 - e • b) • x := by
  rw [firstOrderInverseRestrictionInnerIso, RingHom.restrictScalarsIsoOfUnit_hom_app_apply]
  -- Identify the restricted carrier with M before simplifying the unit at -b.
  change (1 + e • (-b)) • x = (1 - e • b) • x
  simp [sub_eq_add_neg]

@[simp↓]
theorem firstOrderInverseRestrictionInnerIso_inv_app_apply (b : B)
    (h : E = D + innerDerivation K b) (M : ModuleCat B) (x : M) :
    (firstOrderInverseRestrictionInnerIso he b h).inv.app M x = (1 + e • b) • x := by
  rw [firstOrderInverseRestrictionInnerIso, RingHom.restrictScalarsIsoOfUnit_inv_app_apply]
  -- Identify the restricted carrier with M before simplifying the unit at -b.
  change (1 - e • (-b)) • x = (1 + e • b) • x
  simp [sub_eq_add_neg]

/-- The zero witness gives the identity comparison on inverse flows. -/
@[simp]
theorem firstOrderInverseRestrictionInnerIso_zero (D : derivationLieAlgebra K B) :
    firstOrderInverseRestrictionInnerIso.{w} he 0 (D := D) (E := D) (by simp) = Iso.refl _ := by
  simp only [firstOrderInverseRestrictionInnerIso, neg_zero, flowUnit_zero,
    RingHom.restrictScalarsIsoOfUnit_one]

/-- Successive inverse-flow comparisons add the witnesses of the original flows. -/
theorem firstOrderInverseRestrictionInnerIso_trans {F : derivationLieAlgebra K B} (b c : B)
    (h : E = D + innerDerivation K b) (k : F = E + innerDerivation K c) :
    firstOrderInverseRestrictionInnerIso.{w} he b h ≪≫
        firstOrderInverseRestrictionInnerIso he c k =
      firstOrderInverseRestrictionInnerIso he (b + c) (by rw [k, h, map_add, add_assoc]) := by
  simp only [firstOrderInverseRestrictionInnerIso, RingHom.restrictScalarsIsoOfUnit_trans,
    flowUnit_mul, neg_add]

end TauCeti.derivationLieAlgebra
