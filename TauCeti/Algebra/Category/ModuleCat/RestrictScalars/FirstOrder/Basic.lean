/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.FirstOrder
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Ring.SquareZero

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

/-- The natural comparison indexed by the actual element `b`, so that central changes
of the witness are retained even when the two derivations agree. -/
noncomputable def firstOrderRestrictionInnerIso (b : B) (h : E = D + innerDerivation K b) :
    restrictScalars.{w} (firstOrderAlgEquiv e he D).toRingHom ≅
      restrictScalars (firstOrderAlgEquiv e he E).toRingHom :=
  RingHom.restrictScalarsIsoOfUnit _ _ (oneAddSmulUnit he b) fun a => by
    -- Applying the underlying ring homomorphism computes to applying the algebra equivalence.
    rw [val_oneAddSmulUnit]
    exact firstOrderAlgEquiv_intertwine he b h a

/-- The comparison is the one given by the intertwining unit `1 + e • b`. -/
theorem firstOrderRestrictionInnerIso_eq_restrictScalarsIsoOfUnit (b : B)
    (h : E = D + innerDerivation K b) :
    firstOrderRestrictionInnerIso.{w} he b h =
      RingHom.restrictScalarsIsoOfUnit _ _ (oneAddSmulUnit he b) (fun a ↦ by
        rw [val_oneAddSmulUnit]
        exact firstOrderAlgEquiv_intertwine he b h a) :=
  (rfl)

@[simp↓]
theorem firstOrderRestrictionInnerIso_hom_app_apply (b : B) (h : E = D + innerDerivation K b)
    (M : ModuleCat B) (x : M) :
    (firstOrderRestrictionInnerIso he b h).hom.app M x = (1 + e • b) • x := by
  rw [firstOrderRestrictionInnerIso, RingHom.restrictScalarsIsoOfUnit_hom_app_apply,
    val_oneAddSmulUnit]

@[simp↓]
theorem firstOrderRestrictionInnerIso_inv_app_apply (b : B) (h : E = D + innerDerivation K b)
    (M : ModuleCat B) (x : M) :
    (firstOrderRestrictionInnerIso he b h).inv.app M x = (1 - e • b) • x := by
  rw [firstOrderRestrictionInnerIso, RingHom.restrictScalarsIsoOfUnit_inv_app_apply,
    val_inv_oneAddSmulUnit]

/-- The zero witness gives the identity comparison. -/
@[simp]
theorem firstOrderRestrictionInnerIso_zero (D : derivationLieAlgebra K B) :
    firstOrderRestrictionInnerIso.{w} he 0 (D := D) (E := D) (by simp) = Iso.refl _ := by
  simp only [firstOrderRestrictionInnerIso, oneAddSmulUnit_zero,
    RingHom.restrictScalarsIsoOfUnit_one]

/-- Composition adds the actual witnesses, before passing to inner derivations. -/
theorem firstOrderRestrictionInnerIso_trans {F : derivationLieAlgebra K B} (b c : B)
    (h : E = D + innerDerivation K b) (k : F = E + innerDerivation K c) :
    firstOrderRestrictionInnerIso.{w} he b h ≪≫ firstOrderRestrictionInnerIso he c k =
      firstOrderRestrictionInnerIso he (b + c) (by rw [k, h, map_add, add_assoc]) := by
  simp only [firstOrderRestrictionInnerIso, RingHom.restrictScalarsIsoOfUnit_trans,
    oneAddSmulUnit_mul_oneAddSmulUnit]

/-- Reversing the comparison negates the witness. -/
theorem firstOrderRestrictionInnerIso_symm (b : B) (h : E = D + innerDerivation K b) :
    (firstOrderRestrictionInnerIso.{w} he b h).symm =
      firstOrderRestrictionInnerIso he (-b) (by rw [h, map_neg, add_neg_cancel_right]) := by
  simp only [firstOrderRestrictionInnerIso, RingHom.restrictScalarsIsoOfUnit_symm,
    oneAddSmulUnit_neg]

/-- The comparison on inverse flows acts by the unit `1 - e • b`. -/
noncomputable def firstOrderInverseRestrictionInnerIso (b : B) (h : E = D + innerDerivation K b) :
    restrictScalars.{w} (firstOrderAlgEquiv e he D).symm.toRingHom ≅
      restrictScalars (firstOrderAlgEquiv e he E).symm.toRingHom :=
  RingHom.restrictScalarsIsoOfUnit _ _ (oneAddSmulUnit he (-b)) fun a => by
    rw [← AlgEquiv.aut_inv, ← AlgEquiv.aut_inv, ← firstOrderAlgEquiv_neg,
      ← firstOrderAlgEquiv_neg, val_oneAddSmulUnit]
    -- Each underlying ring homomorphism evaluates by its algebra equivalence.
    exact firstOrderAlgEquiv_intertwine he (-b) (D := -D) (E := -E)
      (by rw [h, map_neg, neg_add]) a

/-- The comparison on inverse flows is the one given by the intertwining unit `1 - e • b`. -/
theorem firstOrderInverseRestrictionInnerIso_eq_restrictScalarsIsoOfUnit (b : B)
    (h : E = D + innerDerivation K b) :
    firstOrderInverseRestrictionInnerIso.{w} he b h =
      RingHom.restrictScalarsIsoOfUnit _ _ (oneAddSmulUnit he (-b)) (fun a ↦ by
        rw [← AlgEquiv.aut_inv, ← AlgEquiv.aut_inv, ← firstOrderAlgEquiv_neg,
          ← firstOrderAlgEquiv_neg, val_oneAddSmulUnit]
        exact firstOrderAlgEquiv_intertwine he (-b) (D := -D) (E := -E)
          (by rw [h, map_neg, neg_add]) a) :=
  (rfl)

@[simp↓]
theorem firstOrderInverseRestrictionInnerIso_hom_app_apply (b : B)
    (h : E = D + innerDerivation K b) (M : ModuleCat B) (x : M) :
    (firstOrderInverseRestrictionInnerIso he b h).hom.app M x = (1 - e • b) • x := by
  rw [firstOrderInverseRestrictionInnerIso, RingHom.restrictScalarsIsoOfUnit_hom_app_apply,
    val_oneAddSmulUnit, smul_neg, ← sub_eq_add_neg]

@[simp↓]
theorem firstOrderInverseRestrictionInnerIso_inv_app_apply (b : B)
    (h : E = D + innerDerivation K b) (M : ModuleCat B) (x : M) :
    (firstOrderInverseRestrictionInnerIso he b h).inv.app M x = (1 + e • b) • x := by
  rw [firstOrderInverseRestrictionInnerIso, RingHom.restrictScalarsIsoOfUnit_inv_app_apply,
    val_inv_oneAddSmulUnit, smul_neg, sub_neg_eq_add]

/-- The zero witness gives the identity comparison on inverse flows. -/
@[simp]
theorem firstOrderInverseRestrictionInnerIso_zero (D : derivationLieAlgebra K B) :
    firstOrderInverseRestrictionInnerIso.{w} he 0 (D := D) (E := D) (by simp) = Iso.refl _ := by
  simp only [firstOrderInverseRestrictionInnerIso, neg_zero, oneAddSmulUnit_zero,
    RingHom.restrictScalarsIsoOfUnit_one]

/-- Successive inverse-flow comparisons add the witnesses of the original flows. -/
theorem firstOrderInverseRestrictionInnerIso_trans {F : derivationLieAlgebra K B} (b c : B)
    (h : E = D + innerDerivation K b) (k : F = E + innerDerivation K c) :
    firstOrderInverseRestrictionInnerIso.{w} he b h ≪≫
        firstOrderInverseRestrictionInnerIso he c k =
      firstOrderInverseRestrictionInnerIso he (b + c) (by rw [k, h, map_add, add_assoc]) := by
  simp only [firstOrderInverseRestrictionInnerIso, RingHom.restrictScalarsIsoOfUnit_trans,
    oneAddSmulUnit_mul_oneAddSmulUnit, neg_add]

/-- Reversing the comparison negates the witness. -/
theorem firstOrderInverseRestrictionInnerIso_symm (b : B) (h : E = D + innerDerivation K b) :
    (firstOrderInverseRestrictionInnerIso.{w} he b h).symm =
      firstOrderInverseRestrictionInnerIso he (-b) (by rw [h, map_neg, add_neg_cancel_right]) := by
  simp only [firstOrderInverseRestrictionInnerIso, RingHom.restrictScalarsIsoOfUnit_symm,
    oneAddSmulUnit_neg]

end TauCeti.derivationLieAlgebra
