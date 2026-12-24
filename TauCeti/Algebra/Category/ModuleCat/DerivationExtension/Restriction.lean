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

/-- The natural comparison indexed by the actual element `b`, so that central changes
of the witness are retained even when the two derivations agree. -/
noncomputable def firstOrderRestrictionInnerIso (b : B) (h : E = D + innerDerivation K b) :
    restrictScalars.{w} (firstOrderAlgEquiv e he D).toRingHom ≅
      restrictScalars (firstOrderAlgEquiv e he E).toRingHom :=
  have hs : (e • b) * (e • b) = 0 := by rw [smul_mul_smul_comm, he, zero_smul]
  let u : Bˣ := ⟨1 + e • b, 1 - e • b, one_add_mul_one_sub_of_mul_self_eq_zero hs,
    one_sub_mul_one_add_of_mul_self_eq_zero hs⟩
  NatIso.ofComponents (fun M =>
    RingHom.restrictScalarsIsoOfAddEquiv (firstOrderAlgEquiv e he D).toRingHom
      (Z := M) (W := (restrictScalars (firstOrderAlgEquiv e he E).toRingHom).obj M)
      (DistribMulAction.toAddEquiv M u) fun a x => by
        -- The unit acts on M by its value and the target action is pulled back along E.
        change (1 + e • b) • firstOrderAlgEquiv e he D a • x =
          firstOrderAlgEquiv e he E a • (1 + e • b) • x
        rw [← mul_smul, firstOrderAlgEquiv_intertwine he b h, mul_smul])
    (fun {M N} u => by
      apply ConcreteCategory.hom_ext
      intro x
      simp only [ModuleCat.comp_apply, restrictScalars.map_apply]
      -- Both additive equivalences have the original carriers after reducing restriction.
      erw [RingHom.restrictScalarsIsoOfAddEquiv_hom_apply,
        RingHom.restrictScalarsIsoOfAddEquiv_hom_apply]
      exact (u.hom.map_smul (1 + e • b) x).symm)

@[simp↓]
theorem firstOrderRestrictionInnerIso_hom_app_apply (b : B) (h : E = D + innerDerivation K b)
    (M : ModuleCat B) (x : M) :
    (firstOrderRestrictionInnerIso he b h).hom.app M x = (1 + e • b) • x := by
  -- Reduce the restricted carrier to M to match the additive equivalence.
  simp only [firstOrderRestrictionInnerIso, NatIso.ofComponents_hom_app]
  erw [RingHom.restrictScalarsIsoOfAddEquiv_hom_apply,
    DistribMulAction.toAddEquiv_apply, Units.smul_def _ x]

@[simp↓]
theorem firstOrderRestrictionInnerIso_inv_app_apply (b : B) (h : E = D + innerDerivation K b)
    (M : ModuleCat B) (x : M) :
    (firstOrderRestrictionInnerIso he b h).inv.app M x = (1 - e • b) • x := by
  -- Reduce the restricted carrier to M to match the additive equivalence.
  simp only [firstOrderRestrictionInnerIso, NatIso.ofComponents_inv_app]
  erw [RingHom.restrictScalarsIsoOfAddEquiv_inv_apply,
    DistribMulAction.toAddEquiv_symm_apply, Units.smul_def _ x]

/-- The zero witness gives the identity comparison. -/
@[simp]
theorem firstOrderRestrictionInnerIso_zero (D : derivationLieAlgebra K B) :
    firstOrderRestrictionInnerIso.{w} he 0 (D := D) (E := D) (by simp) = Iso.refl _ := by
  ext M : 3
  apply ConcreteCategory.hom_ext
  intro x
  -- The restricted source of x has the same carrier as M.
  erw [firstOrderRestrictionInnerIso_hom_app_apply]
  have hx (y : M) : (1 + e • (0 : B)) • y = y := by simp
  exact hx x

/-- Composition adds the actual witnesses, before passing to inner derivations. -/
theorem firstOrderRestrictionInnerIso_trans {F : derivationLieAlgebra K B} (b c : B)
    (h : E = D + innerDerivation K b) (k : F = E + innerDerivation K c) :
    firstOrderRestrictionInnerIso.{w} he b h ≪≫ firstOrderRestrictionInnerIso he c k =
      firstOrderRestrictionInnerIso he (b + c) (by rw [k, h, map_add, add_assoc]) := by
  ext M : 3
  apply ConcreteCategory.hom_ext
  intro x
  -- The two component maps act on the same underlying element of M.
  have aux (y : M) : (1 + e • c) • (1 + e • b) • y = (1 + e • (b + c)) • y := by
    rw [← mul_smul, one_add_mul, mul_add, mul_one, smul_mul_smul_comm]
    simp [he, smul_add, add_assoc]
  simp only [Iso.trans_hom, NatTrans.comp_app, ModuleCat.comp_apply]
  erw [firstOrderRestrictionInnerIso_hom_app_apply, firstOrderRestrictionInnerIso_hom_app_apply,
    firstOrderRestrictionInnerIso_hom_app_apply]
  exact aux x

/-- The comparison on inverse flows transports the witness `-b` along the negation law. -/
noncomputable def firstOrderInverseRestrictionInnerIso (b : B) (h : E = D + innerDerivation K b) :
    restrictScalars.{w} (firstOrderAlgEquiv e he D).symm.toRingHom ≅
      restrictScalars (firstOrderAlgEquiv e he E).symm.toRingHom :=
  restrictScalarsCongr (by rw [firstOrderAlgEquiv_neg, AlgEquiv.aut_inv]) ≪≫
    firstOrderRestrictionInnerIso he (-b) (D := -D) (E := -E)
      (by rw [h, map_neg, neg_add]) ≪≫
    (restrictScalarsCongr (by rw [firstOrderAlgEquiv_neg, AlgEquiv.aut_inv])).symm

@[simp↓]
theorem firstOrderInverseRestrictionInnerIso_hom_app_apply (b : B)
    (h : E = D + innerDerivation K b) (M : ModuleCat B) (x : M) :
    (firstOrderInverseRestrictionInnerIso he b h).hom.app M x = (1 - e • b) • x := by
  simp only [firstOrderInverseRestrictionInnerIso, restrictScalarsCongr_symm,
    Iso.trans_hom, NatTrans.comp_app]
  -- Transport between equal restrictions fixes the underlying elements of M.
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, restrictScalarsCongr_hom_app,
    firstOrderRestrictionInnerIso_hom_app_apply, restrictScalarsCongr_hom_app]
  rw [smul_neg, ← sub_eq_add_neg]

@[simp↓]
theorem firstOrderInverseRestrictionInnerIso_inv_app_apply (b : B)
    (h : E = D + innerDerivation K b) (M : ModuleCat B) (x : M) :
    (firstOrderInverseRestrictionInnerIso he b h).inv.app M x = (1 + e • b) • x := by
  have hs : (e • b) * (e • b) = 0 := by rw [smul_mul_smul_comm, he, zero_smul]
  have hi := ModuleCat.inv_hom_apply ((firstOrderInverseRestrictionInnerIso he b h).app M)
    ((1 + e • b) • x)
  rw [Iso.app_hom, Iso.app_inv, firstOrderInverseRestrictionInnerIso_hom_app_apply,
    ← mul_smul, one_sub_mul_one_add_of_mul_self_eq_zero hs, one_smul] at hi
  exact hi

/-- The zero witness gives the identity comparison on inverse flows. -/
@[simp]
theorem firstOrderInverseRestrictionInnerIso_zero (D : derivationLieAlgebra K B) :
    firstOrderInverseRestrictionInnerIso.{w} he 0 (D := D) (E := D) (by simp) = Iso.refl _ := by
  simp only [firstOrderInverseRestrictionInnerIso, neg_zero, firstOrderRestrictionInnerIso_zero,
    Iso.refl_trans, Iso.self_symm_id]

/-- Successive inverse-flow comparisons add the witnesses of the original flows. -/
theorem firstOrderInverseRestrictionInnerIso_trans {F : derivationLieAlgebra K B} (b c : B)
    (h : E = D + innerDerivation K b) (k : F = E + innerDerivation K c) :
    firstOrderInverseRestrictionInnerIso.{w} he b h ≪≫
        firstOrderInverseRestrictionInnerIso he c k =
      firstOrderInverseRestrictionInnerIso he (b + c) (by rw [k, h, map_add, add_assoc]) := by
  simp only [firstOrderInverseRestrictionInnerIso, Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [← Iso.trans_assoc (firstOrderRestrictionInnerIso _ _ _),
    firstOrderRestrictionInnerIso_trans]
  congr 3
  exact (neg_add b c).symm

end TauCeti.derivationLieAlgebra
