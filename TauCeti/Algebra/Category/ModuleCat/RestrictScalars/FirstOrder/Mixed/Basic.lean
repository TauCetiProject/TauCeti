/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.Basic
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

/-!
# Mixed infinitesimal twists of modules

For square-zero scalars `e, f`, write `X = 1 + eD` and `Y = 1 + fE`.
The negative flows are `X⁻¹, Y⁻¹`. Their flow product `Y X Y⁻¹ X⁻¹` acts on modules
by restriction along its inverse. The compositor `mixedRestrictionIso` compares the four
successive restrictions with a single restriction along `1 + ef[D,E]`, including the sign
of the bracket. It uses `commutatorElement_firstOrderAlgEquiv` and Mathlib's
`ModuleCat.restrictScalarsComp'` cells.

If the bracket is known only up to an inner derivation, `[D,E] = F + ad w`, then
`mixedRestrictionIsoOfLieEq` compares the four restrictions with restriction along `1 + efF`, by
multiplication by `1 + ef w`. It is the bracket compositor for `w = 0`, and it is compatible with
changes of `D` and `E` by inner derivations
(`mixedRestrictionIsoOfLieEq_trans_mixedRestrictionInnerIso`).

The comparison `mixedRestrictionInnerIso` for changes by `ad b, ad c` acts by
`1 + ef (D c - E b + [b,c])`. The identity and composition laws retain actual witnesses,
including the central ambiguity in lifting an inner derivation.
The theorem `mixedRestrictionInnerIso_eq_hcomp` identifies this comparison with the
horizontal composite of the four individual comparisons.

The formulas work over any commutative coefficient ring, in particular over the ring
of two independent dual numbers. No flatness of the module is required.
-/

public section

namespace TauCeti.derivationLieAlgebra

open CategoryTheory ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

universe w
variable {K B : Type*} [CommRing K] [Ring B] [Algebra K B]
  {e f : K} (he : e * e = 0) (hf : f * f = 0) (D E : derivationLieAlgebra K B)

/-- Restrict successively along `X, Y, X⁻¹, Y⁻¹`, in that order. -/
noncomputable abbrev mixedRestriction : ModuleCat.{w} B ⥤ ModuleCat.{w} B :=
  restrictScalars (firstOrderAlgEquiv e he D).toRingHom ⋙
    restrictScalars (firstOrderAlgEquiv f hf E).toRingHom ⋙
    restrictScalars (firstOrderAlgEquiv e he D).symm.toRingHom ⋙
    restrictScalars (firstOrderAlgEquiv f hf E).symm.toRingHom

/-- The four restrictions act through the positive mixed bracket on the original module. -/
@[simp↓]
theorem mixedRestriction_smul (M : ModuleCat B) (a : B) (x : M) :
    a • (show (mixedRestriction he hf D E).obj M from x) =
      (a + (e * f) • (⁅D, E⁆ : derivationLieAlgebra K B).val a) • x := by
  let X := firstOrderAlgEquiv e he D
  let Y := firstOrderAlgEquiv f hf E
  -- Restriction acts on M by evaluating the composite ring map, from right to left.
  change (X.toRingHom.comp (Y.toRingHom.comp
    (X.symm.toRingHom.comp Y.symm.toRingHom))) a • x = _
  rw [← AlgEquiv.toRingHom_commutatorElement,
    commutatorElement_firstOrderAlgEquiv e he hf D E]
  simp only [RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]
  -- The coercion of the bracket derivation to Module.End is its subtype projection .val.
  exact congrArg (fun z : B => z • x) (firstOrderAlgEquiv_apply _ _ _ a)

/-- The compositor from the positive bracket restriction to the four twists. -/
noncomputable def mixedRestrictionIso :
    restrictScalars (firstOrderAlgEquiv (e * f)
      (by rw [mul_mul_mul_comm, he, zero_mul]) ⁅D, E⁆).toRingHom ≅
      mixedRestriction.{w} he hf D E :=
  let X := firstOrderAlgEquiv e he D
  let Y := firstOrderAlgEquiv f hf E
  let g := X.symm.toRingHom.comp Y.symm.toRingHom
  restrictScalarsComp' (Y.toRingHom.comp g) X.toRingHom _ (by
    rw [← commutatorElement_firstOrderAlgEquiv e he hf D E,
      AlgEquiv.toRingHom_commutatorElement]) ≪≫
  Functor.isoWhiskerLeft _ (restrictScalarsComp g Y.toRingHom ≪≫
    Functor.isoWhiskerLeft _ (restrictScalarsComp Y.symm.toRingHom X.symm.toRingHom))

@[simp↓]
theorem mixedRestrictionIso_hom_app_apply (M : ModuleCat B) (x : M) :
    (mixedRestrictionIso he hf D E).hom.app M x = x := by
  simp only [mixedRestrictionIso, restrictScalarsComp, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, restrictScalarsComp'_hom_app]
  -- All three restricted carriers reduce to M.
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, restrictScalarsComp'App_hom_apply,
    restrictScalarsComp'App_hom_apply, restrictScalarsComp'App_hom_apply]

@[simp↓]
theorem mixedRestrictionIso_inv_app_apply (M : ModuleCat B) (x : M) :
    (mixedRestrictionIso he hf D E).inv.app M x = x := by
  have h := ModuleCat.inv_hom_apply ((mixedRestrictionIso he hf D E).app M) x
  rw [Iso.app_hom, Iso.app_inv, mixedRestrictionIso_hom_app_apply] at h
  exact h

private theorem mixedInner_product (b c : B) :
    (1 + e • b) * firstOrderAlgEquiv e he D ((1 + f • c) *
      firstOrderAlgEquiv f hf E ((1 - e • b) * (firstOrderAlgEquiv e he D).symm (1 - f • c))) =
      1 + (e * f) • (D.val c - E.val b + ⁅b, c⁆) := by
  have heef : e * (e * f) = 0 := by rw [← mul_assoc, he, zero_mul]
  -- Push the flows onto the witnesses before expanding their first-order formulas.
  simp only [map_mul, map_add, map_sub, map_one, map_smul]
  simp only [firstOrderAlgEquiv_apply, firstOrderAlgEquiv_symm_apply, map_add, map_sub,
    map_smul, Ring.lie_def, smul_add, smul_sub, add_mul, sub_mul, mul_add, mul_sub,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc,
    mul_comm f e, mul_left_comm f e, he, hf, heef, mul_zero, zero_smul, add_zero]
  abel

variable {D E}
variable {D' E' D'' E'' : derivationLieAlgebra K B}

/-- **The mixed restriction for a bracket known up to an inner derivation.** If
`⁅D, E⁆ = F + ad w`, then the four twists are isomorphic to restriction along `1 + (e * f) • F`, by
multiplication by `1 + (e * f) • w`. -/
noncomputable def mixedRestrictionIsoOfLieEq {F : derivationLieAlgebra K B} (w : B)
    (h : ⁅D, E⁆ = F + innerDerivation K w) :
    restrictScalars (firstOrderAlgEquiv (e * f)
      (by rw [mul_mul_mul_comm, he, zero_mul]) F).toRingHom ≅ mixedRestriction.{w} he hf D E :=
  firstOrderRestrictionInnerIso (by rw [mul_mul_mul_comm, he, zero_mul]) w h ≪≫
    mixedRestrictionIso he hf D E

/-- The comparison is that for the change of `⁅D, E⁆` by `ad w`, followed by the compositor. -/
theorem mixedRestrictionIsoOfLieEq_def {F : derivationLieAlgebra K B} (w : B)
    (h : ⁅D, E⁆ = F + innerDerivation K w) :
    mixedRestrictionIsoOfLieEq.{w} he hf w h =
      firstOrderRestrictionInnerIso (by rw [mul_mul_mul_comm, he, zero_mul]) w h ≪≫
        mixedRestrictionIso he hf D E :=
  (rfl)

/-- For the zero witness the comparison is the bracket compositor. -/
@[simp]
theorem mixedRestrictionIsoOfLieEq_zero (D E : derivationLieAlgebra K B) :
    mixedRestrictionIsoOfLieEq.{w} he hf 0 (D := D) (E := E) (F := ⁅D, E⁆) (by simp) =
      mixedRestrictionIso he hf D E := by
  rw [mixedRestrictionIsoOfLieEq_def, firstOrderRestrictionInnerIso_zero, Iso.refl_trans]

/-- The comparison `mixedRestrictionIsoOfLieEq` multiplies the elements of `M` by
`1 + (e * f) • w`. -/
@[simp↓]
theorem mixedRestrictionIsoOfLieEq_hom_app_apply {F : derivationLieAlgebra K B} (w : B)
    (h : ⁅D, E⁆ = F + innerDerivation K w) (M : ModuleCat B) (x : M) :
    (mixedRestrictionIsoOfLieEq he hf w h).hom.app M x = (1 + (e * f) • w) • x := by
  simp only [mixedRestrictionIsoOfLieEq, Iso.trans_hom, NatTrans.comp_app]
  -- The compositor is the identity on the original carrier M.
  exact (mixedRestrictionIso_hom_app_apply he hf D E M _).trans
    (firstOrderRestrictionInnerIso_hom_app_apply _ w h M x)

/-- The inverse of `mixedRestrictionIsoOfLieEq` multiplies the elements of `M` by
`1 - (e * f) • w`. -/
@[simp↓]
theorem mixedRestrictionIsoOfLieEq_inv_app_apply {F : derivationLieAlgebra K B} (w : B)
    (h : ⁅D, E⁆ = F + innerDerivation K w) (M : ModuleCat B) (x : M) :
    (mixedRestrictionIsoOfLieEq he hf w h).inv.app M x = (1 - (e * f) • w) • x := by
  simp only [mixedRestrictionIsoOfLieEq, Iso.trans_inv, NatTrans.comp_app]
  -- The compositor is the identity on the original carrier M.
  exact (congrArg ((firstOrderRestrictionInnerIso _ w h).inv.app M)
    (mixedRestrictionIso_inv_app_apply he hf D E M x)).trans
      (firstOrderRestrictionInnerIso_inv_app_apply _ w h M x)

/-- Compare the four twists for two choices of representatives, through the bracket
compositors. The witnesses `b,c` specify changes of `D,E` respectively. -/
noncomputable def mixedRestrictionInnerIso (b c : B)
    (h : D' = D + innerDerivation K b) (k : E' = E + innerDerivation K c) :
    mixedRestriction.{w} he hf D E ≅ mixedRestriction he hf D' E' :=
  (mixedRestrictionIso he hf D E).symm ≪≫
    firstOrderRestrictionInnerIso (e := e * f) (by rw [mul_mul_mul_comm, he, zero_mul])
      (D.val c - E.val b + ⁅b, c⁆) (by rw [h, k, add_innerDerivation_lie_add_innerDerivation]) ≪≫
    mixedRestrictionIso he hf D' E'

-- Transporting a component map across the two compositors preserves its action on M.
private theorem mixedRestrictionIso_conjugate_apply (D E D' E' : derivationLieAlgebra K B)
    (M : ModuleCat B) (x : M) {a : B} {y : M}
    (hy : y = a • (show M from (mixedRestrictionIso he hf D E).inv.app M x)) :
    (mixedRestrictionIso he hf D' E').hom.app M y = a • x :=
  (mixedRestrictionIso_hom_app_apply he hf D' E' M y).trans
    (hy.trans (congrArg (fun z : M => a • z) (mixedRestrictionIso_inv_app_apply he hf D E M x)))

@[simp↓]
theorem mixedRestrictionInnerIso_hom_app_apply (b c : B)
    (h : D' = D + innerDerivation K b) (k : E' = E + innerDerivation K c)
    (M : ModuleCat B) (x : M) :
    (mixedRestrictionInnerIso he hf b c h k).hom.app M x =
      (1 + (e * f) • (D.val c - E.val b + ⁅b, c⁆)) • x := by
  simp only [mixedRestrictionInnerIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  -- Composition evaluates on the original carrier M. Fix the middle map before transport.
  have hp := firstOrderRestrictionInnerIso_hom_app_apply (e := e * f)
    (by rw [mul_mul_mul_comm, he, zero_mul]) (D.val c - E.val b + ⁅b, c⁆)
    (D := ⁅D, E⁆) (E := ⁅D', E'⁆) (by rw [h, k, add_innerDerivation_lie_add_innerDerivation]) M
    ((mixedRestrictionIso he hf D E).inv.app M x)
  exact mixedRestrictionIso_conjugate_apply he hf D E D' E' M x hp

@[simp↓]
theorem mixedRestrictionInnerIso_inv_app_apply (b c : B)
    (h : D' = D + innerDerivation K b) (k : E' = E + innerDerivation K c)
    (M : ModuleCat B) (x : M) :
    (mixedRestrictionInnerIso he hf b c h k).inv.app M x =
      (1 - (e * f) • (D.val c - E.val b + ⁅b, c⁆)) • x := by
  simp only [mixedRestrictionInnerIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app]
  -- Composition evaluates on the original carrier M. Fix the middle map before transport.
  have hp := firstOrderRestrictionInnerIso_inv_app_apply (e := e * f)
    (by rw [mul_mul_mul_comm, he, zero_mul]) (D.val c - E.val b + ⁅b, c⁆)
    (D := ⁅D, E⁆) (E := ⁅D', E'⁆) (by rw [h, k, add_innerDerivation_lie_add_innerDerivation]) M
    ((mixedRestrictionIso he hf D' E').inv.app M x)
  exact mixedRestrictionIso_conjugate_apply he hf D' E' D E M x hp

-- Evaluate four successive left actions on the original carrier.
private theorem restrictedActions (X Y Z : B →+* B) (a b c d : B) (M : ModuleCat B) (x : M) :
    a • (show M from b • (show (restrictScalars X).obj M from
      c • (show (restrictScalars Y).obj ((restrictScalars X).obj M) from
        d • (show (restrictScalars Z).obj
          ((restrictScalars Y).obj ((restrictScalars X).obj M)) from x)))) =
      (a * X (b * Y (c * Z d))) • x := by
  -- The restricted carriers all reduce to M. Combine adjacent actions at each level.
  erw [restrictScalars.smul_smul Z (M := (restrictScalars Y).obj ((restrictScalars X).obj M)),
    restrictScalars.smul_smul Y (M := (restrictScalars X).obj M),
    restrictScalars.smul_smul X (M := M)]

variable (D E) in
/-- **The product of four first-order factors.** Take an element of `M` and multiply it by
`1 - f • c` in the restriction of `M` along `X, Y, X⁻¹`, then by `1 - e • b` in the restriction
along `X, Y`, then by `1 + f • c` in the restriction along `X`, and then by `1 + e • b` in `M`. The
result is multiplication by `1 + (e * f) • (D c - E b + ⁅b, c⁆)` in `M`. -/
theorem mixedRestriction_smul_smul_smul_smul (b c : B) (M : ModuleCat B) (x : M) :
    (1 + e • b) • (show M from (1 + f • c) •
      (show (restrictScalars (firstOrderAlgEquiv e he D).toRingHom).obj M from (1 - e • b) •
        (show (restrictScalars (firstOrderAlgEquiv f hf E).toRingHom).obj
          ((restrictScalars (firstOrderAlgEquiv e he D).toRingHom).obj M) from (1 - f • c) •
            (show (restrictScalars (firstOrderAlgEquiv e he D).symm.toRingHom).obj
              ((restrictScalars (firstOrderAlgEquiv f hf E).toRingHom).obj
                ((restrictScalars (firstOrderAlgEquiv e he D).toRingHom).obj M)) from x)))) =
      (1 + (e * f) • (D.val c - E.val b + ⁅b, c⁆)) • x := by
  have ha := restrictedActions (firstOrderAlgEquiv e he D).toRingHom
    (firstOrderAlgEquiv f hf E).toRingHom (firstOrderAlgEquiv e he D).symm.toRingHom
    (1 + e • b) (1 + f • c) (1 - e • b) (1 - f • c) M x
  simp only [RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv] at ha
  exact ha.trans (congrArg (fun z : B => z • (show M from x)) (mixedInner_product he hf D E b c))

/-- The bracket comparison is the horizontal composite of the four individual flow cells. -/
theorem mixedRestrictionInnerIso_eq_hcomp (b c : B)
    (h : D' = D + innerDerivation K b) (k : E' = E + innerDerivation K c) :
    mixedRestrictionInnerIso.{w} he hf b c h k =
      NatIso.hcomp (firstOrderRestrictionInnerIso he b h)
        (NatIso.hcomp (firstOrderRestrictionInnerIso hf c k)
          (NatIso.hcomp (firstOrderInverseRestrictionInnerIso he b h)
            (firstOrderInverseRestrictionInnerIso hf c k))) := by
  ext M : 3
  apply ConcreteCategory.hom_ext
  intro x
  simp only [NatIso.hcomp_hom, NatTrans.hcomp_app, Functor.comp_map, Functor.comp_obj]
  -- Restriction preserves the carrier and maps. Peel off one horizontal factor at a time.
  erw [mixedRestrictionInnerIso_hom_app_apply, ModuleCat.comp_apply,
    restrictScalars.map_apply, restrictScalars.map_apply, restrictScalars.map_apply,
    firstOrderRestrictionInnerIso_hom_app_apply]
  erw [ModuleCat.comp_apply, restrictScalars.map_apply, restrictScalars.map_apply,
    firstOrderRestrictionInnerIso_hom_app_apply]
  erw [ModuleCat.comp_apply, restrictScalars.map_apply,
    firstOrderInverseRestrictionInnerIso_hom_app_apply,
    firstOrderInverseRestrictionInnerIso_hom_app_apply]
  exact (mixedRestriction_smul_smul_smul_smul he hf D E b c M x).symm

/-- The comparison square with the bracket compositor commutes. -/
theorem mixedRestrictionIso_trans_mixedRestrictionInnerIso (b c : B)
    (h : D' = D + innerDerivation K b) (k : E' = E + innerDerivation K c) :
    mixedRestrictionIso.{w} he hf D E ≪≫ mixedRestrictionInnerIso he hf b c h k =
      firstOrderRestrictionInnerIso (e := e * f) (by rw [mul_mul_mul_comm, he, zero_mul])
        (D.val c - E.val b + ⁅b, c⁆) (by rw [h, k, add_innerDerivation_lie_add_innerDerivation]) ≪≫
      mixedRestrictionIso he hf D' E' := by
  simp only [mixedRestrictionInnerIso, Iso.self_symm_id_assoc]

/-- Changing `D` and `E` by `ad b` and `ad c` after comparing with restriction along `1 + efF` adds
the witness `D c - E b + ⁅b, c⁆` to `w`. -/
theorem mixedRestrictionIsoOfLieEq_trans_mixedRestrictionInnerIso {F : derivationLieAlgebra K B}
    (w b c : B) (hw : ⁅D, E⁆ = F + innerDerivation K w)
    (h : D' = D + innerDerivation K b) (k : E' = E + innerDerivation K c) :
    mixedRestrictionIsoOfLieEq.{w} he hf w hw ≪≫ mixedRestrictionInnerIso he hf b c h k =
      mixedRestrictionIsoOfLieEq he hf (w + (D.val c - E.val b + ⁅b, c⁆)) (by
        rw [h, k, add_innerDerivation_lie_add_innerDerivation, hw, map_add (innerDerivation K) w,
          add_assoc]) := by
  rw [mixedRestrictionIsoOfLieEq_def, mixedRestrictionIsoOfLieEq_def, Iso.trans_assoc,
    mixedRestrictionIso_trans_mixedRestrictionInnerIso, ← Iso.trans_assoc,
    firstOrderRestrictionInnerIso_trans]

/-- Unchanged representatives give the identity for the zero witnesses. -/
@[simp]
theorem mixedRestrictionInnerIso_zero (D E : derivationLieAlgebra K B) :
    mixedRestrictionInnerIso.{w} he hf 0 0 (D := D) (E := E) (D' := D) (E' := E)
      (by simp) (by simp) = Iso.refl _ := by
  ext M : 3
  apply ConcreteCategory.hom_ext
  intro x
  -- The four restrictions preserve the underlying carrier of M.
  erw [mixedRestrictionInnerIso_hom_app_apply]
  change (1 + (e * f) • (D.val 0 - E.val 0 + ⁅(0 : B), (0 : B)⁆)) • (show M from x) = x
  simp only [map_zero, sub_self, lie_self, add_zero, smul_zero]
  exact one_smul B (show M from x)

/-- The mixed comparison is functorial in successive changes of both representatives. -/
theorem mixedRestrictionInnerIso_trans (b c u v : B)
    (h : D' = D + innerDerivation K b) (k : E' = E + innerDerivation K c)
    (h' : D'' = D' + innerDerivation K u) (k' : E'' = E' + innerDerivation K v) :
    mixedRestrictionInnerIso.{w} he hf b c h k ≪≫ mixedRestrictionInnerIso he hf u v h' k' =
      mixedRestrictionInnerIso he hf (b + u) (c + v)
        (by rw [h', h, map_add, add_assoc]) (by rw [k', k, map_add, add_assoc]) := by
  have hc : D.val c - E.val b + ⁅b, c⁆ + (D'.val v - E'.val u + ⁅u, v⁆) =
      D.val (c + v) - E.val (b + u) + ⁅b + u, c + v⁆ := by
    simp only [h, k, AddMemClass.coe_add, LinearMap.add_apply, coe_innerDerivation,
      LieAlgebra.ad_apply, map_add, add_lie, lie_add]
    rw [← lie_skew c u]
    abel
  simp only [mixedRestrictionInnerIso, Iso.trans_assoc, Iso.self_symm_id_assoc]
  rw [← Iso.trans_assoc (firstOrderRestrictionInnerIso _ _ _),
    firstOrderRestrictionInnerIso_trans]
  simp only [hc]

/-- Reversing a mixed comparison negates both inner witnesses. -/
theorem mixedRestrictionInnerIso_symm (b c : B)
    (h : D' = D + innerDerivation K b) (k : E' = E + innerDerivation K c) :
    (mixedRestrictionInnerIso.{w} he hf b c h k).symm =
      mixedRestrictionInnerIso he hf (-b) (-c)
        (by rw [h, map_neg, add_neg_cancel_right]) (by rw [k, map_neg, add_neg_cancel_right]) := by
  rw [← Iso.symm_self_id_assoc (mixedRestrictionInnerIso he hf b c h k)
    (mixedRestrictionInnerIso he hf (-b) (-c) _ _), mixedRestrictionInnerIso_trans]
  simp only [add_neg_cancel, mixedRestrictionInnerIso_zero, Iso.trans_refl]

end TauCeti.derivationLieAlgebra
