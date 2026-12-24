/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Lie.Derivation.FirstOrder

/-!
# Mixed infinitesimal twists of modules

For square-zero scalars `e, f`, write `X = 1 + eD` and `Y = 1 + fE`.
The negative flows are `X⁻¹, Y⁻¹`. Their flow product `Y X Y⁻¹ X⁻¹` acts on modules
by restriction along its inverse. The compositor `mixedRestrictionIso` compares the four
successive restrictions with a single restriction along `1 + ef[D,E]`, including the sign
of the bracket. It uses `commutatorElement_firstOrderAlgEquiv` and Mathlib's
`ModuleCat.restrictScalarsComp'` cells.

The comparison `mixedRestrictionInnerIso` for changes by `ad b, ad c` acts by
`1 + ef (D c - E b + [b,c])`. The identity and composition laws retain actual witnesses,
including the central ambiguity in lifting an inner derivation.

The formulas work over any commutative coefficient ring, in particular over the ring
of two independent dual numbers. No flatness of the module is required.
-/

public section

namespace TauCeti.derivationLieAlgebra

open CategoryTheory ModuleCat
open scoped commutatorElement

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
theorem mixedRestriction_smul (M : ModuleCat B) (a : B) (x : M) :
    a • (show (mixedRestriction he hf D E).obj M from x) =
      (a + (e * f) • (⁅D, E⁆ : derivationLieAlgebra K B).val a) • x := by
  -- Successive restrictions compose the four ring homomorphisms on the same carrier.
  change ⁅firstOrderAlgEquiv e he D, firstOrderAlgEquiv f hf E⁆ a • x = _
  rw [commutatorElement_firstOrderAlgEquiv, firstOrderAlgEquiv_apply]

/-- The compositor from the positive bracket restriction to the four twists. -/
noncomputable def mixedRestrictionIso :
    restrictScalars (firstOrderAlgEquiv (e * f)
      (by rw [mul_mul_mul_comm, he, zero_mul]) ⁅D, E⁆).toRingHom ≅
      mixedRestriction.{w} he hf D E :=
  let X := firstOrderAlgEquiv e he D
  let Y := firstOrderAlgEquiv f hf E
  let g := X.symm.toRingHom.comp Y.symm.toRingHom
  restrictScalarsComp' (Y.toRingHom.comp g) X.toRingHom _ (by
    rw [← commutatorElement_firstOrderAlgEquiv e he hf D E]
    -- Multiplication of algebra automorphisms composes their underlying ring maps.
    rfl) ≪≫
  Functor.isoWhiskerLeft _ (restrictScalarsComp g Y.toRingHom ≪≫
    Functor.isoWhiskerLeft _ (restrictScalarsComp Y.symm.toRingHom X.symm.toRingHom))

@[simp↓]
theorem mixedRestrictionIso_hom_app_apply (M : ModuleCat B) (x : M) :
    (mixedRestrictionIso he hf D E).hom.app M x = x := (rfl)

@[simp↓]
theorem mixedRestrictionIso_inv_app_apply (M : ModuleCat B) (x : M) :
    (mixedRestrictionIso he hf D E).inv.app M x = x := (rfl)

variable {D E}

/-- The natural comparison indexed by the actual element `b`, so that central changes
of the witness are retained even when the two derivations agree. -/
noncomputable def firstOrderRestrictionInnerIso (b : B) (h : E = D + innerDerivation K b) :
    restrictScalars.{w} (firstOrderAlgEquiv e he D).toRingHom ≅
      restrictScalars (firstOrderAlgEquiv e he E).toRingHom :=
  NatIso.ofComponents (fun M => LinearEquiv.toModuleIso
    (X₁ := (restrictScalars (firstOrderAlgEquiv e he D).toRingHom).obj M)
    (X₂ := (restrictScalars (firstOrderAlgEquiv e he E).toRingHom).obj M)
    (m₁ := ((restrictScalars (firstOrderAlgEquiv e he D).toRingHom).obj M).isModule)
    (m₂ := ((restrictScalars (firstOrderAlgEquiv e he E).toRingHom).obj M).isModule)
    { toFun := fun (x : M) => (1 + e • b) • x
      invFun := fun (x : M) => (1 - e • b) • x
      -- Restriction preserves the carrier. State the two inverse laws using the
      -- original action on M, where multiplication of scalars computes composition.
      left_inv := fun (x : M) => by
        change (1 - e • b) • (1 + e • b) • x = x
        rw [← mul_smul, one_sub_mul, mul_add, mul_one, smul_mul_smul_comm, he]
        simp
      right_inv := fun (x : M) => by
        change (1 + e • b) • (1 - e • b) • x = x
        rw [← mul_smul, mul_one_sub, add_mul, one_mul, smul_mul_smul_comm, he]
        simp
      map_add' := fun (x y : M) => smul_add _ x y
      map_smul' := fun a (x : M) => by
        -- The two module structures are pulled back along the respective automorphisms.
        change (1 + e • b) • firstOrderAlgEquiv e he D a • x =
          firstOrderAlgEquiv e he E a • (1 + e • b) • x
        exact (mul_smul _ _ x).symm.trans
          ((congrArg (· • x) (firstOrderAlgEquiv_intertwine he b h a)).trans (mul_smul _ _ x)) })
    (fun {M N} u => by
      ext x
      exact (u.hom.map_smul (1 + e • b) x).symm)

@[simp↓]
theorem firstOrderRestrictionInnerIso_hom_app_apply (b : B) (h : E = D + innerDerivation K b)
    (M : ModuleCat B) (x : M) :
    (firstOrderRestrictionInnerIso he b h).hom.app M x = (1 + e • b) • x := (rfl)

@[simp↓]
theorem firstOrderRestrictionInnerIso_inv_app_apply (b : B) (h : E = D + innerDerivation K b)
    (M : ModuleCat B) (x : M) :
    (firstOrderRestrictionInnerIso he b h).inv.app M x = (1 - e • b) • x := (rfl)

/-- The zero witness gives the identity comparison. -/
@[simp]
theorem firstOrderRestrictionInnerIso_zero (D : derivationLieAlgebra K B) :
    firstOrderRestrictionInnerIso.{w} he 0 (D := D) (E := D) (by simp) = Iso.refl _ := by
  ext M x
  -- Evaluate on the original carrier, before restriction changes the scalar action.
  have hx (y : M) : (1 + e • (0 : B)) • y = y := by
    simp
  exact hx x

/-- Composition adds the actual witnesses, before passing to inner derivations. -/
theorem firstOrderRestrictionInnerIso_trans {F : derivationLieAlgebra K B} (b c : B)
    (h : E = D + innerDerivation K b) (k : F = E + innerDerivation K c) :
    firstOrderRestrictionInnerIso.{w} he b h ≪≫ firstOrderRestrictionInnerIso he c k =
      firstOrderRestrictionInnerIso he (b + c) (by rw [k, h, map_add, add_assoc]) := by
  ext M x
  -- The two component maps act on the same underlying element of M.
  have aux (y : M) : (1 + e • c) • (1 + e • b) • y = (1 + e • (b + c)) • y := by
    rw [← mul_smul, one_add_mul, mul_add, mul_one, smul_mul_smul_comm]
    simp [he, smul_add, add_assoc]
  exact aux x

variable {D' E' D'' E'' : derivationLieAlgebra K B}

/-- Compare the four twists for two choices of representatives, through the bracket
compositors. The witnesses `b,c` specify changes of `D,E` respectively. -/
noncomputable def mixedRestrictionInnerIso (b c : B)
    (h : D' = D + innerDerivation K b) (k : E' = E + innerDerivation K c) :
    mixedRestriction.{w} he hf D E ≅ mixedRestriction he hf D' E' :=
  (mixedRestrictionIso he hf D E).symm ≪≫
    firstOrderRestrictionInnerIso (e := e * f) (by rw [mul_mul_mul_comm, he, zero_mul])
      (D.val c - E.val b + ⁅b, c⁆) (by rw [h, k, lie_add_innerDerivation]) ≪≫
    mixedRestrictionIso he hf D' E'

@[simp↓]
theorem mixedRestrictionInnerIso_hom_app_apply (b c : B)
    (h : D' = D + innerDerivation K b) (k : E' = E + innerDerivation K c)
    (M : ModuleCat B) (x : M) :
    (mixedRestrictionInnerIso he hf b c h k).hom.app M x =
      (1 + (e * f) • (D.val c - E.val b + ⁅b, c⁆)) • x := (rfl)

@[simp↓]
theorem mixedRestrictionInnerIso_inv_app_apply (b c : B)
    (h : D' = D + innerDerivation K b) (k : E' = E + innerDerivation K c)
    (M : ModuleCat B) (x : M) :
    (mixedRestrictionInnerIso he hf b c h k).inv.app M x =
      (1 - (e * f) • (D.val c - E.val b + ⁅b, c⁆)) • x := (rfl)

/-- The comparison square with the bracket compositor commutes. -/
theorem mixedRestrictionIso_trans_innerIso (b c : B)
    (h : D' = D + innerDerivation K b) (k : E' = E + innerDerivation K c) :
    mixedRestrictionIso.{w} he hf D E ≪≫ mixedRestrictionInnerIso he hf b c h k =
      firstOrderRestrictionInnerIso (e := e * f) (by rw [mul_mul_mul_comm, he, zero_mul])
        (D.val c - E.val b + ⁅b, c⁆) (by rw [h, k, lie_add_innerDerivation]) ≪≫
      mixedRestrictionIso he hf D' E' := by
  simp only [mixedRestrictionInnerIso, Iso.self_symm_id_assoc]

/-- Unchanged representatives give the identity for the zero witnesses. -/
@[simp]
theorem mixedRestrictionInnerIso_zero (D E : derivationLieAlgebra K B) :
    mixedRestrictionInnerIso.{w} he hf 0 0 (D := D) (E := E) (D' := D) (E' := E)
      (by simp) (by simp) = Iso.refl _ := by
  ext M x
  -- Evaluate on the original carrier, before restriction changes the scalar action.
  have hx (y : M) : (1 + (e * f) • (D.val 0 - E.val 0 + ⁅(0 : B), (0 : B)⁆)) • y = y := by
    simp
  exact hx x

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
  congr 3

end TauCeti.derivationLieAlgebra
