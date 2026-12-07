/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Reversal
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SkewLaurent
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Reversal
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

/-!
# Reversal of difference modules over skew Laurent operators

Replacing the semilinear operator by its inverse corresponds to changing the
skew Laurent action by exponent negation. The comparison is the identity on
the underlying coefficient modules.

The comparison uses `FrobeniusModuleCat.skewLaurentEquivalence`,
`SkewMonoidAlgebra.laurentReverse` and `RingHom.restrictScalarsIsoOfAddEquiv`.
-/

public noncomputable section

open CategoryTheory Multiplicative SkewMonoidAlgebra

universe u

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {R : Type u} [CommRing R] [action : MulSemiringAction (Multiplicative ℤ) R]

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ))
local notation "D" => SkewMonoidAlgebra R (Multiplicative ℤ)
-- The two operator rings share a carrier, so specify the reversed ring instance explicitly.
local notation "reverseAction" =>
  MulSemiringAction.compHom R (invMonoidHom (α := Multiplicative ℤ))
local notation "reverseRing" => @SkewMonoidAlgebra.instRing R (Multiplicative ℤ) _ _ reverseAction
local notation "reverseEquiv" => @skewLaurentEquivalence R _ reverseAction
local notation "operatorRing" => @SkewMonoidAlgebra.instRing R (Multiplicative ℤ) _ _ action
local notation "reverseHom" =>
  @CoeTC.coe _
    (@RingHom D D (@Semiring.toNonAssocSemiring D (@Ring.toSemiring D operatorRing))
      (@Semiring.toNonAssocSemiring D (@Ring.toSemiring D reverseRing))) _ (laurentReverse R)
local notation "restrictReverse" =>
  @ModuleCat.restrictScalars D D _ reverseRing reverseHom

local notation "revM" M => Functor.obj (reverse σ) M
local notation "revAddEquiv" M => @skewLaurentObjAddEquiv R _ reverseAction (revM M)

local notation "revModule" M => Functor.obj (Equivalence.functor (reverseEquiv)) (revM M)
local notation "operatorModule" M => Functor.obj (Equivalence.functor (skewLaurentEquivalence R)) M

private theorem reverseOperatorAddEquiv (M : FrobeniusModuleCat (σ : R →+* R)) :
    (((revM M).frobeniusEquiv).toAddEquiv : AddAut M.carrier) =
      -M.frobeniusEquiv.toAddEquiv := by
  exact congrArg LinearEquiv.toAddEquiv (reverse_frobeniusEquiv M)

private def reverseSkewLaurentAddEquiv (M : FrobeniusModuleCat (σ : R →+* R)) :
    ↑(revModule M) ≃+ ↑(operatorModule M) := (revAddEquiv M).symm.trans M.skewLaurentObjAddEquiv

private theorem reverseSkewLaurentAddEquiv_smul (M : FrobeniusModuleCat (σ : R →+* R))
    (r : D) (x : ↑(revModule M)) :
    letI : Semiring D := @Ring.toSemiring D reverseRing
    letI : Module D ↑(revModule M) := @ModuleCat.isModule D reverseRing (revModule M)
    reverseSkewLaurentAddEquiv M (reverseHom r • x) =
      letI : Semiring D := @Ring.toSemiring D (inferInstance : Ring D)
      r • reverseSkewLaurentAddEquiv M x := by
  have he (y : ↑(revModule M)) :
      M.skewLaurentObjAddEquiv.symm (reverseSkewLaurentAddEquiv M y) = (revAddEquiv M).symm y :=
    M.skewLaurentObjAddEquiv.symm_apply_apply _
  induction r using SkewMonoidAlgebra.induction_on with
  | zero =>
    rw [map_zero]
    rw [@Module.zero_smul D ↑(revModule M) (@Ring.toSemiring D reverseRing) _
      (@ModuleCat.isModule D reverseRing (revModule M))]
    simp only [map_zero, zero_smul]
  | add r s hr hs =>
    rw [map_add]
    rw [@Module.add_smul D ↑(revModule M) (@Ring.toSemiring D reverseRing) _
      (@ModuleCat.isModule D reverseRing (revModule M))]
    rw [map_add, hr, hs, add_smul]
  | single j a =>
    apply M.skewLaurentObjAddEquiv.symm.injective
    simp only [he, RingEquiv.coe_toRingHom, laurentReverse_single,
      skewLaurentObjAddEquiv_symm_single_smul]
    rw [toAdd_inv]
    have hΦ := reverseOperatorAddEquiv M
    -- The generator of the inverse action is definitionally the inverse generator.
    erw [hΦ]
    have hz : -toAdd j • (-M.frobeniusEquiv.toAddEquiv : AddAut M.carrier) =
        toAdd j • M.frobeniusEquiv.toAddEquiv := by
      rw [neg_zsmul, zsmul_neg, neg_neg]
    exact congrArg (fun g : AddAut M.carrier ↦ a • g ((revAddEquiv M).symm x)) hz

/-- The skew Laurent module of the reversed difference module recovers the original module
by restriction of scalars along exponent negation. -/
def reverseSkewLaurentIso (M : FrobeniusModuleCat (σ : R →+* R)) :
    (restrictReverse).obj (revModule M) ≅ operatorModule M :=
  @RingHom.restrictScalarsIsoOfAddEquiv D D reverseRing _ reverseHom (revModule M)
    (operatorModule M) (reverseSkewLaurentAddEquiv M) (reverseSkewLaurentAddEquiv_smul M)

/-- The comparison applies the two underlying additive identifications. -/
@[simp]
theorem reverseSkewLaurentIso_hom_apply (M : FrobeniusModuleCat (σ : R →+* R))
    (x : ↑((restrictReverse).obj (revModule M))) :
    (reverseSkewLaurentIso M).hom x =
      M.skewLaurentObjAddEquiv ((revAddEquiv M).symm x) :=
  @RingHom.restrictScalarsIsoOfAddEquiv_hom_apply D D reverseRing _ reverseHom (revModule M)
    (operatorModule M) (reverseSkewLaurentAddEquiv M) (reverseSkewLaurentAddEquiv_smul M) x

/-- The inverse comparison applies the additive identifications in the other direction. -/
@[simp]
theorem reverseSkewLaurentIso_inv_apply (M : FrobeniusModuleCat (σ : R →+* R))
    (x : ↑(operatorModule M)) :
    (reverseSkewLaurentIso M).inv x =
      (revAddEquiv M) (M.skewLaurentObjAddEquiv.symm x) :=
  @RingHom.restrictScalarsIsoOfAddEquiv_inv_apply D D reverseRing _ reverseHom (revModule M)
    (operatorModule M) (reverseSkewLaurentAddEquiv M) (reverseSkewLaurentAddEquiv_smul M) x

end TauCeti.FrobeniusModuleCat
