/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive
public import TauCeti.Geometry.Shimura.ShimuraData.Pure

/-!
# Pure Shimura data for tori

Every algebraic map from the Deligne torus to the real extension of a rational torus
defines a pure Shimura datum. Its marked class consists of exactly that map. The adjoint
action is trivial and the center quotient is the trivial group, so the Cartan and rational
nontriviality conditions are automatic.
-/

public section

open CategoryTheory

namespace TauCeti.Shimura.PureDatum

noncomputable section

variable (T : TorusCommHopfAlgCat ℚ)
  (h : CommHopfAlgCat.baseChange (K := ℝ) T.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)

/-- The Deligne torus homomorphism projected to a torus's center quotient satisfies SV2. -/
theorem isCartanInvolutionAtI_torusCenterQuotient :
    DeligneTorus.IsCartanInvolutionAtI
      (CommHopfAlgCat.baseChangeMap T.property.reductive.centerQuotientι ≫ h) := by
  let _ := torusCommHopfAlgProperty.isCocomm ℚ T.obj T.property
  apply DeligneTorus.IsCartanInvolutionAtI.of_augmentation_eq_bot
  rw [← CommHopfAlgCat.baseChangeHopfIdeal_augmentation,
    T.property.reductive.augmentation_centerQuotient_eq_bot, CommHopfAlgCat.baseChangeHopfIdeal_bot]

/-- The pure Shimura datum of a rational torus and an algebraic Deligne torus homomorphism. -/
-- The underlying point homomorphisms have the given torus as their target.
@[expose, simps! G X]
def ofTorus : PureDatum :=
  let _ := torusCommHopfAlgProperty.isCocomm ℚ T.obj T.property
  let r := T.property.reductive
  ofHom ⟨T.obj, r⟩ h (DeligneTorus.hasShimuraAdjointHodgeTypes_of_isCocomm h)
    (isCartanInvolutionAtI_torusCenterQuotient T h)
    (IsNontrivialOnRationalQuotients.of_augmentation_eq_bot r.augmentation_centerQuotient_eq_bot)

/-- The point type of a torus datum has its defining homomorphism as its sole element. -/
instance : Unique (ofTorus T h).Point where
  default :=
    let _ := torusCommHopfAlgProperty.isCocomm ℚ T.obj T.property
    let r := T.property.reductive
    ofHom.point ⟨T.obj, r⟩ h (DeligneTorus.hasShimuraAdjointHodgeTypes_of_isCocomm h)
      (isCartanInvolutionAtI_torusCenterQuotient T h)
      (IsNontrivialOnRationalQuotients.of_augmentation_eq_bot r.augmentation_centerQuotient_eq_bot)
  uniq x := by
    let _ := torusCommHopfAlgProperty.isCocomm ℚ T.obj T.property
    exact (ShimuraData.ConjugacyClass.subsingleton_orbit
      (ShimuraData.ConjugacyClass.ofHom h)).elim x _

/-- The unique point of the torus datum is its defining homomorphism. -/
@[simp]
theorem coe_point_ofTorus (x : (ofTorus T h).Point) : x.val = h := by
  simpa only [default, ofHom.coe_point] using
    congrArg (fun y : (ofTorus T h).Point ↦ y.val) (Unique.uniq inferInstance x)

end

end TauCeti.Shimura.PureDatum
