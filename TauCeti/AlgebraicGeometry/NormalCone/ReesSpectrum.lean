/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Spectrum
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Iso

/-!
# The normal cone in the relative spectrum of the Rees algebra

Let `i : X ⟶ Y` be an immersion, `j = i.liftCoborder` the closed immersion of `X` into the open
`U = i.coborderRange` of `Y`, and `I` the ideal sheaf of `j`. The normal cone `C_X Y` is the
relative spectrum of the pullback `j^* (⨁ₙ Iⁿ)`, so it has a canonical morphism to
`Spec_U (⨁ₙ Iⁿ)`, which is the base change of `j`. It is a closed immersion, with ideal sheaf the
inverse image of `I`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.normalConeToReesSpec`: the morphism `C_X Y ⟶ Spec_U (⨁ₙ Iⁿ)`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_normalConeToReesSpec`: it is the base change of `j`.
* `AlgebraicGeometry.Scheme.Hom.isClosedImmersion_normalConeToReesSpec` and
  `AlgebraicGeometry.Scheme.Hom.ker_normalConeToReesSpec`: it is a closed immersion, with ideal
  sheaf the inverse image of `I`.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsImmersion i]

/-- The canonical morphism from the normal cone `Spec_X (j^* (⨁ₙ Iⁿ))` of an immersion `i` to the
relative spectrum `Spec_U (⨁ₙ Iⁿ)` of the Rees algebra, where `I` is the ideal sheaf of
`j = i.liftCoborder` in the open `U = i.coborderRange`. -/
def normalConeToReesSpec : i.normalCone ⟶ i.liftCoborder.ker.reesSpec :=
  CommMon.relativeSpecMap (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
      (eqToHom i.normalConeAlgebra_def.symm)).hom ≫
    i.liftCoborder.ker.reesSpecPullbackFst i.liftCoborder

/-- The morphism `normalConeToReesSpec i` is the projection from the relative spectrum of the pulled
back Rees algebra, after unfolding the definition of the normal cone algebra. -/
theorem normalConeToReesSpec_def :
    i.normalConeToReesSpec =
      CommMon.relativeSpecMap (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
          (eqToHom i.normalConeAlgebra_def.symm)).hom ≫
        i.liftCoborder.ker.reesSpecPullbackFst i.liftCoborder :=
  (rfl)

/-- The normal cone is the base change along `i.liftCoborder` of the relative spectrum of the Rees
algebra. -/
theorem isPullback_normalConeToReesSpec :
    IsPullback i.normalConeToReesSpec i.normalConeToBase i.liftCoborder.ker.reesSpecToBase
      i.liftCoborder := by
  let φ := (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
    (eqToHom i.normalConeAlgebra_def.symm)).hom
  have : IsIso (CommMon.relativeSpecMap φ) := CommMon.isIso_relativeSpecMap _
  have h := (i.liftCoborder.ker.isPullback_reesSpecPullbackFst i.liftCoborder).precomp_iso
    (asIso (CommMon.relativeSpecMap φ))
  rw [asIso_hom, CommMon.relativeSpecMap_relativeSpecToBase] at h
  -- `i.normalConeToBase` is by definition the projection of the relative spectrum.
  exact h

/-- The morphism `normalConeToReesSpec i` lies over `i.liftCoborder`. -/
@[reassoc (attr := simp)]
lemma normalConeToReesSpec_toBase :
    i.normalConeToReesSpec ≫ i.liftCoborder.ker.reesSpecToBase =
      i.normalConeToBase ≫ i.liftCoborder :=
  i.isPullback_normalConeToReesSpec.w

/-- The normal cone is a closed subscheme of the relative spectrum of the Rees algebra. -/
instance isClosedImmersion_normalConeToReesSpec : IsClosedImmersion i.normalConeToReesSpec :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) i.isPullback_normalConeToReesSpec.flip
    inferInstance

/-- The ideal sheaf of the normal cone in the relative spectrum of the Rees algebra of `I` is the
inverse image of `I`. -/
theorem ker_normalConeToReesSpec :
    i.normalConeToReesSpec.ker =
      i.liftCoborder.ker.comap i.liftCoborder.ker.reesSpecToBase :=
  IdealSheafData.ker_eq_comap_of_isPullback _ i.isPullback_normalConeToReesSpec

end

end AlgebraicGeometry.Scheme.Hom
