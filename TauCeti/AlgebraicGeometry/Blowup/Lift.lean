/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor

/-!
# Lifting closed subschemes to blowups

A closed immersion lifts to a closed immersion in the blowup when the center restricts to an
effective Cartier divisor. The lifted immersion identifies its source with the strict transform.
The exceptional ideal on the blowup restricts along this lift to the inverse image of the
center ideal on the source.

Adapted from [QPainleve, Blowup/StrictTransform/Basic](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/StrictTransform/Basic.lean)
and [Blowup/StrictTransform/RegularCurve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/StrictTransform/RegularCurve.lean)
(Apache-2.0). See [Stacks, Lemma 31.34.2](https://stacks.math.columbia.edu/tag/080E).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {C X : Scheme.{u}} (I : X.IdealSheafData) (i : C ⟶ X)

/-- The exceptional ideal on the blowup restricts along a lift to the inverse image of
the center ideal. -/
@[simp]
theorem comap_blowupLift_exceptional (hi : (I.comap i).IsEffectiveCartier) :
    (I.comap I.blowupToBase).comap (I.blowupLift i hi) = I.comap i := by
  rw [← comap_comp, blowupLift_blowupToBase]

/-- If the center restricts to an effective Cartier divisor, the lift of a closed immersion
to the blowup is a closed immersion. -/
theorem isClosedImmersion_blowupLift [IsClosedImmersion i] (hi : (I.comap i).IsEffectiveCartier) :
    IsClosedImmersion (I.blowupLift i hi) := by
  have : IsIso (I.comap i).blowupToBase := (isIso_blowupToBase_iff _).mpr hi
  rw [blowupLift_eq_inv_blowupToBase_comp_blowupMap]
  infer_instance

/-- The kernel of the lift cuts out the strict transform when the original map is a closed
immersion. -/
@[simp]
theorem ker_blowupLift (hi : (I.comap i).IsEffectiveCartier) :
    (I.blowupLift i hi).ker = (I.blowupMap i).ker := by
  have : IsIso (I.comap i).blowupToBase := (isIso_blowupToBase_iff _).mpr hi
  rw [blowupLift_eq_inv_blowupToBase_comp_blowupMap, Scheme.Hom.ker_comp_of_isIso]

variable [IsClosedImmersion i]

/-- The strict transform of a closed subscheme on which the center is effective Cartier
is canonically isomorphic to the original subscheme via the blowup projection. -/
noncomputable def blowupStrictTransformIso (hi : (I.comap i).IsEffectiveCartier) :
    (I.blowupMap i).ker.subscheme ≅ C :=
  have : IsIso (I.comap i).blowupToBase := (isIso_blowupToBase_iff _).mpr hi
  (asIso (I.blowupMap i).toImage).symm ≪≫ asIso (I.comap i).blowupToBase

/-- The inverse of the strict-transform isomorphism followed by the strict-transform immersion
is the lift to the blowup. -/
@[reassoc (attr := simp)]
theorem blowupStrictTransformIso_inv_subschemeι (hi : (I.comap i).IsEffectiveCartier) :
    (I.blowupStrictTransformIso i hi).inv ≫ (I.blowupMap i).ker.subschemeι = I.blowupLift i hi := by
  have : IsIso (I.comap i).blowupToBase := (isIso_blowupToBase_iff _).mpr hi
  rw [blowupStrictTransformIso, Iso.trans_inv, Iso.symm_inv, asIso_inv, asIso_hom,
    Category.assoc, blowupLift_eq_inv_blowupToBase_comp_blowupMap]
  exact congrArg (inv (I.comap i).blowupToBase ≫ ·) (I.blowupMap i).toImage_imageι

/-- The strict-transform isomorphism commutes with the maps to the ambient scheme. -/
@[reassoc (attr := simp)]
theorem blowupStrictTransformIso_hom_comp (hi : (I.comap i).IsEffectiveCartier) :
    (I.blowupStrictTransformIso i hi).hom ≫ i =
      (I.blowupMap i).ker.subschemeι ≫ I.blowupToBase := by
  rw [← cancel_epi (I.blowupStrictTransformIso i hi).inv]
  simp

end AlgebraicGeometry.Scheme.IdealSheafData
