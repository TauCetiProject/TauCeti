/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.Solid.Reflection

import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Presentable.Adjunction
import TauCeti.CategoryTheory.Limits.Preserves.Filtered
import TauCeti.CategoryTheory.Preadditive.Projective.Internal
import TauCeti.Condensed.Light.InternalHom.Projective
import TauCeti.Condensed.Light.NullSequence.Projective

/-!
# Compact projectivity of the solidified null sequence

The solidification of the reduced free module on the convergent sequence is projective and
finitely presentable for diagrams in the site universe. Projectivity descends along the
reflection because the inclusion of solid modules preserves epimorphisms. Finite
presentability descends because the inclusion preserves filtered colimits.

Internal Hom out of the null-sequence module preserves all colimits in the site universe.
It is exact by internal projectivity. It preserves filtered colimits because its sections
at a test space are represented by the null-sequence module tensored with the free module
on that space.

See Rodríguez Camargo, *Notes on Solid Geometry*, Proposition 3.2.5 and Proposition 4.6.2.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory LightCondensed Opposite

namespace TauCeti

variable (R : Type u) [CommRing R]

/-- The solidification of the null-sequence module is projective in light solid modules. -/
instance projective_lightSolidification_nullSeq :
    Projective ((IsLightSolid (R := R)).ι.leftAdjoint.obj (nullSeq R)) := by
  let P := IsLightSolid (R := R)
  have : P.ι.PreservesEpimorphisms := P.preservesEpimorphisms_ι_of_isNormalMonoCategory
  exact (Adjunction.ofIsRightAdjoint P.ι).map_projective _
    (LightCondMod.projective_of_internallyProjective (nullSeq R))

/-- The solidification of the null-sequence module is finitely presentable for filtered diagrams
in the site universe. -/
instance isFinitelyPresentable_lightSolidification_nullSeq :
    IsFinitelyPresentable.{u} ((IsLightSolid (R := R)).ι.leftAdjoint.obj (nullSeq R)) := by
  let P := IsLightSolid (R := R)
  have : Fact (Cardinal.aleph0 : Cardinal.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsFinitelyPresentable.{u}
      ((lightProfiniteToLightCondSet ⋙ free R).obj (Under.mk inftyPoint.{u}).right) :=
    LightProfinite.isFinitelyPresentable_free R liftedSequence
  have : IsFinitelyPresentable.{u} (nullSeq R) :=
    (reducedLightFreeRetract R (Under.mk inftyPoint)).isCardinalPresentable
      (Cardinal.aleph0 : Cardinal.{u})
  have : P.ι.IsFinitelyAccessible :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr
      ⟨fun J _ _ ↦ inferInstance⟩
  exact (Adjunction.ofIsRightAdjoint P.ι).isCardinalPresentable_leftAdjoint_obj _ _

/-- The sectionwise compactness of internal Hom out of the null-sequence module. -/
private theorem preservesFilteredColimitsOfSize_ihom_nullSeq :
    PreservesFilteredColimitsOfSize.{u, u} (ihom (nullSeq R)) where
  preserves_filtered_colimits J _ _ := by
    let U := sheafToPresheaf (coherentTopology LightProfinite.{u}) (ModuleCat.{u} R)
    have : PreservesColimitsOfShape J (ihom (nullSeq R) ⋙ U) :=
      preservesColimitsOfShape_of_evaluation _ J fun S ↦ by
        let E := (ihom (nullSeq R) ⋙ U) ⋙ (evaluation _ _).obj S
        let X := nullSeq R ⊗ (free R).obj S.unop.toCondensed
        let e : coyoneda.obj (op X) ≅
            E ⋙ forget (ModuleCat.{u} R) ⋙ uliftFunctor.{u + 1, u} :=
          NatIso.ofComponents
            (fun M ↦ Equiv.toIso
              ((tensorHomSectionsAddEquiv R (nullSeq R) M S.unop).toEquiv.trans Equiv.ulift.symm))
            (fun f ↦ by
              ext g
              exact congrArg ULift.up (tensorHomSectionsAddEquiv_postcomp R f S.unop g))
        have : PreservesColimitsOfShape J
            (E ⋙ forget (ModuleCat.{u} R) ⋙ uliftFunctor.{u + 1, u}) :=
          preservesColimitsOfShape_of_natIso e
        exact preservesColimitsOfShape_of_reflects_of_preserves E
          (forget (ModuleCat.{u} R) ⋙ uliftFunctor.{u + 1, u})
    exact preservesColimitsOfShape_of_reflects_of_preserves (ihom (nullSeq R)) U

/-- Internal Hom out of the null-sequence module preserves all colimits in the site universe. -/
instance preservesColimitsOfSize_ihom_nullSeq :
    PreservesColimitsOfSize.{u, u} (ihom (nullSeq R)) := by
  have := preservesFilteredColimitsOfSize_ihom_nullSeq R
  have := (ihom.adjunction (nullSeq R)).right_adjoint_additive
  have := Functor.preservesFiniteColimits_of_preservesHomology (ihom (nullSeq R))
  have : HasColimitsOfSize.{u, u} (LightCondMod R) :=
    IsGrothendieckAbelian.hasColimits (LightCondMod R)
  exact preservesColimitsOfSize_of_finite_and_filtered _

end TauCeti
