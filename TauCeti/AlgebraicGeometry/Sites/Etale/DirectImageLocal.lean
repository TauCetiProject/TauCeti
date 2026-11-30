/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
import TauCeti.AlgebraicGeometry.Sites.Etale.Pseudofunctor
import TauCeti.CategoryTheory.Sites.CoversTop

/-!
# Étale-local preservation of colimits by small étale direct image

For an étale `j`, inverse image along `j` is restriction along postcomposition, so restricting a
direct image along `j` gives the direct image along the base change of `f`
(`smallEtaleBaseChangeCompMapIso`). Restriction along étale morphisms preserves colimits, and being
a colimit cocone of sheaves is local
(`CategoryTheory.GrothendieckTopology.CoversTop.isColimitOfOverPullback`). Thus the colimit
preservation of direct image can be verified after base change to an étale covering family. No
direct-image adjoints and no colimits in the target sheaf category are assumed.

## References

* Stacks Project, Lemma 59.55.4, Tag 0EYP (the affine-open reduction in the proof).
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (A : Type*) [Category* A]

/-- Direct image preserves colimits of a given shape if its base changes over a small étale
covering family preserve these colimits. -/
lemma preservesColimitsOfShape_smallEtalePushforward_of_coversTop {ι : Type*} (U : ι → Y.Etale)
    (hU : (smallEtaleTopology Y).CoversTop U) (J : Type*) [Category* J]
    (h : ∀ i, PreservesColimitsOfShape J ((pullback.fst (U i).hom f).smallEtalePushforward A)) :
    PreservesColimitsOfShape J (f.smallEtalePushforward A) where
  preservesColimit {F} := ⟨fun {c} hc ↦ by
    let P := f.smallEtalePushforward A
    -- After restriction along an étale `j`, the cocone is the base change of `c` pushed forward
    -- along the base change `f'` of `f`.
    have hloc {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {g' : X' ⟶ X} {j : Y' ⟶ Y} [Etale j]
        (sq : IsPullback f' g' j f) [PreservesColimitsOfShape J (f'.smallEtalePushforward A)] :
        IsColimit ((j.smallEtalePullback A).mapCocone (P.mapCocone c)) := by
      have : Etale g' := MorphismProperty.of_isPullback sq ‹_›
      have := Functor.isContinuous_comp f'.smallEtaleBaseChange g'.smallEtaleMap
        (smallEtaleTopology Y') (smallEtaleTopology X') (smallEtaleTopology X)
      have := Functor.isContinuous_comp j.smallEtaleMap f.smallEtaleBaseChange
        (smallEtaleTopology Y') (smallEtaleTopology Y) (smallEtaleTopology X)
      let e : g'.smallEtalePullback A ⋙ f'.smallEtalePushforward A ≅ P ⋙ j.smallEtalePullback A :=
        Functor.isoWhiskerRight (g'.smallEtalePullbackIsoMapPushforward A) _ ≪≫
          Functor.sheafPushforwardContinuousIso (smallEtaleBaseChangeCompMapIso sq) A
            (smallEtaleTopology Y') (smallEtaleTopology X) ≪≫
          Functor.isoWhiskerLeft P (j.smallEtalePullbackIsoMapPushforward A).symm
      exact IsColimit.mapCoconeEquiv e
        (isColimitOfPreserves (g'.smallEtalePullback A ⋙ f'.smallEtalePushforward A) hc)
    refine ⟨GrothendieckTopology.CoversTop.isColimitOfOverPullback hU _ fun V i a ↦ ?_⟩
    have : PreservesColimitsOfShape J ((pullback.fst (U i).hom f).smallEtalePushforward A) := h i
    -- Restriction to `V` factors through restriction to `U i`, which is a left adjoint.
    let e : (U i).hom.smallEtalePullback A ⋙ a.left.smallEtalePullback A ≅
        (smallEtaleTopology Y).overPullback A V ⋙ (V.overSheafEquiv A).functor :=
      (smallEtalePullbackComp a.left (U i).hom A).symm ≪≫
        smallEtalePullbackCongr (MorphismProperty.Over.w a) A ≪≫ V.smallEtalePullbackIsoOver A
    exact isColimitOfReflects (V.overSheafEquiv A).functor (IsColimit.mapCoconeEquiv e
      (isColimitOfPreserves (a.left.smallEtalePullback A)
        (hloc (IsPullback.of_hasPullback (U i).hom f))))⟩

/-- Finite-colimit preservation by small étale direct image can be checked over the affine open
cover of the target. -/
lemma preservesFiniteColimits_smallEtalePushforward_of_affineOpenCover
    (h : ∀ i : Y.affineOpenCover.I₀,
      PreservesFiniteColimits ((pullback.fst (Y.affineOpenCover.f i) f).smallEtalePushforward A)) :
    PreservesFiniteColimits (f.smallEtalePushforward A) where
  preservesFiniteColimits J _ _ := by
    let V (i : Y.affineOpenCover.I₀) := Etale.mk (Y.affineOpenCover.f i)
    have hV : (smallEtaleTopology Y).CoversTop V := (coversTop_smallEtaleTopology_iff V).mpr
      (fun y ↦ ⟨Y.affineOpenCover.idx y, Y.affineOpenCover.covers y⟩)
    exact f.preservesColimitsOfShape_smallEtalePushforward_of_coversTop A V hV J
      (fun i ↦ (h i).preservesFiniteColimits J)

end AlgebraicGeometry.Scheme.Hom
