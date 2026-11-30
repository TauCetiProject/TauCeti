/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImageBaseChange
import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits

/-!
# Étale-local preservation of colimits by small étale direct image

After base change to an étale covering family, the direct-image base-change maps are isomorphisms.
The inverse images along the covering family preserve colimits and jointly detect isomorphisms.
Thus the colimit preservation of direct image can be verified after this base change.

## References

* Stacks Project, Lemma 59.55.4, Tag 0EYP (the affine-open reduction in the proof).
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*} (U : ι → Y.Etale)
  (hU : (smallEtaleTopology Y).CoversTop U) (A : Type*) [Category* A]
  [hfAdj : (f.smallEtalePushforward A).IsRightAdjoint]
  [hAdj : ∀ i, ((pullback.fst (U i).hom f).smallEtalePushforward A).IsRightAdjoint]

include hU hfAdj hAdj

/-- Direct image preserves colimits of a given shape if its base changes over a small étale
covering family preserve these colimits. -/
lemma preservesColimitsOfShape_smallEtalePushforward_of_coversTop (J : Type*) [Category* J]
    [HasColimitsOfShape J (Sheaf (smallEtaleTopology Y) A)]
    (h : ∀ i, PreservesColimitsOfShape J ((pullback.fst (U i).hom f).smallEtalePushforward A)) :
    PreservesColimitsOfShape J (f.smallEtalePushforward A) where
  preservesColimit {F} := ⟨fun {c} hc ↦ by
    let P := f.smallEtalePushforward A
    have : HasColimit (F ⋙ P) := HasColimitsOfShape.has_colimit _
    have hF := Scheme.jointlyReflectIsomorphisms_smallEtalePullback U hU A
    exact ⟨hF.jointlyReflectsColimit (c := P.mapCocone c) fun i ↦ by
      let j := (U i).hom
      let f' := pullback.fst j f
      let g' := pullback.snd j f
      have hg' : Etale g' := MorphismProperty.of_isPullback (IsPullback.of_hasPullback j f)
        (inferInstanceAs (Etale j))
      have : PreservesColimitsOfShape J (f'.smallEtalePushforward A) := h i
      have : (f.smallEtalePushforward A).IsRightAdjoint := hfAdj
      have : (f'.smallEtalePushforward A).IsRightAdjoint := hAdj i
      have sq : IsPullback f' g' j f := IsPullback.of_hasPullback j f
      -- Use the direct-image adjunctions supplied for these two morphisms.
      have he := @isIso_smallEtalePushforwardBaseChangeMap_of_isPullback _ _ _ _
        f' g' j f sq (inferInstance : Etale j) A inferInstance hfAdj (hAdj i)
      let e := asIso (f.smallEtalePushforwardBaseChangeMap j f' g' A pullback.condition)
      exact IsColimit.mapCoconeEquiv e.symm
        (isColimitOfPreserves (g'.smallEtalePullback A ⋙ f'.smallEtalePushforward A) hc)⟩⟩

omit hU hfAdj hAdj

section AffineOpenCover

variable (A' : Type*) [Category* A']
  [hfAdj' : (f.smallEtalePushforward A').IsRightAdjoint]
  [hAdj' : ∀ i : Y.affineOpenCover.I₀,
    ((pullback.fst (Y.affineOpenCover.f i) f).smallEtalePushforward A').IsRightAdjoint]
  [hCol : HasFiniteColimits (Sheaf (smallEtaleTopology Y) A')]

include hfAdj' hAdj' hCol

/-- Finite-colimit preservation by small étale direct image can be checked over the affine open
cover of the target. -/
lemma preservesFiniteColimits_smallEtalePushforward_of_affineOpenCover
    (h : ∀ i : Y.affineOpenCover.I₀,
      PreservesFiniteColimits ((pullback.fst (Y.affineOpenCover.f i) f).smallEtalePushforward A')) :
    PreservesFiniteColimits (f.smallEtalePushforward A') where
  preservesFiniteColimits J _ _ := by
    let V (i : Y.affineOpenCover.I₀) := Etale.mk (Y.affineOpenCover.f i)
    have hV : (smallEtaleTopology Y).CoversTop V := (coversTop_smallEtaleTopology_iff V).mpr
      (fun y ↦ ⟨Y.affineOpenCover.idx y, Y.affineOpenCover.covers y⟩)
    let : ∀ i, PreservesFiniteColimits
        ((pullback.fst (V i).hom f).smallEtalePushforward A') := h
    have : HasColimitsOfShape J (Sheaf (smallEtaleTopology Y) A') := hCol.out J
    let : ∀ i, ((pullback.fst (V i).hom f).smallEtalePushforward A').IsRightAdjoint := hAdj'
    exact f.preservesColimitsOfShape_smallEtalePushforward_of_coversTop V hV A' J
      (fun i ↦ inferInstance)

end AffineOpenCover

end AlgebraicGeometry.Scheme.Hom
