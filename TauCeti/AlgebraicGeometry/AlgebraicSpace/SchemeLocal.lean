/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Etale
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Surjective

/-!
# Properties of morphisms of algebraic spaces tested on schemes over the target

A property `P` of morphisms of presheaves on schemes is *tested on schemes over the target* if a
morphism `f : F ⟶ G` to an algebraic space has `P` exactly when its base changes to all schemes over
`G` have `P` (`TauCeti.AlgebraicGeometry.Spaces.IsTestedOnSchemes`). This is what is needed to pass
from a property of morphisms representable by algebraic spaces, which is defined by base change to
schemes, to a property of base changes to algebraic spaces.

The étale-local extension of a property of morphisms of schemes stable under base change is tested
on schemes, so smooth and étale morphisms are; so is surjectivity on points, and the conjunction of
two such properties.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.IsTestedOnSchemes`: properties of morphisms tested on schemes
  over the target.
* `TauCeti.AlgebraicGeometry.Spaces.IsTestedOnSchemes.etaleLocal`,
  `TauCeti.AlgebraicGeometry.Spaces.IsTestedOnSchemes.surjectiveOnPoints`,
  `TauCeti.AlgebraicGeometry.Spaces.IsTestedOnSchemes.inf`: the instances.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.surjectiveOnPoints`: étale atlases are surjective on
  points.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

/-- A property `P` of morphisms of presheaves on schemes is *tested on schemes over the target* if a
morphism `f : F ⟶ G` to an algebraic space `G` has `P` exactly when the base change
`F ×_G T ⟶ T` has `P` for every scheme `T` over `G`. -/
class IsTestedOnSchemes (P : MorphismProperty SchemePresheaf.{u}) : Prop where
  /-- A morphism to an algebraic space has `P` exactly when its base changes to schemes do. -/
  iff_forall_pullback_snd (P) {F G : SchemePresheaf.{u}} (f : F ⟶ G) (hG : IsAlgebraicSpace G) :
    P f ↔ ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ G), P (pullback.snd f t)

namespace IsTestedOnSchemes

/-- For a property `P` of morphisms of schemes stable under base change, having `P` étale locally is
tested on schemes over the target. -/
instance etaleLocal (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] :
    IsTestedOnSchemes (EtaleLocal P) :=
  ⟨fun _ hG ↦ EtaleLocal.iff_forall_pullback_snd hG.exists_etaleAtlas⟩

/-- Being smooth is tested on schemes over the target. -/
instance smoothSpace : IsTestedOnSchemes SmoothSpace.{u} :=
  smoothSpace_def ▸ etaleLocal _

/-- Being étale is tested on schemes over the target. -/
instance isEtaleSpace : IsTestedOnSchemes IsEtaleSpace.{u} :=
  isEtaleSpace_def ▸ etaleLocal _

/-- Being surjective on points is tested on schemes over the target. -/
instance surjectiveOnPoints : IsTestedOnSchemes SurjectiveOnPoints.{u} :=
  ⟨fun _ _ ↦ SurjectiveOnPoints.iff_forall_pullback_snd⟩

/-- The conjunction of two properties tested on schemes over the target is tested on schemes over
the target. -/
instance inf (P Q : MorphismProperty SchemePresheaf.{u}) [IsTestedOnSchemes P]
    [IsTestedOnSchemes Q] : IsTestedOnSchemes (P ⊓ Q) :=
  ⟨fun f hG ↦ (and_congr (iff_forall_pullback_snd P f hG) (iff_forall_pullback_snd Q f hG)).trans
    ⟨fun h _ t ↦ ⟨h.1 t, h.2 t⟩, fun h ↦ ⟨fun _ t ↦ (h t).1, fun _ t ↦ (h t).2⟩⟩⟩

end IsTestedOnSchemes

/-- An étale atlas of an algebraic space is surjective on points. -/
theorem EtaleAtlas.surjectiveOnPoints {F : SchemePresheaf.{u}} {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) : SurjectiveOnPoints a :=
  SurjectiveOnPoints.iff_surjective_map.2
    ((pointSet.map_surjective_iff ha.relativelyRepresentable).2 ha.surjective)

end TauCeti.AlgebraicGeometry.Spaces
