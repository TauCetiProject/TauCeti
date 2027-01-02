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
on schemes, so being smooth, étale, flat, locally of finite type or locally of finite presentation
is; so are representability by schemes with a property stable under base change, surjectivity on
points, and the conjunction of two such properties. In particular, being smooth and surjective, and
being étale and surjective, are tested on schemes; étale atlases have both properties.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.IsTestedOnSchemes`: properties of morphisms tested on schemes
  over the target.
* `TauCeti.AlgebraicGeometry.Spaces.presheaf_iff_forall_pullback_snd`: being representable by
  schemes with a property is tested on schemes, for a morphism of arbitrary presheaves.
* `TauCeti.AlgebraicGeometry.Spaces.IsTestedOnSchemes.etaleLocal`,
  `TauCeti.AlgebraicGeometry.Spaces.IsTestedOnSchemes.presheaf`,
  `TauCeti.AlgebraicGeometry.Spaces.IsTestedOnSchemes.surjectiveOnPoints`,
  `TauCeti.AlgebraicGeometry.Spaces.IsTestedOnSchemes.inf`: the instances.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.smoothSpace_inf_surjectiveOnPoints`,
  `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.isEtaleSpace_inf_surjectiveOnPoints`: étale atlases
  are smooth and surjective, and étale and surjective.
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

/-- Let `P` be a property of morphisms of schemes stable under base change. A morphism `f : F ⟶ G`
of presheaves is representable by schemes with base changes satisfying `P` exactly when its base
changes `F ×_G T ⟶ T` to all schemes `T` over `G` are. -/
theorem presheaf_iff_forall_pullback_snd {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {F G : SchemePresheaf.{u}} {f : F ⟶ G} :
    P.presheaf f ↔ ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ G), P.presheaf (pullback.snd f t) := by
  refine ⟨fun h _ t ↦ (relative_isStableUnderBaseChange P).of_isPullback
    (.of_hasPullback f t) h, fun h ↦ relative.of_exists fun T t ↦ ?_⟩
  -- The scheme representing `F ×_G T` is its base change along the identity of `T`.
  have hP := h t
  exact ⟨_, hP.rep.fst (𝟙 (yoneda.obj T)) ≫ pullback.fst f t, hP.rep.snd (𝟙 (yoneda.obj T)),
    by simpa using (hP.rep.isPullback (𝟙 (yoneda.obj T))).paste_horiz (.of_hasPullback f t),
    hP.property_snd _⟩

namespace IsTestedOnSchemes

/-- For a property `P` of morphisms of schemes stable under base change, having `P` étale locally is
tested on schemes over the target. -/
instance etaleLocal (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] :
    IsTestedOnSchemes (EtaleLocal P) :=
  ⟨fun _ hG ↦ EtaleLocal.iff_forall_pullback_snd hG.exists_etaleAtlas⟩

/-- Being smooth is tested on schemes over the target. -/
instance smoothSpace : IsTestedOnSchemes SmoothSpace.{u} :=
  smoothSpace_def ▸ etaleLocal _

/-- Being locally of finite type is tested on schemes over the target. -/
instance locallyOfFiniteTypeSpace : IsTestedOnSchemes LocallyOfFiniteTypeSpace.{u} :=
  locallyOfFiniteTypeSpace_def ▸ etaleLocal _

/-- Being locally of finite presentation is tested on schemes over the target. -/
instance locallyOfFinitePresentationSpace :
    IsTestedOnSchemes LocallyOfFinitePresentationSpace.{u} :=
  locallyOfFinitePresentationSpace_def ▸ etaleLocal _

/-- Being flat is tested on schemes over the target. -/
instance flatSpace : IsTestedOnSchemes FlatSpace.{u} :=
  flatSpace_def ▸ etaleLocal _

/-- Being étale is tested on schemes over the target. -/
instance isEtaleSpace : IsTestedOnSchemes IsEtaleSpace.{u} :=
  isEtaleSpace_def ▸ etaleLocal _

/-- For a property `P` of morphisms of schemes stable under base change, being representable by
schemes with base changes satisfying `P` is tested on schemes over the target. -/
instance presheaf (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] :
    IsTestedOnSchemes P.presheaf :=
  ⟨fun _ _ ↦ presheaf_iff_forall_pullback_snd⟩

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

/-- An étale atlas of an algebraic space is smooth and surjective. -/
theorem EtaleAtlas.smoothSpace_inf_surjectiveOnPoints {F : SchemePresheaf.{u}}
    {W : Scheme.{u}} {w : yoneda.obj W ⟶ F} (hw : EtaleAtlas w) :
    (SmoothSpace ⊓ SurjectiveOnPoints) w :=
  ⟨(IsEtaleSpace.of_etale hw.etale).smoothSpace, hw.surjectiveOnPoints⟩

/-- An étale atlas of an algebraic space, in the sense of morphisms representable by schemes, is
étale and surjective. -/
theorem EtaleAtlas.isEtaleSpace_inf_surjectiveOnPoints {F : SchemePresheaf.{u}}
    {W : Scheme.{u}} {w : yoneda.obj W ⟶ F} (hw : EtaleAtlas w) :
    (IsEtaleSpace ⊓ SurjectiveOnPoints) w :=
  ⟨.of_etale hw.etale, hw.surjectiveOnPoints⟩

end TauCeti.AlgebraicGeometry.Spaces
