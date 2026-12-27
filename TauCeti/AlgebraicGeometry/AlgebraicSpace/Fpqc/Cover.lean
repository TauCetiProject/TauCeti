/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

/-!
# Morphisms representable by fpqc covers

A morphism `b : G' ⟶ G` of presheaves on schemes satisfies `MorphismProperty.presheaf @IsFpqcCover`
if its base changes to schemes are fpqc covers of schemes in the sense of
`TauCeti.AlgebraicGeometry.IsFpqcCover`. Properties of morphisms `F ⟶ G` of algebraic spaces which
are local on the target for the fpqc topology are tested after base change along such morphisms.
Here are the two main sources: the morphisms representable by surjective flat morphisms locally of
finite presentation, that is the fppf covers, and the étale atlases.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {G G' : SchemePresheaf.{u}}

/-- A morphism representable by surjective flat morphisms locally of finite presentation is
representable by fpqc covers. -/
theorem presheaf_isFpqcCover_of_fppf {b : G' ⟶ G}
    (hb : MorphismProperty.presheaf (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) b) :
    MorphismProperty.presheaf @IsFpqcCover b :=
  relative_monotone (fun _ _ _ ⟨⟨_, _⟩, _⟩ ↦ inferInstance) _ hb

/-- An étale atlas is representable by fpqc covers. -/
theorem EtaleAtlas.presheaf_isFpqcCover {V : Scheme.{u}} {b : yoneda.obj V ⟶ G}
    (hb : EtaleAtlas b) : MorphismProperty.presheaf @IsFpqcCover b :=
  relative_monotone (fun _ _ _ ⟨_, _⟩ ↦ inferInstance) _ hb.presheaf_surjective_inf_etale

end TauCeti.AlgebraicGeometry.Spaces
