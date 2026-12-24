/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.OverProducts
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.RelativelyAmple

/-!
# Composites and finite products of projective morphisms

Over a quasi-compact quasi-separated base `S`, a composite of projective morphisms `X ⟶ Y ⟶ S` is
projective (`TauCeti.AlgebraicGeometry.IsProjective.comp`): it is proper and carries a relatively
ample line bundle (`IsProjective.exists_isRelativelyAmple_comp`), so it is projective by
`IsProjective.of_isRelativelyAmple`. Hence a finite product in `Over S` of schemes projective over
`S` is projective over `S` (`TauCeti.AlgebraicGeometry.IsProjective.pi_hom`), by
`CategoryTheory.MorphismProperty.over_pi_hom`, as projective morphisms are stable under base
change.

## References

* [The Stacks Project, Lemma 0C4P](https://stacks.math.columbia.edu/tag/0C4P)

## Attribution

`TauCeti.AlgebraicGeometry.IsProjective.pi_hom` is the analogue for `IsProjective` of
`New.Variety.HasProjEmbedding.of_isClosedImmersion_pi` in
`src/Lib/General/Geometry/SerreTheorem.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

universe u

variable {X Y S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]

/-- **A composite of projective morphisms over a quasi-compact quasi-separated base is
projective.** -/
@[stacks 0C4P]
instance IsProjective.comp (f : X ⟶ Y) (g : Y ⟶ S) [IsProjective f] [IsProjective g] :
    IsProjective (f ≫ g) :=
  IsProjective.of_isRelativelyAmple (f ≫ g)
    (IsProjective.exists_isRelativelyAmple_comp f g).choose_spec

/-- **A finite product of projective schemes over a quasi-compact quasi-separated base is
projective over it.** -/
theorem IsProjective.pi_hom {J : Type*} [Finite J] (Z : J → Over S)
    (h : ∀ j, IsProjective (Z j).hom) : IsProjective (∏ᶜ Z).hom :=
  MorphismProperty.over_pi_hom @IsProjective.{u} Z (fun _ _ f (_ : IsIso f) ↦ inferInstance)
    (fun _ _ _ _ ↦ inferInstance) h

end TauCeti.AlgebraicGeometry
