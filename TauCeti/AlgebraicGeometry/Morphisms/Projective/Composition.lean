/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.RelativelyAmple
public import TauCeti.CategoryTheory.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Composites and finite products of projective morphisms

Over a quasi-compact quasi-separated base `S`, a composite of projective morphisms `X ⟶ Y ⟶ S` is
projective (`TauCeti.AlgebraicGeometry.IsProjective.comp`): it is proper and carries a relatively
ample line bundle (`IsProjective.exists_isRelativelyAmple_comp`), so it is projective by
`IsProjective.of_isRelativelyAmple`. It is enough that `Y` is quasi-compact and quasi-separated
(`TauCeti.AlgebraicGeometry.IsProjective.comp_of_compactSpace`), as `S` can then be replaced by the
scheme-theoretic image of `Y`. Hence a finite product in `Over S` of schemes projective over
`S` is projective over `S` (`TauCeti.AlgebraicGeometry.IsProjective.pi_hom`), by
`CategoryTheory.Over.isClosedUnderFiniteProducts_of_comp`, as projective morphisms are stable under
base change and identities are projective.

A projective morphism followed by a closed immersion is projective over an arbitrary base
(`TauCeti.AlgebraicGeometry.IsProjective.comp_right_of_isClosedImmersion`): for a closed immersion
`i : Y ⟶ S` and a finite-type quasi-coherent module `F` on `Y`, the projective bundle `P(F)` is a
closed subscheme of `P(i_* F)`.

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

variable {X Y S : Scheme.{u}}

open ProjectiveBundles projectiveBundle in
/-- **A projective morphism followed by a closed immersion is projective.** Unlike for composites of
arbitrary projective morphisms, there is no condition on the base. -/
theorem IsProjective.comp_right_of_isClosedImmersion (f : X ⟶ Y) (i : Y ⟶ S) [IsProjective f]
    [IsClosedImmersion i] : IsProjective (f ≫ i) := by
  obtain ⟨F, _, j, _, rfl⟩ := IsProjective.exists_isClosedImmersion (f := f)
  have : F.obj.IsQuasicoherent := F.property
  let G : QuasicoherentSheaf S := ⟨(Scheme.Modules.pushforward i).obj F.obj,
    Scheme.Modules.isQuasicoherent_pushforward F.obj i⟩
  have : G.obj.IsFiniteType := Scheme.Modules.isFiniteType_pushforward_of_isFinite i F.obj
  have := Scheme.Modules.isIso_pullbackPushforwardAdjunction_counit_app i F.obj
  let ε := asIso ((Scheme.Modules.pullbackPushforwardAdjunction i).counit.app F.obj)
  -- `P(F) ≅ P(i^* i_* F)` is the base change of `P(i_* F)` along `i`.
  let q : ((QuasicoherentSheaf.pullback i).obj G).obj ≅ F.obj :=
    eqToIso (QuasicoherentSheaf.pullback_obj_obj i G) ≪≫ ε
  have : IsClosedImmersion (pullbackHom i G) :=
    MorphismProperty.of_isPullback (isPullback i G) ‹IsClosedImmersion i›
  exact ⟨⟨G, inferInstance, j ≫ mapOfEpi q.hom ≫ pullbackHom i G, inferInstance, by simp⟩⟩

/-- **A composite `X ⟶ Y ⟶ S` of projective morphisms is projective if `Y` is quasi-compact and
quasi-separated.** There is no condition on `S`. -/
theorem IsProjective.comp_of_compactSpace [CompactSpace Y] [QuasiSeparatedSpace Y] (f : X ⟶ Y)
    (g : Y ⟶ S) [IsProjective f] [IsProjective g] : IsProjective (f ≫ g) := by
  -- `g` factors through its image, which is quasi-compact and quasi-separated, and the first factor
  -- is the base change of `g` along the monomorphism `g.imageι`.
  have hP : IsPullback (𝟙 Y) g.toImage g g.imageι := .of_horiz_isIso_mono ⟨by simp⟩
  have : IsProjective g.toImage := MorphismProperty.of_isPullback hP ‹_›
  have : Surjective g.toImage :=
    ⟨g.toImage_surjective_of_isClosed_range g.isClosedMap.isClosed_range⟩
  have : CompactSpace g.image := g.toImage.surjective.compactSpace g.toImage.continuous
  have : QuasiSeparatedSpace g.image := quasiSeparatedSpace_of_surjective g.toImage
  obtain ⟨a, ha⟩ := IsProjective.exists_isRelativelyAmple_comp f g.toImage
  have := IsProjective.of_isRelativelyAmple _ ha
  simpa using IsProjective.comp_right_of_isClosedImmersion (f ≫ g.toImage) g.imageι

variable [CompactSpace S] [QuasiSeparatedSpace S]

/-- **A composite of projective morphisms over a quasi-compact quasi-separated base is
projective.** -/
@[stacks 0C4P]
instance IsProjective.comp (f : X ⟶ Y) (g : Y ⟶ S) [IsProjective f] [IsProjective g] :
    IsProjective (f ≫ g) :=
  have := QuasiCompact.compactSpace_of_compactSpace g
  have := quasiSeparatedSpace_of_quasiSeparated g
  .comp_of_compactSpace f g

/-- **A finite product of projective schemes over a quasi-compact quasi-separated base is
projective over it.** -/
theorem IsProjective.pi_hom {J : Type*} [Finite J] (Z : J → Over S)
    (h : ∀ j, IsProjective (Z j).hom) : IsProjective (∏ᶜ Z).hom := by
  have : MorphismProperty.ContainsIdentities @IsProjective.{u} := ⟨fun _ ↦ inferInstance⟩
  -- Instance search cannot unify the class `@IsProjective` with a `MorphismProperty Scheme`
  -- metavariable, so the closure result is supplied by name.
  have := Over.isClosedUnderFiniteProducts_of_comp @IsProjective.{u} (X := S)
    fun _ _ _ _ ↦ inferInstance
  exact (MorphismProperty.overObj @IsProjective.{u}).prop_product h

end TauCeti.AlgebraicGeometry
