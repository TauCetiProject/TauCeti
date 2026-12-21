/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

/-!
# Subsheaves of algebraic spaces

Let `ι : G ⟶ F` be a monomorphism of presheaves on schemes, with `G` an fppf sheaf and `F` a
presheaf with representable diagonal and an étale atlas `h_U ⟶ F`, for instance an algebraic
space. If the base change `U ×_F G` of `G` along the atlas is an algebraic space, then `G` is an
algebraic space. Its diagonal is representable because that of `F` is and `ι` is a monomorphism
(`TauCeti.AlgebraicGeometry.Spaces.RepresentableDiagonal.of_mono`), and an étale atlas of
`U ×_F G`, composed with the projection `U ×_F G ⟶ G`, which is a base change of the atlas of `F`,
is an étale atlas of `G`. The sheaf condition on `G` is not inherited: the image presheaf of an
étale atlas `Spec k' ⟶ Spec k`, for a nontrivial finite Galois extension `k'/k`, has base change
`Spec k'` and no section over `Spec k`.

This is how the source of a monomorphism of algebraic stacks over an algebraic space is recognised
as an algebraic space, for instance to show that a composite of monomorphisms of stacks is
representable by algebraic spaces (Stacks, Lemma 100.8.3 (04ZY)).

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_mono`: an fppf sheaf with a monomorphism
  to a presheaf with representable diagonal, whose base change along an étale atlas is an
  algebraic space, is an algebraic space.

## References

* [Stacks Project, Definition 65.6.1](https://stacks.math.columbia.edu/tag/025Y)
* [Stacks Project, Lemma 100.8.3](https://stacks.math.columbia.edu/tag/04ZY)
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {G F : SchemePresheaf.{u}}

/-- **Subsheaves of algebraic spaces.** Let `ι : G ⟶ F` be a monomorphism from an fppf sheaf `G`
to a presheaf `F` with representable diagonal, such as an algebraic space. If for some étale atlas
`a : h_U ⟶ F` the fibre product `U ×_F G`, a presheaf `P` in a pullback square with `a` and `ι`,
is an algebraic space, then `G` is an algebraic space. -/
theorem IsAlgebraicSpace.of_mono (ι : G ⟶ F) [Mono ι] (hG : Presheaf.IsSheaf Scheme.fppfTopology G)
    (hF : RepresentableDiagonal F) {U : Scheme.{u}} {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a)
    {P : SchemePresheaf.{u}} {p₁ : P ⟶ yoneda.obj U} {p₂ : P ⟶ G} (hP : IsPullback p₁ p₂ a ι)
    (hPa : IsAlgebraicSpace P) : IsAlgebraicSpace G := by
  refine ⟨hG, hF.of_mono ι, ?_⟩
  obtain ⟨V, b, hb⟩ := hPa.exists_etaleAtlas
  -- Mathlib's `relative_isStableUnderBaseChange` is a lemma rather than an instance.
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  -- The projection `p₂ : U ×_F G ⟶ G` is a base change of the atlas `a`.
  exact ⟨V, b ≫ p₂, hb.comp (MorphismProperty.of_isPullback hP ha.etale)
    (MorphismProperty.of_isPullback hP ha.surjective)⟩

end TauCeti.AlgebraicGeometry.Spaces
