/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.AtlasRelation

/-!
# Descent of algebraic spaces along étale atlases

An fppf sheaf on schemes with an étale atlas is an algebraic space: the representability of its
diagonal, which is part of the definition, follows from the atlas
(`TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_etaleAtlas`). Indeed the atlas is
representable by assumption, so its kernel pair is an étale equivalence relation of schemes, and the
quotient by such a relation has representable diagonal.

It follows that being an algebraic space is étale local on the target: if `α : G ⟶ F` is a morphism
from an fppf sheaf and the base change of `G` along an étale atlas `h_U ⟶ F` is an algebraic space,
then so is `G` (`TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_isPullback_etaleAtlas`). This
applies in particular to subsheaves `G` of an algebraic space `F`. The sheaf condition on `G` is not
inherited: the image presheaf of an étale atlas `Spec k' ⟶ Spec k`, for a nontrivial finite Galois
extension `k'/k`, has base change `Spec k'` and no section over `Spec k`.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_etaleAtlas`: an fppf sheaf with an étale
  atlas is an algebraic space.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_isPullback_etaleAtlas`: an fppf sheaf over
  `F` is an algebraic space if its base change along an étale atlas of `F` is.

## References

* [Stacks Project, Definition 65.6.1](https://stacks.math.columbia.edu/tag/025Y)
* [Stacks Project, Theorem 65.10.5](https://stacks.math.columbia.edu/tag/02WW)
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

/-- **An fppf sheaf with an étale atlas is an algebraic space.** Its diagonal is representable by
schemes, because the kernel pair of the atlas is an étale equivalence relation. -/
theorem IsAlgebraicSpace.of_etaleAtlas {F : SchemePresheaf.{u}}
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F) {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : EtaleAtlas a) : IsAlgebraicSpace F :=
  have := ha.isLocallySurjective
  have := ha.etale_snd a
  .of_isKernelPair hF (ha.relativelyRepresentable.isPullback' a)

/-- **Being an algebraic space is étale local on the target.** Let `α : G ⟶ F` be a morphism from an
fppf sheaf `G` to a presheaf with an étale atlas `a : h_U ⟶ F`. If the fibre product `U ×_F G`, a
presheaf `P` in a pullback square with `a` and `α`, is an algebraic space, then so is `G`. -/
theorem IsAlgebraicSpace.of_isPullback_etaleAtlas {G F P : SchemePresheaf.{u}} {α : G ⟶ F}
    (hG : Presheaf.IsSheaf Scheme.fppfTopology G) {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : EtaleAtlas a) {p₁ : P ⟶ yoneda.obj U} {p₂ : P ⟶ G} (hP : IsPullback p₁ p₂ a α)
    (hPa : IsAlgebraicSpace P) : IsAlgebraicSpace G := by
  obtain ⟨V, b, hb⟩ := hPa.exists_etaleAtlas
  exact .of_etaleAtlas hG (hb.comp_of_isPullback ha.etale ha.surjective hP)

end TauCeti.AlgebraicGeometry.Spaces
