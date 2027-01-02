/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Comparison
import TauCeti.AlgebraicGeometry.Modules.StrictlyPerfect.KFlat

/-!
# Derived pullback of pseudo-coherent objects

Let `f : X ⟶ Y` be an arbitrary morphism of schemes. The derived pullback
`Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` (`AlgebraicGeometry.Scheme.Hom.derivedPullback`) preserves
pseudo-coherence:

* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentGE_derivedPullback`: `Lf^*` sends
  `m`-pseudo-coherent objects to `m`-pseudo-coherent objects, for every integer `m`;
* `TauCeti.AlgebraicGeometry.PseudoCoherence.IsPseudoCoherentComplex.derivedPullback`: hence it
  preserves pseudo-coherence.

No hypothesis on `f` or on the schemes is needed: `m`-pseudo-coherence is the local criterion of
`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentGE`.

A strictly perfect complex is K-flat
(`AlgebraicGeometry.Scheme.Modules.isKFlat_of_isStrictlyPerfect`), so its derived pullback is its
termwise pullback, which is again strictly perfect
(`AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect_pullback`). Let `E` be an object of
`D(𝒪_Y)`, `x` a point of `X`, and `U ∋ f x` an open carrying a strictly perfect complex `P` with a
morphism `P ⟶ E|_U` whose cone has no cohomology in degrees `≥ m`. Open base change for the
derived pullback (`AlgebraicGeometry.Scheme.Hom.restrictDerivedPullbackIso`) identifies the
restriction of `Lf^* E` to `f ⁻¹ᵁ U` with `L(f ∣_ U)^* (E|_U)`, which receives the derived pullback
of `P ⟶ E|_U` from the termwise pullback of `P`. Its cone again has no cohomology in degrees `≥ m`,
because `Lf^*` is triangulated and right t-exact
(`AlgebraicGeometry.Scheme.Hom.rightTExact_derivedPullback`).

## References

* [Stacks Project, Section 20.47](https://stacks.math.columbia.edu/tag/08CB), whose pullback lemma
  for `m`-pseudo-coherent objects is proved here, and
  [Lemma 20.46.4](https://stacks.math.columbia.edu/tag/09U6), pullback of strictly perfect
  complexes.
-/

public section

open CategoryTheory DerivedCategory
open TauCeti.AlgebraicGeometry.PseudoCoherence

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]

/-- **Derived pullback preserves `m`-pseudo-coherence.** For an arbitrary morphism of schemes
`f : X ⟶ Y` and an `m`-pseudo-coherent object `E` of `D(𝒪_Y)`, the derived pullback `Lf^* E` is
`m`-pseudo-coherent. -/
theorem isPseudoCoherentGE_derivedPullback (f : X ⟶ Y) {m : ℤ} {E : DerivedCategory Y.Modules}
    (hE : isPseudoCoherentGE Y m E) : isPseudoCoherentGE X m (f.derivedPullback.obj E) := by
  refine (isPseudoCoherentGE_iff _ _).2 fun x ↦ ?_
  obtain ⟨U, hx, P, hP, g, hg⟩ := (isPseudoCoherentGE_iff _ E).1 hE (f x)
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  have := isKFlat_of_isStrictlyPerfect hP
  exact ⟨f ⁻¹ᵁ U, hx, _, isStrictlyPerfect_pullback (f ∣_ U) hP,
    ((f ∣_ U).derivedPullbackKFlatIso P).inv ≫ (f ∣_ U).derivedPullback.map g ≫
      ((Scheme.Hom.restrictDerivedPullbackIso f U).app E).inv,
    MorphismProperty.RespectsIso.precomp _ _ _ (MorphismProperty.RespectsIso.postcomp _ _ _
      (Functor.homologyEpiIsoAbove_map_of_rightTExact _ hg))⟩

/-- **Derived pullback preserves pseudo-coherence.** For an arbitrary morphism of schemes
`f : X ⟶ Y`, the derived pullback `Lf^* E` of a pseudo-coherent object `E` of `D(𝒪_Y)` is
pseudo-coherent. -/
theorem _root_.TauCeti.AlgebraicGeometry.PseudoCoherence.IsPseudoCoherentComplex.derivedPullback
    {E : DerivedCategory Y.Modules} (hE : IsPseudoCoherentComplex E) (f : X ⟶ Y) :
    IsPseudoCoherentComplex (f.derivedPullback.obj E) :=
  isPseudoCoherentComplex_iff_forall_isPseudoCoherentGE.2 fun _ ↦
    isPseudoCoherentGE_derivedPullback f
      (isPseudoCoherentComplex_iff_forall_isPseudoCoherentGE.1 hE _)

end AlgebraicGeometry.Scheme.Modules
