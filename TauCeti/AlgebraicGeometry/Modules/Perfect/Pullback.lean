/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Comparison
import TauCeti.Algebra.Homology.Monoidal.KFlat.Total
import TauCeti.AlgebraicGeometry.VectorBundle.Flat

/-!
# Derived pullback of perfect and pseudo-coherent objects

Let `f : X ⟶ Y` be an arbitrary morphism of schemes. The derived pullback
`Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` (`AlgebraicGeometry.Scheme.Hom.derivedPullback`) preserves the local
finiteness conditions on objects of the derived category:

* `AlgebraicGeometry.Scheme.Modules.isPerfect_derivedPullback`: `Lf^*` sends perfect objects to
  perfect objects;
* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentGE_derivedPullback`: it sends
  `m`-pseudo-coherent objects to `m`-pseudo-coherent objects, for every integer `m`;
* `TauCeti.AlgebraicGeometry.PseudoCoherence.IsPseudoCoherentComplex.derivedPullback`: hence it
  preserves pseudo-coherence.

No hypothesis on `f` or on the schemes is needed: perfectness and pseudo-coherence are the local
criteria of `AlgebraicGeometry.Scheme.Modules.isPerfect` and
`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentGE`.

A strictly perfect complex is bounded with finite locally free, hence flat, terms, so it is K-flat
(`AlgebraicGeometry.Scheme.Modules.isKFlat_of_isStrictlyPerfect`). Its derived pullback is therefore
its termwise pullback, which is again strictly perfect
(`AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect_pullback`). Let `E` be an object of
`D(𝒪_Y)`, `x` a point of `X`, and `U ∋ f x` an open carrying a strictly perfect complex `P` with a
morphism `P ⟶ E|_U`. Open base change for the derived pullback
(`AlgebraicGeometry.Scheme.Hom.restrictDerivedPullbackIso`) identifies the restriction of `Lf^* E`
to `f ⁻¹ᵁ U` with `L(f ∣_ U)^* (E|_U)`, which receives the derived pullback of `P ⟶ E|_U` from the
termwise pullback of `P`. For perfectness this morphism is an isomorphism. For `m`-pseudo-coherence
its cone has no cohomology in degrees `≥ m`, and this is preserved because `Lf^*` is triangulated
and right t-exact (`AlgebraicGeometry.Scheme.Hom.rightTExact_derivedPullback`).

## References

* [Stacks Project, Lemma 20.49.6](https://stacks.math.columbia.edu/tag/09UA), derived pullback of
  perfect complexes, [Lemma 20.46.4](https://stacks.math.columbia.edu/tag/09U6), pullback of
  strictly perfect complexes, and [Section 20.47](https://stacks.math.columbia.edu/tag/08CB), whose
  pullback lemma for `m`-pseudo-coherent objects is proved here in the same way.
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  2.5.1.
-/

public section

open CategoryTheory Limits MonoidalCategory DerivedCategory
open TauCeti.AlgebraicGeometry.PseudoCoherence

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

/-- A strictly perfect complex is K-flat: it is bounded, and its terms are finite locally free,
hence flat. -/
theorem isKFlat_of_isStrictlyPerfect {X : Scheme.{u}} {P : CochainComplex X.Modules ℤ}
    (hP : isStrictlyPerfect X P) : P.IsKFlat := by
  obtain ⟨a, b, _, _⟩ := (CochainComplex.bounded_iff _ P).1 ((isStrictlyPerfect_iff P).1 hP).1
  have (i : ℤ) : PreservesFiniteLimits (tensorLeft (P.X i)) :=
    preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree (((isStrictlyPerfect_iff P).1 hP).2 i)
  exact P.isKFlat_of_bounded_flat a b

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]

/-- **Derived pullback preserves perfectness** (Stacks, Lemma 20.49.6, Tag 09UA). For an arbitrary
morphism of schemes `f : X ⟶ Y`, the derived pullback `Lf^* E` of a perfect object `E` of
`D(𝒪_Y)` is perfect. -/
theorem isPerfect_derivedPullback (f : X ⟶ Y) {E : DerivedCategory Y.Modules}
    (hE : isPerfect Y E) : isPerfect X (f.derivedPullback.obj E) := by
  refine (isPerfect_iff _).2 fun x ↦ ?_
  obtain ⟨U, hx, P, hP, ⟨e⟩⟩ := (isPerfect_iff E).1 hE (f x)
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  have := isKFlat_of_isStrictlyPerfect hP
  -- On `f ⁻¹ᵁ U`, the restriction of `Lf^* E` is `L(f ∣_ U)^* P`, the termwise pullback of `P`.
  exact ⟨f ⁻¹ᵁ U, hx, _, isStrictlyPerfect_pullback (f ∣_ U) hP,
    ⟨((f ∣_ U).derivedPullbackKFlatIso P).symm ≪≫ (f ∣_ U).derivedPullback.mapIso e ≪≫
      ((Scheme.Hom.restrictDerivedPullbackIso f U).app E).symm⟩⟩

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
