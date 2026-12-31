/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import TauCeti.AlgebraicGeometry.Modules.StrictlyPerfect.KFlat

/-!
# Derived pullback of perfect objects

Let `f : X ⟶ Y` be an arbitrary morphism of schemes. The derived pullback
`Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` (`AlgebraicGeometry.Scheme.Hom.derivedPullback`) sends perfect objects to
perfect objects (`AlgebraicGeometry.Scheme.Modules.isPerfect_derivedPullback`). No hypothesis on
`f` or on the schemes is needed: perfectness is the local criterion of
`AlgebraicGeometry.Scheme.Modules.isPerfect`. The analogous statement for pseudo-coherence is
`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentGE_derivedPullback`.

A strictly perfect complex is bounded with finite locally free, hence flat, terms, so it is K-flat
(`AlgebraicGeometry.Scheme.Modules.isKFlat_of_isStrictlyPerfect`). Its derived pullback is therefore
its termwise pullback, which is again strictly perfect
(`AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect_pullback`). Let `E` be an object of
`D(𝒪_Y)`, `x` a point of `X`, and `U ∋ f x` an open carrying a strictly perfect complex `P` with a
morphism `P ⟶ E|_U`. Open base change for the derived pullback
(`AlgebraicGeometry.Scheme.Hom.restrictDerivedPullbackIso`) identifies the restriction of `Lf^* E`
to `f ⁻¹ᵁ U` with `L(f ∣_ U)^* (E|_U)`, which receives the derived pullback of `P ⟶ E|_U` from the
termwise pullback of `P`. When `E` is perfect this morphism is an isomorphism.

## References

* [Stacks Project, Lemma 20.49.6](https://stacks.math.columbia.edu/tag/09UA), derived pullback of
  perfect complexes, [Lemma 20.46.4](https://stacks.math.columbia.edu/tag/09U6), pullback of
  strictly perfect complexes.
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  2.5.1.
-/

public section

open CategoryTheory DerivedCategory

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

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

end AlgebraicGeometry.Scheme.Modules
