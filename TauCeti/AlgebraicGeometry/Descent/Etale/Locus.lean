/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal
import TauCeti.CategoryTheory.MorphismProperty.Descent

/-!
# Finite morphisms étale over a locus, under faithfully flat base change

A finite morphism of curves `f : X ⟶ Y` is typically étale only away from its branch points: for a
morphism `u : U ⟶ Y`, for instance the inclusion of the complement of the branch points, `f` is
étale over `U` when the base change `X ×_Y U ⟶ U` is étale. Throughout this file, finiteness is a
condition on `f` over the whole of `Y`, while étaleness is only asked of `X ×_Y U ⟶ U`. This file
shows that the conjunction of these two conditions, `f` finite and `X ×_Y U ⟶ U` étale, can be
checked after an fpqc base change `Y' ⟶ Y`
(`TauCeti.AlgebraicGeometry.isFinite_and_etale_pullback_snd_iff_of_isPullback`). The main case is
a field extension `L / E`: a morphism of schemes over `E` is finite, and étale over `U`, exactly
when its base change to `L` is finite, and étale over the base change of `U`
(`TauCeti.AlgebraicGeometry.isFinite_and_etale_pullback_snd_iff_of_isPullback_specAlgebraMap`).

So if the base change to `L` of a model over a subfield `E ⊆ L` is a finite cover that is étale
away from given branch sections, then the model is itself finite, and étale away from those
sections. Geometric integrality passes from the base change to the model in the same way
(`AlgebraicGeometry.GeometricallyIntegral.descendsAlong_surjective`).

## References

* The Stacks Project, Chapter *Descent*, Section *Properties of morphisms local in the fpqc
  topology on the target*, for the descent of finite and of étale morphisms.
-/

public section

open CategoryTheory Limits MorphismProperty AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {X Y X' Y' U U' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X' ⟶ X} {u : U ⟶ Y}
  {u' : U' ⟶ Y'} {b : U' ⟶ U}

/-- **Finiteness, together with étaleness over a locus, descends along fpqc covers.** Let
`f' : X' ⟶ Y'` and `u' : U' ⟶ Y'` be the base changes of `f : X ⟶ Y` and `u : U ⟶ Y` along an
fpqc cover `h : Y' ⟶ Y`. Then `f'` is finite (over all of `Y'`) and `X' ×_{Y'} U' ⟶ U'` is étale
if and only if `f` is finite (over all of `Y`) and `X ×_Y U ⟶ U` is étale. -/
theorem isFinite_and_etale_pullback_snd_iff_of_isPullback {h : Y' ⟶ Y} [IsFpqcCover h]
    (hf : IsPullback a f' f h) (hu : IsPullback b u' u h) :
    IsFinite f' ∧ Etale (pullback.snd f' u') ↔ IsFinite f ∧ Etale (pullback.snd f u) := by
  -- Instance search finds neither these two descent instances nor the locality of `Etale`.
  have : DescendsAlong @IsFinite @IsFpqcCover := IsFpqcCover.descendsAlong _
  have : IsZariskiLocalAtTarget @Etale := HasRingHomProperty.instIsZariskiLocalAtTarget @Etale
  have : DescendsAlong @Etale @IsFpqcCover := IsFpqcCover.descendsAlong _
  exact and_congr (iff_of_isPullback hf.flip ‹IsFpqcCover h›)
    (pullback_snd_iff_of_isPullback hf hu ‹IsFpqcCover h›)

/-- **Field extensions reflect finiteness together with étaleness over a locus.** Let `L / E` be a
field extension and `Y'` the base change to `L` of a scheme `Y` over `E`. Let `f' : X' ⟶ Y'` and
`u' : U' ⟶ Y'` be the base changes of `f : X ⟶ Y` and `u : U ⟶ Y`. Then `f'` is finite (over all
of `Y'`) and `X' ×_{Y'} U' ⟶ U'` is étale if and only if `f` is finite (over all of `Y`) and
`X ×_Y U ⟶ U` is étale. -/
theorem isFinite_and_etale_pullback_snd_iff_of_isPullback_specAlgebraMap {E L : Type u} [Field E]
    [Field L] [Algebra E L] {q : Y ⟶ Spec (.of E)} {q' : Y' ⟶ Spec (.of L)} {p : Y' ⟶ Y}
    (hY : IsPullback p q' q (Spec.algebraMap E L)) (hf : IsPullback a f' f p)
    (hu : IsPullback b u' u p) :
    IsFinite f' ∧ Etale (pullback.snd f' u') ↔ IsFinite f ∧ Etale (pullback.snd f u) :=
  -- `Spec L ⟶ Spec E` is surjective, flat and quasi-compact, hence so is its base change `p`.
  have : IsFpqcCover p := MorphismProperty.of_isPullback hY.flip inferInstance
  isFinite_and_etale_pullback_snd_iff_of_isPullback hf hu

end TauCeti.AlgebraicGeometry
