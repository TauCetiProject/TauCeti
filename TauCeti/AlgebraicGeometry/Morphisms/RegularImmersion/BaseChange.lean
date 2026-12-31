/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Regular.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Immersion

/-!
# Base change of regular immersions with flat source

Let `i : X ⟶ P` be a regular immersion of codimension `d` of schemes over `S`, with `X` flat over
`S`, and let `i' : X' ⟶ P'` be its base change along a morphism `S' ⟶ S`. No flatness of `S' ⟶ S` is
assumed. Then `i'` is a regular immersion of codimension `d` if

* `P` is flat and locally of finite presentation over `S`, for example smooth over `S`
  (`Scheme.Hom.IsRegularImmersion.of_isPullback`), or
* `P'` is locally Noetherian (`Scheme.Hom.IsRegularImmersion.of_isPullback_of_isLocallyNoetherian`).

Flatness of `X` over `S` cannot be dropped: for a field `k`, the closed subscheme `t = 0` of
`Spec k[t]`, regarded over `Spec k[t]`, has codimension one, and its base change along `t ↦ 0` is an
isomorphism, of codimension zero. Some finiteness is needed as well (Stacks, Tag 063Z).

## References

* [The Stacks Project, Lemma 31.23.1, Tag 063R](https://stacks.math.columbia.edu/tag/063R)
* [The Stacks Project, Lemma 31.23.4, Tag 063U](https://stacks.math.columbia.edu/tag/063U)
* [The Stacks Project, Section 110.15, Tag 063Z](https://stacks.math.columbia.edu/tag/063Z)
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X P S X' P' S' : Scheme.{u}} {i : X ⟶ P} {p : P ⟶ S} {i' : X' ⟶ P'} {p' : P' ⟶ S'}
  {g : X' ⟶ X} {q : P' ⟶ P} {t : S' ⟶ S} {d : ℕ}

/-- The base change of an immersion factors through a closed immersion into the inverse image `V'`
of the open `V = i.coborderRange`, with ideal sheaf the pullback of the ideal sheaf of `X` in `V`.
-/
private theorem isRegularImmersion_iff_comap_of_isPullback [IsImmersion i] [IsImmersion i']
    (h : IsPullback i' g q i) :
    i'.IsRegularImmersion d ↔
      (i.liftCoborder.ker.comap (q ∣_ i.coborderRange)).IsLocallyRegular d := by
  rw [isRegularImmersion_iff_of_comp_eq i' (liftPreimageCoborder h) _ (liftPreimageCoborder_ι h),
    IdealSheafData.ker_eq_comap_of_isPullback _ (isPullback_liftPreimageCoborder h)]

/-- **Regular immersions with flat source are stable under base change.** Let `i : X ⟶ P` be a
regular immersion of codimension `d` over `S`, with `X` flat over `S` and `P` flat and locally of
finite presentation over `S`. Then the base change `i' : X' ⟶ P'` of `i` along any morphism `S' ⟶ S`
is a regular immersion of codimension `d`. No scheme is assumed Noetherian. -/
theorem IsRegularImmersion.of_isPullback [IsImmersion i] [IsImmersion i']
    (hi : i.IsRegularImmersion d) (h : IsPullback i' g q i) (hP : IsPullback q p' p t)
    [Flat p] [LocallyOfFinitePresentation p] [Flat (i ≫ p)] : i'.IsRegularImmersion d := by
  have := (property_ker_liftCoborder_subschemeι_comp_iff @Flat i p).mpr ‹_›
  rw [isRegularImmersion_iff_comap_of_isPullback h]
  exact (isRegularImmersion_iff.mp hi).comap_of_isPullback
    ((isPullback_morphismRestrict q i.coborderRange).paste_vert hP)

/-- **Base change of a regular immersion with flat source to a locally Noetherian scheme.** Let
`i : X ⟶ P` be a regular immersion of codimension `d` over `S`, with `X` flat over `S`. If the base
change `P'` of `P` along `S' ⟶ S` is locally Noetherian, the base change `i' : X' ⟶ P'` of `i` is a
regular immersion of codimension `d`. The scheme `P` does not have to be flat over `S`. -/
theorem IsRegularImmersion.of_isPullback_of_isLocallyNoetherian [IsImmersion i] [IsImmersion i']
    [IsLocallyNoetherian P'] (hi : i.IsRegularImmersion d) (h : IsPullback i' g q i)
    (hP : IsPullback q p' p t) [Flat (i ≫ p)] : i'.IsRegularImmersion d := by
  have := (property_ker_liftCoborder_subschemeι_comp_iff @Flat i p).mpr ‹_›
  rw [isRegularImmersion_iff_comap_of_isPullback h]
  exact (isRegularImmersion_iff.mp hi).comap_of_isPullback_of_isLocallyNoetherian
    ((isPullback_morphismRestrict q i.coborderRange).paste_vert hP)

end AlgebraicGeometry.Scheme.Hom
