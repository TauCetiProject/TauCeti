/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.WeilRestriction
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-!
# Incidence and equality loci of closed subschemes

Let `f : X ⟶ S` be a morphism of schemes and let `I`, `J` be ideal sheaves on `X` whose closed
subscheme `V(J)` is finite locally free over `S` (finite, flat and locally of finite presentation).
For a base change `X' = X ×_S S'` along `t : S' ⟶ S`, the inverse image of `V(J)` may or may not
be contained in the inverse image of `V(I)`. This file shows that the condition is closed on the
base: there is an ideal sheaf `incidenceLocus f I J` on `S` such that `V(J)_{S'} ⊆ V(I)_{S'}`,
that is `I.comap g ≤ J.comap g`, exactly when `t` factors through its closed subscheme
(`AlgebraicGeometry.Scheme.IdealSheafData.incidenceLocus_le_ker_iff_of_isPullback`). It is the
Weil restriction along `V(J) ⟶ S` of the inverse image of `V(I)` in `V(J)`.

When both `V(I)` and `V(J)` are finite locally free over `S`, the **equality locus**
`equalityLocus f I J`, the supremum of the two incidence loci, is the closed subscheme of `S` over
which the two closed subschemes agree (`equalityLocus_le_ker_iff_of_isPullback`). Both loci are
compatible with arbitrary base change (`comap_incidenceLocus`, `comap_equalityLocus`).

The methods in `IsWeilRestriction` give the factorization tests and base-change formulas
whenever the corresponding incidence functors are represented. For equality both directional
incidences must be represented. For finite locally free families this follows from projectivity
of sections on affine opens. The finite locally free specializations retain their rewrite rules.

The main application is to relative effective Cartier divisors `D`, `D'` on a proper relative
curve `C ⟶ S`, which are finite locally free over `S`
(`AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeEffectiveCartier.isFinite` together with
flatness and finite presentation). Then `incidenceLocus` is the universal incidence locus
`D' ≤ D` and `equalityLocus` the universal equality locus `D' = D`: the closed subschemes of the
base over which one divisor is contained in, respectively equal to, the other. No hypothesis
is placed on `S`, which may be nonreduced: equality is tested scheme-theoretically, not on
geometric fibres.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.incidenceLocus f I J`: the ideal sheaf on `S` of the
  locus over which `V(J)` is contained in `V(I)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.equalityLocus f I J`: the ideal sheaf on `S` of the
  locus over which `V(I)` and `V(J)` agree.

## Main results

* `incidenceLocus_le_ker_iff_of_isPullback`, `incidenceLocus_le_ker_iff`: the universal property
  of the incidence locus; `incidenceLocus_eq_bot_iff` is its value over `S` itself.
* `comap_le_comap_pullback_snd_subschemeι_incidenceLocus`: the universal family of the incidence
  locus.
* `comap_incidenceLocus`: the incidence locus commutes with arbitrary base change.
* `equalityLocus_le_ker_iff_of_isPullback`, `equalityLocus_le_ker_iff`, `equalityLocus_eq_bot_iff`,
  `comap_eq_comap_pullback_snd_subschemeι_equalityLocus` and `comap_equalityLocus`: the
  corresponding statements for the equality locus.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapter 1, for relative effective Cartier divisors on
  relative curves and the closed loci where they are contained in, or equal to, one another.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {S X : Scheme.{u}} (f : X ⟶ S)

section Incidence

variable (I J : X.IdealSheafData)

/-- The ideal sheaf on `S` of the **incidence locus** of the closed subschemes `V(J) ⊆ X` and
`V(I) ⊆ X`. When `V(J)` is finite locally free over `S`, a morphism `S' ⟶ S`
factors through its closed subscheme exactly when the inverse image of `V(J)` in the base change
`X ×_S S'` is contained in that of `V(I)`
(`AlgebraicGeometry.Scheme.IdealSheafData.incidenceLocus_le_ker_iff_of_isPullback`). It is the
Weil restriction along `V(J) ⟶ S` of the inverse image of `V(I)` in `V(J)`. -/
noncomputable def incidenceLocus : S.IdealSheafData :=
  (I.comap J.subschemeι).weilRestriction (J.subschemeι ≫ f)

/-- The incidence locus is the Weil restriction along `V(J) ⟶ S` of the inverse image of `V(I)` in
`V(J)`. -/
theorem incidenceLocus_eq_weilRestriction :
    incidenceLocus f I J =
      (I.comap J.subschemeι).weilRestriction (J.subschemeι ≫ f) :=
  (rfl)

/-- If the closed subscheme defined by `J` already lies in the one defined by `I`, their
incidence locus is the whole base for any morphism. -/
theorem incidenceLocus_eq_bot_of_le (h : I ≤ J) : incidenceLocus f I J = ⊥ := by
  have hJ : I.comap J.subschemeι = ⊥ := by
    apply le_bot_iff.mp
    rwa [← le_map_iff_comap_le, map_bot, ker_subschemeι]
  rw [incidenceLocus_eq_weilRestriction, hJ, weilRestriction_bot]

/-- The incidence locus of `V(J)` in itself is all of `S`. -/
@[simp]
theorem incidenceLocus_self : incidenceLocus f J J = ⊥ :=
  incidenceLocus_eq_bot_of_le f J J le_rfl

/-- The incidence locus of `V(J)` in `X` is all of `S`. -/
@[simp]
theorem incidenceLocus_bot : incidenceLocus f ⊥ J = ⊥ :=
  incidenceLocus_eq_bot_of_le f ⊥ J bot_le

/-- Finite locally free families have a represented incidence locus. -/
theorem isWeilRestriction_incidenceLocus [IsFinite (J.subschemeι ≫ f)] [Flat (J.subschemeι ≫ f)]
    [LocallyOfFinitePresentation (J.subschemeι ≫ f)] :
    (incidenceLocus f I J).IsWeilRestriction (J.subschemeι ≫ f) (I.comap J.subschemeι) :=
  isWeilRestriction_weilRestriction _ (J.subschemeι ≫ f).projective_app _

namespace IsWeilRestriction

variable {f} in
/-- A map factors through a represented incidence locus exactly when the pullback of
the closed subscheme of `J` is contained in the pullback of the closed subscheme of `I`. -/
theorem incidenceLocus_le_ker_iff_of_isPullback {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'}
    {t : S' ⟶ S} (H : IsPullback g f' f t)
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι)) :
    incidenceLocus f I J ≤ t.ker ↔ I.comap g ≤ J.comap g :=
  (hJ.comap_le_ker_iff_of_isPullback (J.isPullback_subschemeMap_comap f H).flip
    (subschemeMap_subschemeι _ _ _ _).symm).trans (by rw [ker_subschemeι])

/-- The factorization test for the incidence locus in the canonical pullback. -/
theorem incidenceLocus_le_ker_iff {T : Scheme.{u}} (t : T ⟶ S)
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι)) :
    incidenceLocus f I J ≤ t.ker ↔ I.comap (pullback.snd t f) ≤ J.comap (pullback.snd t f) :=
  incidenceLocus_le_ker_iff_of_isPullback I J (IsPullback.of_hasPullback t f).flip hJ

/-- A represented incidence locus is the whole base exactly when containment already holds. -/
theorem incidenceLocus_eq_bot_iff
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι)) :
    incidenceLocus f I J = ⊥ ↔ I ≤ J := by
  rw [← le_bot_iff, ← Scheme.Hom.ker_eq_bot_of_isIso (𝟙 S),
    incidenceLocus_le_ker_iff_of_isPullback I J (.id_horiz f) hJ, comap_id, comap_id]

/-- Containment holds over the closed subscheme of a represented incidence locus. -/
theorem comap_le_comap_pullback_snd_subschemeι_incidenceLocus
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι)) :
    I.comap (pullback.snd (incidenceLocus f I J).subschemeι f) ≤
      J.comap (pullback.snd (incidenceLocus f I J).subschemeι f) :=
  (incidenceLocus_le_ker_iff f I J _ hJ).1 (ker_subschemeι _).ge

variable {f} in
/-- The inverse image of a represented incidence locus represents the pulled-back family. -/
theorem isWeilRestriction_comap_incidenceLocus {X' S' : Scheme.{u}}
    {g : X' ⟶ X} {f' : X' ⟶ S'} {t : S' ⟶ S}
    (H : IsPullback g f' f t)
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι)) :
    ((incidenceLocus f I J).comap t).IsWeilRestriction ((J.comap g).subschemeι ≫ f')
      ((I.comap g).comap (J.comap g).subschemeι) := by
  have hb := hJ.comap_of_isPullback (J.isPullback_subschemeMap_comap f H).flip
  rwa [← comap_comp, subschemeMap_subschemeι, comap_comp] at hb

variable {f} in
/-- A represented incidence locus commutes with every base change. -/
theorem comap_incidenceLocus {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'} {t : S' ⟶ S}
    (H : IsPullback g f' f t)
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι)) :
    (incidenceLocus f I J).comap t = incidenceLocus f' (I.comap g) (J.comap g) :=
  (isWeilRestriction_comap_incidenceLocus I J H hJ).weilRestriction_eq.symm

variable {f} in
/-- The incidence locus of the pulled-back family represents incidence after any base change. -/
theorem isWeilRestriction_incidenceLocus_of_isPullback {X' S' : Scheme.{u}}
    {g : X' ⟶ X} {f' : X' ⟶ S'} {t : S' ⟶ S}
    (H : IsPullback g f' f t)
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι)) :
    (incidenceLocus f' (I.comap g) (J.comap g)).IsWeilRestriction
      ((J.comap g).subschemeι ≫ f') ((I.comap g).comap (J.comap g).subschemeι) := by
  rw [← comap_incidenceLocus I J H hJ]
  exact isWeilRestriction_comap_incidenceLocus I J H hJ


end IsWeilRestriction

variable [IsFinite (J.subschemeι ≫ f)] [Flat (J.subschemeι ≫ f)]
  [LocallyOfFinitePresentation (J.subschemeι ≫ f)]

variable {f} in
/-- Test inclusion in a pullback square for finite locally free closed subschemes. -/
theorem incidenceLocus_le_ker_iff_of_isPullback {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'}
    {t : S' ⟶ S} (H : IsPullback g f' f t) :
    incidenceLocus f I J ≤ t.ker ↔ I.comap g ≤ J.comap g :=
  IsWeilRestriction.incidenceLocus_le_ker_iff_of_isPullback I J H
    (isWeilRestriction_incidenceLocus f I J)

/-- Test inclusion in the canonical pullback for finite locally free closed subschemes. -/
theorem incidenceLocus_le_ker_iff {T : Scheme.{u}} (t : T ⟶ S) :
    incidenceLocus f I J ≤ t.ker ↔ I.comap (pullback.snd t f) ≤ J.comap (pullback.snd t f) :=
  IsWeilRestriction.incidenceLocus_le_ker_iff f I J t
    (isWeilRestriction_incidenceLocus f I J)

/-- Test inclusion over the base for finite locally free closed subschemes. -/
@[simp]
theorem incidenceLocus_eq_bot_iff :
    incidenceLocus f I J = ⊥ ↔ I ≤ J :=
  IsWeilRestriction.incidenceLocus_eq_bot_iff f I J
    (isWeilRestriction_incidenceLocus f I J)

/-- Apply inclusion to the universal family for finite locally free closed subschemes. -/
theorem comap_le_comap_pullback_snd_subschemeι_incidenceLocus :
    I.comap (pullback.snd (incidenceLocus f I J).subschemeι f) ≤
      J.comap (pullback.snd (incidenceLocus f I J).subschemeι f) :=
  IsWeilRestriction.comap_le_comap_pullback_snd_subschemeι_incidenceLocus f I J
    (isWeilRestriction_incidenceLocus f I J)

variable {f} in
/-- For finite locally free `V(J)`, the inverse image of the incidence locus is the incidence
locus of the pulled-back subschemes. -/
theorem comap_incidenceLocus {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'} {t : S' ⟶ S}
    (H : IsPullback g f' f t) :
    (incidenceLocus f I J).comap t = incidenceLocus f' (I.comap g) (J.comap g) :=
  IsWeilRestriction.comap_incidenceLocus I J H
    (isWeilRestriction_incidenceLocus f I J)

end Incidence

section Equality

variable (I J : X.IdealSheafData)

/-- The ideal sheaf on `S` of the **equality locus** of the closed subschemes `V(I)` and `V(J)` of
`X`. When both subschemes are finite locally free over `S`, a morphism `S' ⟶ S` factors through
its closed subscheme exactly when the inverse images of `V(I)` and `V(J)` in the base change
`X ×_S S'` agree
(`AlgebraicGeometry.Scheme.IdealSheafData.equalityLocus_le_ker_iff_of_isPullback`). It is the
supremum of the two incidence loci, so its closed subscheme is their intersection. -/
noncomputable def equalityLocus : S.IdealSheafData :=
  incidenceLocus f I J ⊔ incidenceLocus f J I

/-- The equality locus is the supremum of the two incidence loci. -/
theorem equalityLocus_eq_sup : equalityLocus f I J = incidenceLocus f I J ⊔ incidenceLocus f J I :=
  (rfl)

/-- The equality locus is symmetric. -/
theorem equalityLocus_comm : equalityLocus f I J = equalityLocus f J I := by
  rw [equalityLocus_eq_sup, equalityLocus_eq_sup, sup_comm]

/-- The equality locus of `V(I)` with itself is all of `S`. -/
@[simp]
theorem equalityLocus_self : equalityLocus f I I = ⊥ := by
  simp [equalityLocus_eq_sup]

namespace IsWeilRestriction

variable {f} in
/-- A map factors through the equality locus exactly when the two pulled-back closed
subschemes agree, provided both incidence functors are represented. -/
theorem equalityLocus_le_ker_iff_of_isPullback {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'}
    {t : S' ⟶ S} (H : IsPullback g f' f t)
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι))
    (hI : (incidenceLocus f J I).IsWeilRestriction
      (I.subschemeι ≫ f) (J.comap I.subschemeι)) :
    equalityLocus f I J ≤ t.ker ↔ I.comap g = J.comap g := by
  rw [equalityLocus_eq_sup, sup_le_iff, incidenceLocus_le_ker_iff_of_isPullback I J H hJ,
    incidenceLocus_le_ker_iff_of_isPullback J I H hI, le_antisymm_iff]

/-- The factorization test for the equality locus in the canonical pullback. -/
theorem equalityLocus_le_ker_iff {T : Scheme.{u}} (t : T ⟶ S)
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι))
    (hI : (incidenceLocus f J I).IsWeilRestriction
      (I.subschemeι ≫ f) (J.comap I.subschemeι)) :
    equalityLocus f I J ≤ t.ker ↔ I.comap (pullback.snd t f) = J.comap (pullback.snd t f) :=
  equalityLocus_le_ker_iff_of_isPullback I J (IsPullback.of_hasPullback t f).flip hJ hI

/-- The equality locus is all of the base exactly when the two closed subschemes agree. -/
theorem equalityLocus_eq_bot_iff
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι))
    (hI : (incidenceLocus f J I).IsWeilRestriction
      (I.subschemeι ≫ f) (J.comap I.subschemeι)) :
    equalityLocus f I J = ⊥ ↔ I = J := by
  rw [equalityLocus_eq_sup, sup_eq_bot_iff, incidenceLocus_eq_bot_iff f I J hJ,
    incidenceLocus_eq_bot_iff f J I hI, le_antisymm_iff]

/-- The two closed subschemes agree over their represented equality locus. -/
theorem comap_eq_comap_pullback_snd_subschemeι_equalityLocus
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι))
    (hI : (incidenceLocus f J I).IsWeilRestriction
      (I.subschemeι ≫ f) (J.comap I.subschemeι)) :
    I.comap (pullback.snd (equalityLocus f I J).subschemeι f) =
      J.comap (pullback.snd (equalityLocus f I J).subschemeι f) :=
  (equalityLocus_le_ker_iff f I J _ hJ hI).1 (ker_subschemeι _).ge

variable {f} in
/-- A represented equality locus commutes with every base change. -/
theorem comap_equalityLocus {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'} {t : S' ⟶ S}
    (H : IsPullback g f' f t)
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι))
    (hI : (incidenceLocus f J I).IsWeilRestriction
      (I.subschemeι ≫ f) (J.comap I.subschemeι)) :
    (equalityLocus f I J).comap t = equalityLocus f' (I.comap g) (J.comap g) := by
  rw [equalityLocus_eq_sup, equalityLocus_eq_sup, comap_sup, comap_incidenceLocus I J H hJ,
    comap_incidenceLocus J I H hI]

end IsWeilRestriction

variable [IsFinite (I.subschemeι ≫ f)] [Flat (I.subschemeι ≫ f)]
  [LocallyOfFinitePresentation (I.subschemeι ≫ f)] [IsFinite (J.subschemeι ≫ f)]
  [Flat (J.subschemeι ≫ f)] [LocallyOfFinitePresentation (J.subschemeι ≫ f)]

variable {f} in
/-- Test equality in a pullback square for finite locally free closed subschemes. -/
theorem equalityLocus_le_ker_iff_of_isPullback {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'}
    {t : S' ⟶ S} (H : IsPullback g f' f t) :
    equalityLocus f I J ≤ t.ker ↔ I.comap g = J.comap g :=
  IsWeilRestriction.equalityLocus_le_ker_iff_of_isPullback I J H
    (isWeilRestriction_incidenceLocus f I J) (isWeilRestriction_incidenceLocus f J I)

/-- Test equality in the canonical pullback for finite locally free closed subschemes. -/
theorem equalityLocus_le_ker_iff {T : Scheme.{u}} (t : T ⟶ S) :
    equalityLocus f I J ≤ t.ker ↔ I.comap (pullback.snd t f) = J.comap (pullback.snd t f) :=
  IsWeilRestriction.equalityLocus_le_ker_iff f I J t
    (isWeilRestriction_incidenceLocus f I J) (isWeilRestriction_incidenceLocus f J I)

/-- Test equality over the base for finite locally free closed subschemes. -/
@[simp]
theorem equalityLocus_eq_bot_iff :
    equalityLocus f I J = ⊥ ↔ I = J :=
  IsWeilRestriction.equalityLocus_eq_bot_iff f I J
    (isWeilRestriction_incidenceLocus f I J) (isWeilRestriction_incidenceLocus f J I)

/-- Apply equality to the universal family for finite locally free closed subschemes. -/
theorem comap_eq_comap_pullback_snd_subschemeι_equalityLocus :
    I.comap (pullback.snd (equalityLocus f I J).subschemeι f) =
      J.comap (pullback.snd (equalityLocus f I J).subschemeι f) :=
  IsWeilRestriction.comap_eq_comap_pullback_snd_subschemeι_equalityLocus f I J
    (isWeilRestriction_incidenceLocus f I J) (isWeilRestriction_incidenceLocus f J I)

variable {f} in
/-- Base-change equality for finite locally free closed subschemes. -/
theorem comap_equalityLocus {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'} {t : S' ⟶ S}
    (H : IsPullback g f' f t) :
    (equalityLocus f I J).comap t = equalityLocus f' (I.comap g) (J.comap g) :=
  IsWeilRestriction.comap_equalityLocus I J H
    (isWeilRestriction_incidenceLocus f I J) (isWeilRestriction_incidenceLocus f J I)

end Equality

end AlgebraicGeometry.Scheme.IdealSheafData
