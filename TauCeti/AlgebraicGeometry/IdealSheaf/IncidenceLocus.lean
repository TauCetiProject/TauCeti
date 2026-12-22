/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.WeilRestriction.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-!
# Incidence and equality loci of closed subschemes

For a morphism of schemes `f : X ⟶ S` and ideal sheaves `I`, `J` on `X`, the ideal
`incidenceLocus f I J` is the Weil restriction along `V(J) ⟶ S` of the inverse image of
`V(I)` in `V(J)`. The ideal `equalityLocus f I J` is the supremum of the two incidence ideals.
Both ideal sheaves are defined for every morphism.

A witness in `IsWeilRestriction` identifies the closed incidence subscheme by its universal
property. A map `T ⟶ S` factors through it exactly when the pullback of `V(J)` lies in the
pullback of `V(I)`. The witness pulls back along every base change. A witness in each direction
gives the corresponding equality test. When `V(J) ⟶ S` is affine with projective sections on
affine opens of `S`, the incidence witness exists in every projective rank. For finite locally
free families, `incidenceLocus_eq_bot_iff` and `equalityLocus_eq_bot_iff` are simp lemmas.

The main application is to relative effective Cartier divisors `D`, `D'` on a proper relative
curve `C ⟶ S`, which are finite locally free over `S`
(`AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeEffectiveCartier.isFinite` together with
flatness and finite presentation). Then `incidenceLocus` is the universal incidence locus
`D' ≤ D` and `equalityLocus` the universal equality locus `D' = D`: the closed subschemes of the
base over which one divisor is contained in, respectively equal to, the other. No hypothesis
is placed on `S`, which may be nonreduced: equality is tested scheme-theoretically, not on
geometric fibres.

## Main definitions

* `incidenceLocus f I J` is the closed envelope of the condition that the pullback of
  `V(J)` lies in the pullback of `V(I)`.
* `equalityLocus f I J` is the sum of the two incidence ideals, corresponding to the
  intersection of their closed subschemes.

## Main results

* `isWeilRestriction_incidenceLocus` supplies the representing witness for an affine family
  with projective sections over each affine open of the base.
* `IsWeilRestriction.incidenceLocus_le_ker_iff_of_isPullback` tests containment in a pullback.
  The corresponding equality test is `IsWeilRestriction.equalityLocus_le_ker_iff_of_isPullback`.
* `IsWeilRestriction.isWeilRestriction_incidenceLocus_of_isPullback` transports the witness.
  The ideal identities are `IsWeilRestriction.comap_incidenceLocus` and
  `IsWeilRestriction.comap_equalityLocus`.
* `incidenceLocus_eq_bot_of_le` gives the whole base whenever the original containment holds.
  In particular, `equalityLocus_self` gives the whole base for equality with the same subscheme.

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

/-- The ideal of the **incidence locus** is the Weil restriction along `V(J) ⟶ S` of the
inverse image of `V(I)` in `V(J)`. When this Weil restriction is represented, a base map
factors through the locus exactly when the pullback of `V(J)` lies in the pullback of `V(I)`. -/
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

/-- An affine family with projective sections on affine opens has a represented incidence locus. -/
theorem isWeilRestriction_incidenceLocus [IsAffineHom (J.subschemeι ≫ f)]
    (hp : ∀ U : S.affineOpens, letI := ((J.subschemeι ≫ f).app U).hom.toAlgebra
      Module.Projective Γ(S, U) Γ(J.subscheme, (J.subschemeι ≫ f) ⁻¹ᵁ U)) :
    (incidenceLocus f I J).IsWeilRestriction (J.subschemeι ≫ f) (I.comap J.subschemeι) :=
  isWeilRestriction_weilRestriction _ hp _

namespace IsWeilRestriction

variable {f I J}

/-- A map factors through a represented incidence locus exactly when the pullback of
the closed subscheme of `J` is contained in the pullback of the closed subscheme of `I`. -/
theorem incidenceLocus_le_ker_iff_of_isPullback
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι))
    {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'}
    {t : S' ⟶ S} (H : IsPullback g f' f t) :
    incidenceLocus f I J ≤ t.ker ↔ I.comap g ≤ J.comap g :=
  (hJ.comap_le_ker_iff_of_isPullback (J.isPullback_subschemeMap_comap f H).flip
    (subschemeMap_subschemeι _ _ _ _).symm).trans (by rw [ker_subschemeι])

/-- The factorization test for the incidence locus in the canonical pullback. -/
theorem incidenceLocus_le_ker_iff
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι))
    {T : Scheme.{u}} (t : T ⟶ S) :
    incidenceLocus f I J ≤ t.ker ↔ I.comap (pullback.snd t f) ≤ J.comap (pullback.snd t f) :=
  hJ.incidenceLocus_le_ker_iff_of_isPullback (IsPullback.of_hasPullback t f).flip

/-- A represented incidence locus is the whole base exactly when containment already holds. -/
theorem incidenceLocus_eq_bot_iff
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι)) :
    incidenceLocus f I J = ⊥ ↔ I ≤ J := by
  rw [← le_bot_iff, ← Scheme.Hom.ker_eq_bot_of_isIso (𝟙 S),
    hJ.incidenceLocus_le_ker_iff_of_isPullback (.id_horiz f), comap_id, comap_id]

/-- Containment holds over the closed subscheme of a represented incidence locus. -/
theorem comap_le_comap_pullback_snd_subschemeι_incidenceLocus
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι)) :
    I.comap (pullback.snd (incidenceLocus f I J).subschemeι f) ≤
      J.comap (pullback.snd (incidenceLocus f I J).subschemeι f) :=
  (hJ.incidenceLocus_le_ker_iff _).1 (ker_subschemeι _).ge

/-- The inverse image of a represented incidence locus represents the pulled-back family. -/
theorem isWeilRestriction_comap_incidenceLocus
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι))
    {X' S' : Scheme.{u}}
    {g : X' ⟶ X} {f' : X' ⟶ S'} {t : S' ⟶ S}
    (H : IsPullback g f' f t) :
    ((incidenceLocus f I J).comap t).IsWeilRestriction ((J.comap g).subschemeι ≫ f')
      ((I.comap g).comap (J.comap g).subschemeι) := by
  have hb := hJ.comap_of_isPullback (J.isPullback_subschemeMap_comap f H).flip
  rwa [← comap_comp, subschemeMap_subschemeι, comap_comp] at hb

/-- A represented incidence locus commutes with every base change. -/
theorem comap_incidenceLocus
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι))
    {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'} {t : S' ⟶ S}
    (H : IsPullback g f' f t) :
    (incidenceLocus f I J).comap t = incidenceLocus f' (I.comap g) (J.comap g) :=
  (hJ.isWeilRestriction_comap_incidenceLocus H).weilRestriction_eq.symm

/-- The incidence locus of the pulled-back family represents incidence after any base change. -/
theorem isWeilRestriction_incidenceLocus_of_isPullback
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι))
    {X' S' : Scheme.{u}}
    {g : X' ⟶ X} {f' : X' ⟶ S'} {t : S' ⟶ S}
    (H : IsPullback g f' f t) :
    (incidenceLocus f' (I.comap g) (J.comap g)).IsWeilRestriction
      ((J.comap g).subschemeι ≫ f') ((I.comap g).comap (J.comap g).subschemeι) := by
  rw [← hJ.comap_incidenceLocus H]
  exact hJ.isWeilRestriction_comap_incidenceLocus H

end IsWeilRestriction

variable [IsFinite (J.subschemeι ≫ f)] [Flat (J.subschemeι ≫ f)]
  [LocallyOfFinitePresentation (J.subschemeι ≫ f)]

/-- If `V(J)` is finite locally free over `S`, the incidence locus represents the Weil
restriction of the closed subscheme that `V(I)` cuts out on `V(J)`. -/
theorem isWeilRestriction_incidenceLocus_of_finite :
    (incidenceLocus f I J).IsWeilRestriction (J.subschemeι ≫ f) (I.comap J.subschemeι) :=
  isWeilRestriction_incidenceLocus f I J (J.subschemeι ≫ f).projective_app

variable {f} in
/-- If `V(J)` is finite locally free over `S`, the base map of a pullback square factors
through the incidence locus exactly when the pullback of `V(J)` lies in the pullback of `V(I)`. -/
theorem incidenceLocus_le_ker_iff_of_isPullback {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'}
    {t : S' ⟶ S} (H : IsPullback g f' f t) :
    incidenceLocus f I J ≤ t.ker ↔ I.comap g ≤ J.comap g :=
  isWeilRestriction_incidenceLocus_of_finite f I J
    |>.incidenceLocus_le_ker_iff_of_isPullback H

/-- If `V(J)` is finite locally free over `S`, a map `t : T ⟶ S` factors through the
incidence locus exactly when `V(J)` is contained in `V(I)` after base change to `T`. -/
theorem incidenceLocus_le_ker_iff {T : Scheme.{u}} (t : T ⟶ S) :
    incidenceLocus f I J ≤ t.ker ↔ I.comap (pullback.snd t f) ≤ J.comap (pullback.snd t f) :=
  isWeilRestriction_incidenceLocus_of_finite f I J
    |>.incidenceLocus_le_ker_iff t

/-- If `V(J)` is finite locally free over `S`, the incidence locus is all of `S` exactly
when `V(J)` is a closed subscheme of `V(I)`. -/
@[simp]
theorem incidenceLocus_eq_bot_iff :
    incidenceLocus f I J = ⊥ ↔ I ≤ J :=
  isWeilRestriction_incidenceLocus_of_finite f I J
    |>.incidenceLocus_eq_bot_iff

/-- If `V(J)` is finite locally free over `S`, its pullback to the incidence locus is a
closed subscheme of the pullback of `V(I)`. -/
theorem comap_le_comap_pullback_snd_subschemeι_incidenceLocus :
    I.comap (pullback.snd (incidenceLocus f I J).subschemeι f) ≤
      J.comap (pullback.snd (incidenceLocus f I J).subschemeι f) :=
  isWeilRestriction_incidenceLocus_of_finite f I J
    |>.comap_le_comap_pullback_snd_subschemeι_incidenceLocus

variable {f} in
/-- For finite locally free `V(J)`, the inverse image of the incidence locus is the incidence
locus of the pulled-back subschemes. -/
theorem comap_incidenceLocus {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'} {t : S' ⟶ S}
    (H : IsPullback g f' f t) :
    (incidenceLocus f I J).comap t = incidenceLocus f' (I.comap g) (J.comap g) :=
  isWeilRestriction_incidenceLocus_of_finite f I J
    |>.comap_incidenceLocus H

end Incidence

section Equality

variable (I J : X.IdealSheafData)

/-- The ideal of the **equality locus** is the supremum of the two incidence ideals. When
both incidence functors are represented, a base map factors through its closed subscheme
exactly when the pullbacks of `V(I)` and `V(J)` agree. -/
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

variable {f I J}

/-- A map factors through the equality locus exactly when the two pulled-back closed
subschemes agree, provided both incidence functors are represented. -/
theorem equalityLocus_le_ker_iff_of_isPullback
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι))
    (hI : (incidenceLocus f J I).IsWeilRestriction
      (I.subschemeι ≫ f) (J.comap I.subschemeι))
    {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'}
    {t : S' ⟶ S} (H : IsPullback g f' f t) :
    equalityLocus f I J ≤ t.ker ↔ I.comap g = J.comap g := by
  rw [equalityLocus_eq_sup, sup_le_iff, hJ.incidenceLocus_le_ker_iff_of_isPullback H,
    hI.incidenceLocus_le_ker_iff_of_isPullback H, le_antisymm_iff]

/-- The factorization test for the equality locus in the canonical pullback. -/
theorem equalityLocus_le_ker_iff
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι))
    (hI : (incidenceLocus f J I).IsWeilRestriction
      (I.subschemeι ≫ f) (J.comap I.subschemeι))
    {T : Scheme.{u}} (t : T ⟶ S) :
    equalityLocus f I J ≤ t.ker ↔ I.comap (pullback.snd t f) = J.comap (pullback.snd t f) :=
  hJ.equalityLocus_le_ker_iff_of_isPullback hI (IsPullback.of_hasPullback t f).flip

/-- The equality locus is all of the base exactly when the two closed subschemes agree. -/
theorem equalityLocus_eq_bot_iff
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι))
    (hI : (incidenceLocus f J I).IsWeilRestriction
      (I.subschemeι ≫ f) (J.comap I.subschemeι)) :
    equalityLocus f I J = ⊥ ↔ I = J := by
  rw [equalityLocus_eq_sup, sup_eq_bot_iff, hJ.incidenceLocus_eq_bot_iff,
    hI.incidenceLocus_eq_bot_iff, le_antisymm_iff]

/-- The two closed subschemes agree over their represented equality locus. -/
theorem comap_eq_comap_pullback_snd_subschemeι_equalityLocus
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι))
    (hI : (incidenceLocus f J I).IsWeilRestriction
      (I.subschemeι ≫ f) (J.comap I.subschemeι)) :
    I.comap (pullback.snd (equalityLocus f I J).subschemeι f) =
      J.comap (pullback.snd (equalityLocus f I J).subschemeι f) :=
  (hJ.equalityLocus_le_ker_iff hI _).1 (ker_subschemeι _).ge

/-- A represented equality locus commutes with every base change. -/
theorem comap_equalityLocus
    (hJ : (incidenceLocus f I J).IsWeilRestriction
      (J.subschemeι ≫ f) (I.comap J.subschemeι))
    (hI : (incidenceLocus f J I).IsWeilRestriction
      (I.subschemeι ≫ f) (J.comap I.subschemeι))
    {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'} {t : S' ⟶ S}
    (H : IsPullback g f' f t) :
    (equalityLocus f I J).comap t = equalityLocus f' (I.comap g) (J.comap g) := by
  rw [equalityLocus_eq_sup, equalityLocus_eq_sup, comap_sup, hJ.comap_incidenceLocus H,
    hI.comap_incidenceLocus H]

end IsWeilRestriction

variable [IsFinite (I.subschemeι ≫ f)] [Flat (I.subschemeι ≫ f)]
  [LocallyOfFinitePresentation (I.subschemeι ≫ f)] [IsFinite (J.subschemeι ≫ f)]
  [Flat (J.subschemeι ≫ f)] [LocallyOfFinitePresentation (J.subschemeι ≫ f)]

variable {f} in
/-- For `V(I)` and `V(J)` finite locally free over `S`, the base map of a pullback square
factors through the equality locus exactly when the two pulled-back closed subschemes agree. -/
theorem equalityLocus_le_ker_iff_of_isPullback {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'}
    {t : S' ⟶ S} (H : IsPullback g f' f t) :
    equalityLocus f I J ≤ t.ker ↔ I.comap g = J.comap g :=
  isWeilRestriction_incidenceLocus_of_finite f I J
    |>.equalityLocus_le_ker_iff_of_isPullback
    (isWeilRestriction_incidenceLocus_of_finite f J I) H

/-- For `V(I)` and `V(J)` finite locally free over `S`, a map `t : T ⟶ S` factors through
the equality locus exactly when the two closed subschemes agree after base change to `T`. -/
theorem equalityLocus_le_ker_iff {T : Scheme.{u}} (t : T ⟶ S) :
    equalityLocus f I J ≤ t.ker ↔ I.comap (pullback.snd t f) = J.comap (pullback.snd t f) :=
  isWeilRestriction_incidenceLocus_of_finite f I J
    |>.equalityLocus_le_ker_iff
    (isWeilRestriction_incidenceLocus_of_finite f J I) t

/-- For `V(I)` and `V(J)` finite locally free over `S`, the equality locus is all of `S`
exactly when the two closed subschemes agree. -/
@[simp]
theorem equalityLocus_eq_bot_iff :
    equalityLocus f I J = ⊥ ↔ I = J :=
  isWeilRestriction_incidenceLocus_of_finite f I J
    |>.equalityLocus_eq_bot_iff
    (isWeilRestriction_incidenceLocus_of_finite f J I)

/-- For `V(I)` and `V(J)` finite locally free over `S`, their pullbacks to the equality
locus agree as closed subschemes. -/
theorem comap_eq_comap_pullback_snd_subschemeι_equalityLocus :
    I.comap (pullback.snd (equalityLocus f I J).subschemeι f) =
      J.comap (pullback.snd (equalityLocus f I J).subschemeι f) :=
  isWeilRestriction_incidenceLocus_of_finite f I J
    |>.comap_eq_comap_pullback_snd_subschemeι_equalityLocus
    (isWeilRestriction_incidenceLocus_of_finite f J I)

variable {f} in
/-- For `V(I)` and `V(J)` finite locally free over `S`, the inverse image of their equality
locus along `t` is the equality locus of the two pulled-back closed subschemes. -/
theorem comap_equalityLocus {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'} {t : S' ⟶ S}
    (H : IsPullback g f' f t) :
    (equalityLocus f I J).comap t = equalityLocus f' (I.comap g) (J.comap g) :=
  isWeilRestriction_incidenceLocus_of_finite f I J
    |>.comap_equalityLocus
    (isWeilRestriction_incidenceLocus_of_finite f J I) H

end Equality

end AlgebraicGeometry.Scheme.IdealSheafData
