/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.RingTheory.Filtration
public import TauCeti.AlgebraicGeometry.IdealSheaf.WeilRestriction.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# The agreement locus of two morphisms

Let `f : X ⟶ S` be a morphism of schemes and let `a b : X ⟶ Y` be two morphisms which agree
after a separated morphism `q : Y ⟶ Z`, for instance two `S`-morphisms into a separated
`S`-scheme. Their equalizer is then a closed subscheme of `X` (Stacks, Tag 01KM), and a morphism
`h : W ⟶ X` equalizes `a` and `b` exactly when it factors through it
(`AlgebraicGeometry.ker_equalizer_ι_le_ker_iff`).

The ideal `agreementLocus f a b` on `S` is the Weil restriction along `f` of this closed
subscheme. When the Weil restriction is represented, for instance when `f` is finite locally
free, it represents the functor of points of `S` over which `a` and `b` agree: a morphism
`t : T ⟶ S` factors through its closed subscheme exactly when the base changes of `a` and `b` to
`X ×_S T` agree (`Scheme.IdealSheafData.agreementLocus_le_ker_iff`). So the agreement locus is the
closed subscheme of the base universal for the equality `a = b`, and it commutes with every base
change (`Scheme.IdealSheafData.comap_agreementLocus`). No hypothesis is placed on `S`, which may be
nonreduced: equality is tested scheme-theoretically, not on geometric fibres.

Over a cofiltered limit `S = lim Dⱼ` of quasi-compact schemes with affine transition maps, let
`f : X ⟶ Dᵢ` be quasi-compact and let `a` and `b` be morphisms over a member `Dᵢ` into a scheme
locally of finite type over `Dᵢ`. The projection `S ⟶ Dᵢ` factors through the agreement locus as
soon as `a` and `b` agree on the base change of `X` to `S`, and then so does the transition map
`Dⱼ ⟶ Dᵢ` for some `j ⟶ i` (`CategoryTheory.Limits.IsLimit.exists_agreementLocus_le_ker_map`,
Stacks, Tag 01ZC).

The ideal `agreementLocus f a b` always defines a closed subscheme of `S`; separatedness is needed
for the functor of points over which `a` and `b` agree to be represented by a closed subscheme.
For the affine line with doubled origin over `S = 𝔸¹`, with `X = S` and `a`, `b` the two sections
through the two origins, the base changes of `a` and `b` agree exactly over the open complement of
the origin, which is not closed.

Finiteness of `f` cannot be replaced by flatness and finite presentation. Let `f` be the inclusion
`Spec R[1/r] ⟶ Spec R` of a basic open, an open immersion, and let `a` and `b` be its composites
with the two components `Spec R ⟶ Spec (R × R) = Spec R ⊔ Spec R`, which are disjoint. Then `a` and
`b` agree on `X ×_S T` exactly when it is empty, that is when `r` vanishes at every point of `T`.
Every `Spec R/(rⁿ)` has this property while, for `r` not nilpotent, `S` itself does not; when
`⋂ₙ (rⁿ) = 0`, for instance for a nonzero nonunit of a noetherian domain such as `2 ∈ ℤ`, no closed
subscheme of `S` represents the functor
(`Scheme.IdealSheafData.not_exists_forall_le_ker_iff_pullback_snd_Spec_away`).

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.agreementLocus f a b`: the Weil restriction along `f`
  of the equalizer of `a` and `b`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.isWeilRestriction_agreementLocus`: the agreement locus
  is represented for an affine `f` with projective sections over the affine opens of `S`.
* `AlgebraicGeometry.Scheme.IdealSheafData.agreementLocus_le_ker_iff_of_isPullback` and
  `agreementLocus_le_ker_iff`: for finite locally free `f` and `a`, `b` agreeing after a separated
  morphism, the base map of a pullback square factors through the agreement locus exactly when
  `a` and `b` agree on the base change.
* `AlgebraicGeometry.Scheme.IdealSheafData.agreementLocus_eq_bot_iff`: for finite locally free `f`
  and `a`, `b` agreeing after a separated morphism, the agreement locus is all of `S` exactly when
  `a = b`.
* `AlgebraicGeometry.Scheme.IdealSheafData.comap_agreementLocus`: for finite locally free `f` and
  `a`, `b` agreeing after a separated morphism, the inverse image of the agreement locus along any
  base change is the agreement locus of the base-changed morphisms.
* `AlgebraicGeometry.Scheme.IdealSheafData.agreementLocus_le_ker_of_isPullback`: for every `f`,
  the base map of a pullback square on which `a` and `b` agree factors through the agreement locus.
* `AlgebraicGeometry.Scheme.IdealSheafData.not_exists_forall_le_ker_iff_pullback_snd_Spec_away`
  and `not_exists_forall_le_ker_iff_pullback_snd_Spec_away_of_isDomain`: along the flat, finitely
  presented inclusion of a basic open `Spec R[1/r] ⟶ Spec R`, with `R` `r`-adically separated and
  `r` not nilpotent, no closed subscheme of the base represents the agreement of two morphisms.
* `CategoryTheory.Limits.IsLimit.exists_agreementLocus_le_ker_map`: if two morphisms over a
  member `Dᵢ` of a cofiltered limit agree over the limit, then some transition map `Dⱼ ⟶ Dᵢ`
  factors through their agreement locus.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.6, for closed conditions
  on finite locally free families.
* The Stacks Project, [Tag 01KM](https://stacks.math.columbia.edu/tag/01KM) and
  [Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

namespace Scheme.IdealSheafData

variable {S X Y Z : Scheme.{u}} (f : X ⟶ S) (a b : X ⟶ Y)

/-- The ideal of the **agreement locus** of `a b : X ⟶ Y` along `f : X ⟶ S`: the Weil restriction
along `f` of the equalizer of `a` and `b`. When this Weil restriction is represented and the
equalizer is closed, a map `t : T ⟶ S` factors through the locus exactly when `a` and `b` agree on
`X ×_S T` (`Scheme.IdealSheafData.agreementLocus_le_ker_iff`). -/
noncomputable def agreementLocus : S.IdealSheafData :=
  (equalizer.ι a b).ker.weilRestriction f

/-- The agreement locus is the Weil restriction along `f` of the equalizer of `a` and `b`. -/
theorem agreementLocus_eq_weilRestriction :
    agreementLocus f a b = (equalizer.ι a b).ker.weilRestriction f :=
  (rfl)

/-- A morphism agrees with itself on all of `S`. -/
@[simp]
theorem agreementLocus_self : agreementLocus f a a = ⊥ := by
  rw [agreementLocus_eq_weilRestriction, Scheme.Hom.ker_eq_bot_of_isIso, weilRestriction_bot]

/-- The agreement locus is symmetric. -/
theorem agreementLocus_comm : agreementLocus f a b = agreementLocus f b a := by
  have key (a b : X ⟶ Y) : (equalizer.ι a b).ker ≤ (equalizer.ι b a).ker :=
    ker_equalizer_ι_le_ker_of_comp_eq (equalizer.condition b a).symm
  rw [agreementLocus_eq_weilRestriction, agreementLocus_eq_weilRestriction,
    le_antisymm (key a b) (key b a)]

/-- The base map of a pullback square factors through the agreement locus whenever `a` and `b`
agree on the base change of `X`. This holds for every `f`; the converse needs the locus to be
represented (`Scheme.IdealSheafData.agreementLocus_le_ker_iff_of_isPullback`). -/
theorem agreementLocus_le_ker_of_isPullback {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'}
    {t : S' ⟶ S} (H : IsPullback g f' f t) (h : g ≫ a = g ≫ b) :
    agreementLocus f a b ≤ t.ker := by
  refine weilRestriction_le_ker_of_le f _ t ?_
  refine ker_equalizer_ι_le_ker_of_comp_eq ?_
  rw [← H.flip.isoPullback_inv_snd, Category.assoc, Category.assoc, h]

/-- For an affine `f` with projective sections over the affine opens of `S`, the agreement locus
represents the Weil restriction of the equalizer of `a` and `b`. -/
theorem isWeilRestriction_agreementLocus [IsAffineHom f]
    (hf : ∀ U : S.affineOpens, letI := (f.app U).hom.toAlgebra
      Module.Projective Γ(S, U) Γ(X, f ⁻¹ᵁ U)) :
    (agreementLocus f a b).IsWeilRestriction f (equalizer.ι a b).ker :=
  isWeilRestriction_weilRestriction f hf _

namespace IsWeilRestriction

variable {f a b}

/-- If the agreement locus is represented and `a`, `b` agree after a separated morphism, the base
map of a pullback square factors through the agreement locus exactly when `a` and `b` agree on
the base change of `X`. -/
theorem agreementLocus_le_ker_iff_of_isPullback
    (hJ : (agreementLocus f a b).IsWeilRestriction f (equalizer.ι a b).ker) {q : Y ⟶ Z}
    [IsSeparated q] (hab : a ≫ q = b ≫ q) {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'}
    {t : S' ⟶ S} (H : IsPullback g f' f t) :
    agreementLocus f a b ≤ t.ker ↔ g ≫ a = g ≫ b := by
  have := isClosedImmersion_equalizer_ι q hab
  rw [hJ.le_ker_iff_of_isPullback H.flip, ker_equalizer_ι_le_ker_iff]

/-- The factorization test for a represented agreement locus in the canonical pullback. -/
theorem agreementLocus_le_ker_iff
    (hJ : (agreementLocus f a b).IsWeilRestriction f (equalizer.ι a b).ker) {q : Y ⟶ Z}
    [IsSeparated q] (hab : a ≫ q = b ≫ q) {T : Scheme.{u}} (t : T ⟶ S) :
    agreementLocus f a b ≤ t.ker ↔ pullback.snd t f ≫ a = pullback.snd t f ≫ b :=
  hJ.agreementLocus_le_ker_iff_of_isPullback hab (IsPullback.of_hasPullback t f).flip

/-- A represented agreement locus is all of `S` exactly when the two morphisms are equal. -/
theorem agreementLocus_eq_bot_iff
    (hJ : (agreementLocus f a b).IsWeilRestriction f (equalizer.ι a b).ker) {q : Y ⟶ Z}
    [IsSeparated q] (hab : a ≫ q = b ≫ q) :
    agreementLocus f a b = ⊥ ↔ a = b := by
  rw [← le_bot_iff, ← Scheme.Hom.ker_eq_bot_of_isIso (𝟙 S),
    hJ.agreementLocus_le_ker_iff_of_isPullback hab (.id_horiz f), Category.id_comp,
    Category.id_comp]

/-- The two morphisms agree on the base change of `X` to a represented agreement locus. -/
theorem pullback_snd_subschemeι_agreementLocus_comp_eq
    (hJ : (agreementLocus f a b).IsWeilRestriction f (equalizer.ι a b).ker) {q : Y ⟶ Z}
    [IsSeparated q] (hab : a ≫ q = b ≫ q) :
    pullback.snd (agreementLocus f a b).subschemeι f ≫ a =
      pullback.snd (agreementLocus f a b).subschemeι f ≫ b :=
  (hJ.agreementLocus_le_ker_iff hab _).1 (ker_subschemeι _).ge

/-- The inverse image of a represented agreement locus represents the agreement of the composites
with the base change `g : X' ⟶ X`. -/
theorem isWeilRestriction_comap_agreementLocus
    (hJ : (agreementLocus f a b).IsWeilRestriction f (equalizer.ι a b).ker) {q : Y ⟶ Z}
    [IsSeparated q] (hab : a ≫ q = b ≫ q) {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'}
    {t : S' ⟶ S} (H : IsPullback g f' f t) :
    ((agreementLocus f a b).comap t).IsWeilRestriction f'
      (equalizer.ι (g ≫ a) (g ≫ b)).ker := by
  have := isClosedImmersion_equalizer_ι q (by simp [hab] : (g ≫ a) ≫ q = (g ≫ b) ≫ q)
  constructor
  intro T s
  rw [← le_map_iff_comap_le, map_ker, hJ.agreementLocus_le_ker_iff_of_isPullback hab
    ((IsPullback.of_hasPullback s f').flip.paste_horiz H), ker_equalizer_ι_le_ker_iff,
    Category.assoc, Category.assoc]

/-- A represented agreement locus commutes with every base change. -/
theorem comap_agreementLocus
    (hJ : (agreementLocus f a b).IsWeilRestriction f (equalizer.ι a b).ker) {q : Y ⟶ Z}
    [IsSeparated q] (hab : a ≫ q = b ≫ q) {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'}
    {t : S' ⟶ S} (H : IsPullback g f' f t) :
    (agreementLocus f a b).comap t = agreementLocus f' (g ≫ a) (g ≫ b) :=
  (hJ.isWeilRestriction_comap_agreementLocus hab H).weilRestriction_eq.symm

/-- The agreement locus of the base-changed morphisms is represented after any base change. -/
theorem isWeilRestriction_agreementLocus_of_isPullback
    (hJ : (agreementLocus f a b).IsWeilRestriction f (equalizer.ι a b).ker) {q : Y ⟶ Z}
    [IsSeparated q] (hab : a ≫ q = b ≫ q) {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'}
    {t : S' ⟶ S} (H : IsPullback g f' f t) :
    (agreementLocus f' (g ≫ a) (g ≫ b)).IsWeilRestriction f'
      (equalizer.ι (g ≫ a) (g ≫ b)).ker := by
  rw [← hJ.comap_agreementLocus hab H]
  exact hJ.isWeilRestriction_comap_agreementLocus hab H

end IsWeilRestriction

section Finite

variable [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

/-- For a finite locally free `f`, the agreement locus represents the Weil restriction of the
equalizer of `a` and `b`. -/
theorem isWeilRestriction_agreementLocus_of_finite :
    (agreementLocus f a b).IsWeilRestriction f (equalizer.ι a b).ker :=
  isWeilRestriction_agreementLocus f a b f.projective_app

variable {f a b} {q : Y ⟶ Z} [IsSeparated q] (hab : a ≫ q = b ≫ q)
include hab

/-- **The agreement locus represents the equality of two morphisms.** Let `f : X ⟶ S` be finite
locally free and let `a b : X ⟶ Y` agree after a separated morphism. The base map `t` of a pullback
square factors through the agreement locus exactly when `a` and `b` agree on the base change of
`X` along `t`. -/
theorem agreementLocus_le_ker_iff_of_isPullback {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'}
    {t : S' ⟶ S} (H : IsPullback g f' f t) :
    agreementLocus f a b ≤ t.ker ↔ g ≫ a = g ≫ b :=
  (isWeilRestriction_agreementLocus_of_finite f a b).agreementLocus_le_ker_iff_of_isPullback hab H

/-- For a finite locally free `f`, a map `t : T ⟶ S` factors through the agreement locus exactly
when `a` and `b` agree on `X ×_S T`. -/
theorem agreementLocus_le_ker_iff {T : Scheme.{u}} (t : T ⟶ S) :
    agreementLocus f a b ≤ t.ker ↔ pullback.snd t f ≫ a = pullback.snd t f ≫ b :=
  (isWeilRestriction_agreementLocus_of_finite f a b).agreementLocus_le_ker_iff hab t

/-- For a finite locally free `f`, the agreement locus is all of `S` exactly when `a = b`. -/
theorem agreementLocus_eq_bot_iff : agreementLocus f a b = ⊥ ↔ a = b :=
  (isWeilRestriction_agreementLocus_of_finite f a b).agreementLocus_eq_bot_iff hab

/-- For a finite locally free `f`, the two morphisms agree on the base change of `X` to the
agreement locus. -/
theorem pullback_snd_subschemeι_agreementLocus_comp_eq :
    pullback.snd (agreementLocus f a b).subschemeι f ≫ a =
      pullback.snd (agreementLocus f a b).subschemeι f ≫ b :=
  (isWeilRestriction_agreementLocus_of_finite f a b).pullback_snd_subschemeι_agreementLocus_comp_eq
    hab

/-- For a finite locally free `f`, the inverse image of the agreement locus along any base change
is the agreement locus of the composites with the base change of `X`. -/
theorem comap_agreementLocus {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'} {t : S' ⟶ S}
    (H : IsPullback g f' f t) :
    (agreementLocus f a b).comap t = agreementLocus f' (g ≫ a) (g ≫ b) :=
  (isWeilRestriction_agreementLocus_of_finite f a b).comap_agreementLocus hab H

end Finite

/-! ### Flatness and finite presentation do not suffice -/

section NotRepresentable

variable {R : Type u} [CommRing R]

/-- The base change of the basic open `Spec R[1/r] ⟶ Spec R` along `t : T ⟶ Spec R` is empty
exactly when `r` lies in the image under `t` of every point of `T`. -/
private theorem isEmpty_pullback_Spec_away_iff (r : R) {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
    IsEmpty ↥(pullback t (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))) ↔
      ∀ x : T, r ∈ (t x).asIdeal := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))
  rw [← not_nonempty_iff, ← not_iff_not, not_not, not_forall]
  constructor
  · rintro ⟨z⟩
    refine ⟨pullback.fst t f z, fun hr => ?_⟩
    let y : PrimeSpectrum (Localization.Away r) := pullback.snd t f z
    -- On points, `f` is `PrimeSpectrum.comap` of the localization map.
    have h : (t (pullback.fst t f z) : PrimeSpectrum R) =
        PrimeSpectrum.comap (algebraMap R (Localization.Away r)) y :=
      congr($(pullback.condition (f := t) (g := f)) z)
    have hr' : r ∈ (PrimeSpectrum.comap (algebraMap R (Localization.Away r)) y).asIdeal := h ▸ hr
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.1 hr')
      (IsLocalization.Away.algebraMap_isUnit r))
  · rintro ⟨x, hx⟩
    let p : PrimeSpectrum R := t x
    obtain ⟨y, hy⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away r))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
      exact hx
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := t) (g := f) x y hy.symm
    exact ⟨z⟩

/-- A morphism to `Spec R` has equal composites with the two components
`Spec R ⟶ Spec (R × R)` of `Spec (R × R) = Spec R ⊔ Spec R` exactly when its source is empty. -/
private theorem comp_Spec_map_fst_eq_comp_Spec_map_snd_iff {P : Scheme.{u}} (h : P ⟶ Spec (.of R)) :
    h ≫ Spec.map (CommRingCat.ofHom (RingHom.fst R R)) =
        h ≫ Spec.map (CommRingCat.ofHom (RingHom.snd R R)) ↔ IsEmpty P := by
  refine ⟨fun e => ⟨fun x => ?_⟩, fun _ => isInitialOfIsEmpty.hom_ext _ _⟩
  let p : PrimeSpectrum R := h x
  -- On points, `Spec R ⟶ Spec (R × R)` induced by a ring map is `PrimeSpectrum.comap`.
  have hx : PrimeSpectrum.comap (RingHom.fst R R) p = PrimeSpectrum.comap (RingHom.snd R R) p :=
    congr($e x)
  have h₁ : ((0, 1) : R × R) ∈ (PrimeSpectrum.comap (RingHom.fst R R) p).asIdeal := by simp
  rw [hx] at h₁
  exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h₁))

/-- **The agreement locus is not representable along a flat morphism of finite presentation.**
Let `r ∈ R` be an element which is not nilpotent and for which `R` is `r`-adically separated, and
let `f : X = Spec R[1/r] ⟶ S = Spec R` be the inclusion of the basic open `D(r)`, an open
immersion, so flat and of finite presentation. Let `a` and `b` be the composites of `f` with the
two components `Spec R ⟶ Spec (R × R)`, which are open and closed immersions; so `a` and `b` are
open immersions into `Spec (R × R)`, which is affine and in particular separated over `S`, and they
are morphisms over `S`. Then no ideal sheaf
`J` on `S` represents the functor of points of `S` over which `a` and `b` agree: there is no `J`
such that `t : T ⟶ S` factors through the closed subscheme of `J` exactly when `a` and `b` agree on
`T ×_S X`.

Indeed `a` and `b` agree on `T ×_S X` exactly when it is empty, that is when `r` lies in every
prime in the image of `t`. This holds for every `Spec R/(rⁿ)`, which forces `J` to lie in
`⋂ₙ (rⁿ) = 0`, and then for `t` the identity, which says that `r` is nilpotent.

So finiteness cannot be dropped from `Scheme.IdealSheafData.agreementLocus_le_ker_iff`, nor can
projectivity of the sections be weakened to flatness in
`Scheme.IdealSheafData.isWeilRestriction_agreementLocus`. -/
theorem not_exists_forall_le_ker_iff_pullback_snd_Spec_away (r : R) (hr : ¬IsNilpotent r)
    (hsep : ⨅ n : ℕ, Ideal.span {r} ^ n = ⊥) :
    ¬∃ J : (Spec (.of R)).IdealSheafData, ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)),
      J ≤ t.ker ↔
        pullback.snd t (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫
              Spec.map (CommRingCat.ofHom (RingHom.fst R R)) =
          pullback.snd t (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫
              Spec.map (CommRingCat.ofHom (RingHom.snd R R)) := by
  rintro ⟨J, hJ⟩
  obtain ⟨I, rfl⟩ := exists_ofIdealTop_eq J
  -- Agreement on `T ×_S X` says that `r` lies in every prime in the image of `t`.
  have key {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
      ofIdealTop (I.map (Scheme.ΓSpecIso (.of R)).inv.hom) ≤ t.ker ↔
        ∀ x : T, r ∈ (t x).asIdeal := by
    rw [hJ t, ← Category.assoc, ← Category.assoc, comp_Spec_map_fst_eq_comp_Spec_map_snd_iff,
      isEmpty_pullback_Spec_away_iff]
  -- Testing against `Spec R/(rⁿ)` puts `I` inside `⋂ₙ (rⁿ) = 0`.
  have hI : I = ⊥ := by
    refine eq_bot_iff.2 (hsep ▸ le_iInf fun n => ?_)
    have h₀ : Ideal.Quotient.mk (Ideal.span {r} ^ n) r ^ n = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self r) n
    have h := (key (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r} ^ n))))).2
      fun x => (x.isPrime.comap _).mem_of_pow_mem n (by simp [h₀])
    rwa [Ideal.ofIdealTop_le_ker_Spec_map_iff, CommRingCat.hom_ofHom, Ideal.mk_ker] at h
  -- Testing against the identity of `Spec R` then makes `r` nilpotent.
  refine hr (nilpotent_iff_mem_prime.2 fun p hp => ?_)
  have h := (key (Spec.map (𝟙 (CommRingCat.of R)))).1 (by
    rw [Ideal.ofIdealTop_le_ker_Spec_map_iff, hI]
    exact bot_le)
  exact h ⟨p, hp⟩

/-- **The agreement locus is not representable along a flat morphism of finite presentation**,
for a nonzero nonunit `r` of a noetherian domain `R`, such as `2 ∈ ℤ`: Krull's intersection
theorem shows that `R` is `r`-adically separated, so
`Scheme.IdealSheafData.not_exists_forall_le_ker_iff_pullback_snd_Spec_away` applies. -/
theorem not_exists_forall_le_ker_iff_pullback_snd_Spec_away_of_isDomain [IsNoetherianRing R]
    [IsDomain R] (r : R) (hr₀ : r ≠ 0) (hr : ¬IsUnit r) :
    ¬∃ J : (Spec (.of R)).IdealSheafData, ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)),
      J ≤ t.ker ↔
        pullback.snd t (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫
              Spec.map (CommRingCat.ofHom (RingHom.fst R R)) =
          pullback.snd t (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫
              Spec.map (CommRingCat.ofHom (RingHom.snd R R)) :=
  not_exists_forall_le_ker_iff_pullback_snd_Spec_away r (fun h => hr₀ h.eq_zero)
    (Ideal.iInf_pow_eq_bot_of_isDomain (I := Ideal.span {r}) (by
      rwa [Ne, Ideal.span_singleton_eq_top]))

end NotRepresentable

end Scheme.IdealSheafData

end AlgebraicGeometry

open AlgebraicGeometry Scheme.IdealSheafData

namespace CategoryTheory.Limits.IsLimit

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j} (g : i ⟶ j), IsAffineHom (D.map g)] [∀ i, CompactSpace (D.obj i)] {c : Cone D}

/-- **The agreement locus contains a member after enlargement.** Let `S = lim Dⱼ` be a cofiltered
limit of quasi-compact schemes with affine transition maps, `f : X ⟶ Dᵢ` quasi-compact, and
`a b : X ⟶ Y` morphisms over `Dᵢ` into a scheme `Y` locally of finite type over `Dᵢ`. If `a` and
`b` agree after the base change `g : X' ⟶ X` of `X` along the projection `S ⟶ Dᵢ`, so that this
projection factors through the agreement locus, then so does the transition map `Dⱼ ⟶ Dᵢ` for
some `j ⟶ i`. When `f` is finite locally free and
`Y` is separated over `Dᵢ`, the locus is represented, and then `a` and `b` agree on
`X ×_{Dᵢ} Dⱼ` (`Scheme.IdealSheafData.agreementLocus_le_ker_iff_of_isPullback`). -/
theorem exists_agreementLocus_le_ker_map (hc : IsLimit c) {i : I} {X Y : Scheme.{u}}
    (f : X ⟶ D.obj i) [QuasiCompact f] {q : Y ⟶ D.obj i} [LocallyOfFiniteType q] {a b : X ⟶ Y}
    (ha : a ≫ q = f) (hb : b ≫ q = f) {X' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ c.pt}
    (H : IsPullback g f' f (c.π.app i)) (h : g ≫ a = g ≫ b) :
    ∃ (j : I) (k : j ⟶ i), agreementLocus f a b ≤ (D.map k).ker := by
  have : QuasiCompact (Over.mk f).hom := inferInstanceAs (QuasiCompact f)
  have : LocallyOfFiniteType (Over.mk q).hom := inferInstanceAs (LocallyOfFiniteType q)
  have h' : pullback.fst f (c.π.app i) ≫ a = pullback.fst f (c.π.app i) ≫ b := by
    rw [← H.isoPullback_inv_fst, Category.assoc, Category.assoc, h]
  obtain ⟨j, k, e⟩ := hc.exists_overPullback_map_eq_map (A := Over.mk f) (B := Over.mk q)
    (Over.homMk a ha) (Over.homMk b hb) ((Over.pullback_map_eq_map_iff _ _ _).mpr h')
  exact ⟨j, k, agreementLocus_le_ker_of_isPullback f a b (IsPullback.of_hasPullback f (D.map k))
    ((Over.pullback_map_eq_map_iff _ _ _).mp e)⟩

end CategoryTheory.Limits.IsLimit
