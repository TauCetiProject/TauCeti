/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import TauCeti.AlgebraicGeometry.Blowup.Tower.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.IdealSheaf.Flat
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Towers of blowups in closed points over a point, and localization

A tower of blowups over a scheme `X` is a *point tower over* a subset `Z` of `X`
(`TauCeti.AlgebraicGeometry.BlowupTower.IsPointTowerOver`) when every centre is a closed point
of the scheme reached so far, with its reduced structure, lying over a point of `Z`. Such a tower
changes nothing away from `Z` (`IsPointTowerOver.isIso_toBase_restrict`). The predicate is
monotone in `Z` (`IsPointTowerOver.mono`), and compatible with concatenation of towers
(`IsPointTowerOver.append_iff`) and with transport along an isomorphism of bases
(`IsPointTowerOver.rebase`).

Let `ι : S' ⟶ S` be a flat preimmersion. Point towers are compatible with base change along `ι`:

* if `Z ⊆ S'` consists of points with closed images in `S`, every point tower over `Z` on `S'` is
  the base change along `ι` of a point tower over `ι '' Z` on `S`
  (`IsPointTowerOver.exists_isPointTowerOver_image_isPullback`);
* conversely, if `Z ⊆ S` lies in the image of `ι`, the base change along `ι` of a point tower over
  `Z` on `S` is a point tower over `ι ⁻¹' Z` on `S'`
  (`IsPointTowerOver.exists_isPointTowerOver_preimage_isPullback`).

For a closed point `s` of `S` and `ι : Spec 𝒪_{S,s} ⟶ S` the canonical morphism, this says that
towers of blowups in closed points over `s` are the same over `S` and over `Spec 𝒪_{S,s}`
(`IsPointTowerOver.exists_isPointTowerOver_singleton_isPullback_fromSpecStalk` and
`IsPointTowerOver.exists_isPointTowerOver_closedPoint_isPullback_fromSpecStalk`; the second
direction holds for every point `s`).

This is the case of one point of Stacks, Lemma 54.6.4 (0BFY), in the form in which Lipman's
resolution of two-dimensional schemes uses it: a sequence of blowups found over the local ring at
a singular point is realised by blowups of the whole scheme which change nothing elsewhere.

Both constructions go one blowup at a time. For a cartesian square
`h : IsPullback g p q ι`, with `g : Y ⟶ Y'` over `ι`, the morphism `g` is a flat preimmersion.
Points of `Y'` over the image of `ι` lift to `Y`
(`AlgebraicGeometry.Scheme.exists_preimage_of_isPullback`), and a point `y` of `Y` with `ι (p y)`
closed is closed exactly when `g y` is (`CategoryTheory.IsPullback.isClosed_singleton_apply_iff`).
The reduced closed point `g y` pulls back to the reduced closed point `y`
(`Scheme.IdealSheafData.comap_vanishingIdeal_closure_singleton_apply_of_flat_of_isPreimmersion`),
and since blowing up commutes with flat base change
(`AlgebraicGeometry.Scheme.IdealSheafData.isPullback_blowupMapOfEq_of_flat`), the blowups of `Y`
in `y` and of `Y'` in `g y` again form a cartesian square over `ι`.

## Main definitions

* `TauCeti.AlgebraicGeometry.BlowupTower.IsPointTowerOver X Z T`: every centre of the tower `T`
  over `X` is a reduced closed point lying over a point of `Z`.

## Main results

* `TauCeti.AlgebraicGeometry.BlowupTower.IsPointTowerOver.isIso_toBase_restrict`: a point tower
  over `Z` is an isomorphism over every open disjoint from `Z`.
* `BlowupTower.IsPointTowerOver.exists_isPointTowerOver_image_isPullback` and
  `BlowupTower.IsPointTowerOver.exists_isPointTowerOver_preimage_isPullback`: point towers spread
  out and localize along a flat preimmersion.
* `BlowupTower.IsPointTowerOver.exists_isPointTowerOver_singleton_isPullback_fromSpecStalk`:
  a point tower over the closed point of `Spec 𝒪_{S,s}` is the base change of a point tower over
  `s`.
* `BlowupTower.IsPointTowerOver.exists_isPointTowerOver_closedPoint_isPullback_fromSpecStalk`:
  the base change of a point tower over `s` to `Spec 𝒪_{S,s}` is a point tower over its closed
  point.

## References

* [The Stacks Project, Lemma 54.6.4 (0BFY)](https://stacks.math.columbia.edu/tag/0BFY), for a
  single closed point.
* [The Stacks Project, Section 54.6](https://stacks.math.columbia.edu/tag/0AE1), modifying over
  local rings.
* The predicate on centres and its structural lemmas (`snoc_iff`, `append_iff`, `rebase`) are
  adapted from `TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower`, which follows
  [QPainleve's closed point towers](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Tower/Point.lean)
  (Apache-2.0).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace TauCeti.AlgebraicGeometry

namespace BlowupTower

variable {X Y : Scheme.{u}} {m n : ℕ}

/-- **Towers of blowups in closed points over a subset.** A tower of blowups over `X` is a point
tower over `Z ⊆ X` if every centre is the reduced closed point `p` of the current scheme, and `p`
lies over a point of `Z`. -/
inductive IsPointTowerOver (X : Scheme.{u}) (Z : Set X) :
    {n : ℕ} → {Y : Scheme.{u}} → BlowupTower X n Y → Prop
  /-- The empty tower has no centres. -/
  | nil : IsPointTowerOver X Z .nil
  /-- Blow up a closed point of the top lying over a point of `Z`. -/
  | snoc {n : ℕ} {Y : Scheme.{u}} {T : BlowupTower X n Y} (hT : IsPointTowerOver X Z T) (p : Y)
      (hp : IsClosed ({p} : Set Y)) (hpZ : T.toBase p ∈ Z) :
      IsPointTowerOver X Z (T.snoc (vanishingIdeal ⟨closure {p}, isClosed_closure⟩))

namespace IsPointTowerOver

attribute [simp] IsPointTowerOver.nil

variable {Z : Set X}

/-- A nonempty tower is a point tower over `Z` exactly when its first stages are, and its last
centre is the reduced closed point of a point of the top lying over `Z`. -/
@[simp]
theorem snoc_iff {T : BlowupTower X n Y} {I : Y.IdealSheafData} :
    IsPointTowerOver X Z (T.snoc I) ↔
      IsPointTowerOver X Z T ∧ ∃ p : Y, IsClosed ({p} : Set Y) ∧ T.toBase p ∈ Z ∧
        I = vanishingIdeal ⟨closure {p}, isClosed_closure⟩ := by
  constructor
  · -- Read off the last constructor, keeping the tower general so that `cases` applies.
    have step {d : ℕ} {W : Scheme.{u}} {U : BlowupTower X d W} (hU : IsPointTowerOver X Z U) :
        match U with
        | .nil => True
        | @BlowupTower.snoc _ _ V U J => IsPointTowerOver X Z U ∧ ∃ p : V,
            IsClosed ({p} : Set V) ∧ U.toBase p ∈ Z ∧
              J = vanishingIdeal ⟨closure {p}, isClosed_closure⟩ := by
      cases hU with
      | nil => trivial
      | snoc hU p hp hpZ => exact ⟨hU, p, hp, hpZ, rfl⟩
    exact fun h ↦ step h
  · rintro ⟨hT, p, hp, hpZ, rfl⟩
    exact hT.snoc p hp hpZ

/-- A point tower over `Z` is a point tower over every larger subset. -/
theorem mono {Z' : Set X} {T : BlowupTower X n Y} (hT : IsPointTowerOver X Z T) (h : Z ⊆ Z') :
    IsPointTowerOver X Z' T := by
  induction hT with
  | nil => exact .nil
  | snoc _ p hp hpZ ih => exact ih.snoc p hp (h hpZ)

/-- A concatenation of towers is a point tower over `Z` exactly when the first tower is, and the
second is a point tower over the preimage of `Z`. -/
@[simp]
theorem append_iff {W : Scheme.{u}} {T : BlowupTower X m Y} {U : BlowupTower Y n W} :
    IsPointTowerOver X Z (T.append U) ↔
      IsPointTowerOver X Z T ∧ IsPointTowerOver Y (T.toBase ⁻¹' Z) U := by
  induction U with
  | nil => simp only [append_nil, IsPointTowerOver.nil, and_true]
  | snoc U I ih =>
    simp only [append_snoc, snoc_iff, ih, and_assoc, toBase_append, Scheme.Hom.comp_apply,
      Set.mem_preimage]

/-- A point tower over `Z` followed by a point tower over the preimage of `Z` is a point tower
over `Z`. -/
protected theorem append {W : Scheme.{u}} {T : BlowupTower X m Y} {U : BlowupTower Y n W}
    (hT : IsPointTowerOver X Z T) (hU : IsPointTowerOver Y (T.toBase ⁻¹' Z) U) :
    IsPointTowerOver X Z (T.append U) :=
  append_iff.mpr ⟨hT, hU⟩

/-- Transport along a base isomorphism `e : X' ≅ X` turns a point tower over `Z` into a point
tower over `e.hom ⁻¹' Z`. -/
protected theorem rebase {X' : Scheme.{u}} {T : BlowupTower X n Y} (hT : IsPointTowerOver X Z T)
    (e : X' ≅ X) : IsPointTowerOver X' (e.hom ⁻¹' Z) (T.rebase e).2.1 := by
  induction hT with
  | nil =>
    rw [rebase_nil]
    exact .nil
  | @snoc n Y T hT p hp hpZ ih =>
    rw [rebase_snoc, snoc_iff]
    let f := (T.rebase e).2.2
    refine ⟨ih, f.inv p, by simpa only [Set.image_singleton] using f.inv.isClosedMap _ hp, ?_, ?_⟩
    · rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← rebase_toBase, Scheme.Hom.comp_apply,
        Scheme.inv_hom_apply]
      exact hpZ
    · simpa only [Scheme.inv_hom_apply] using
        Scheme.IdealSheafData.comap_vanishingIdeal_closure_singleton_apply f.hom (f.inv p)

/-- **A point tower over `Z` changes nothing away from `Z`**: its projection is an isomorphism over
every open subscheme of the base disjoint from `Z`. -/
theorem isIso_toBase_restrict {T : BlowupTower X n Y} (hT : IsPointTowerOver X Z T) {U : X.Opens}
    (hU : Disjoint (U : Set X) Z) : IsIso (T.toBase ∣_ U) := by
  induction hT with
  | nil => rw [toBase_nil]; infer_instance
  | @snoc n Y T hT p hp hpZ ih =>
    set I := vanishingIdeal (X := Y) ⟨closure {p}, isClosed_closure⟩
    rw [toBase_snoc, morphismRestrict_comp]
    -- The preimage of `U` misses the centre `p`, over whose complement the blowup is an
    -- isomorphism.
    have hle : Disjoint ((T.toBase ⁻¹ᵁ U : Y.Opens) : Set Y) (I.support : Set Y) := by
      refine Set.disjoint_left.mpr fun z hz hzI ↦ ?_
      rw [SetLike.mem_coe, Scheme.IdealSheafData.support_vanishingIdeal, Closeds.mem_mk,
        hp.closure_eq, Set.mem_singleton_iff] at hzI
      subst hzI
      exact Set.disjoint_left.mp hU hz hpZ
    exact IsIso.comp_isIso' (I.isIso_blowupToBase_restrict_of_disjoint_support hle) ih

/-- The projection `T.toBase` of a point tower over `Z` is an isomorphism outside the closure
of `Z`: its centre `T.toBase.centre`, the set of base points over which it is not an isomorphism,
is contained in `closure Z`. -/
theorem centre_toBase_subset_closure {T : BlowupTower X n Y} (hT : IsPointTowerOver X Z T) :
    T.toBase.centre ⊆ closure Z := by
  have h := T.toBase.disjoint_centre_iff.mpr
    ((hT.mono subset_closure).isIso_toBase_restrict
      (U := ⟨(closure Z)ᶜ, isClosed_closure.isOpen_compl⟩)
      (Set.disjoint_left.mpr fun _ hx hz ↦ hx hz))
  exact Set.disjoint_compl_left_iff_subset.mp h

variable {S S' : Scheme.{u}} {ι : S' ⟶ S} [Flat ι] [IsPreimmersion ι]

/-- Blowing up `y` and `g y` preserves a cartesian square over a flat preimmersion `ι`: the
one-step extensions of the two towers by these reduced points again form a cartesian square. -/
private theorem exists_isPullback_snoc {Y' : Scheme.{u}} {T : BlowupTower S' n Y}
    {T' : BlowupTower S n Y'} {g : Y ⟶ Y'} (h : IsPullback g T.toBase T'.toBase ι) (y : Y) :
    ∃ g' : _ ⟶ _, IsPullback g' (T.snoc (vanishingIdeal ⟨closure {y}, isClosed_closure⟩)).toBase
      (T'.snoc (vanishingIdeal ⟨closure {g y}, isClosed_closure⟩)).toBase ι := by
  have : Flat g := MorphismProperty.of_isPullback h.flip inferInstance
  have : IsPreimmersion g := MorphismProperty.of_isPullback h.flip inferInstance
  have hJ :=
    (Scheme.IdealSheafData.comap_vanishingIdeal_closure_singleton_apply_of_flat_of_isPreimmersion
      g y).symm
  refine ⟨(vanishingIdeal ⟨closure {g y}, isClosed_closure⟩).blowupMapOfEq hJ, ?_⟩
  rw [toBase_snoc, toBase_snoc]
  exact (Scheme.IdealSheafData.isPullback_blowupMapOfEq_of_flat _ hJ).flip.paste_vert h

/-- **Point towers spread out along a flat preimmersion.** Let `ι : S' ⟶ S` be a flat
preimmersion and `Z` a set of points of `S'` whose images in `S` are closed points. Every point
tower over `Z` on `S'` is the base change along `ι` of a point tower over `ι '' Z` on `S`. -/
theorem exists_isPointTowerOver_image_isPullback {Z : Set S'}
    (hZ : ∀ z ∈ Z, IsClosed ({ι z} : Set S)) {T : BlowupTower S' n Y}
    (hT : IsPointTowerOver S' Z T) :
    ∃ (Y' : Scheme.{u}) (T' : BlowupTower S n Y') (g : Y ⟶ Y'),
      IsPointTowerOver S (ι '' Z) T' ∧ IsPullback g T.toBase T'.toBase ι := by
  induction hT with
  | nil => exact ⟨S, .nil, ι, .nil, by simpa using IsPullback.id_vert ι⟩
  | @snoc n Y T _ y hy hyZ ih =>
    obtain ⟨Y', T', g, hT', h⟩ := ih
    obtain ⟨g', h'⟩ := exists_isPullback_snoc h y
    have hgy : T'.toBase (g y) = ι (T.toBase y) := by
      rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
    exact ⟨_, _, g', hT'.snoc (g y) ((h.isClosed_singleton_apply_iff (hZ _ hyZ)).mpr hy)
      (hgy ▸ Set.mem_image_of_mem ι hyZ), h'⟩

/-- **Point towers localize along a flat preimmersion.** Let `ι : S' ⟶ S` be a flat preimmersion
and `Z` a set of points of `S` in the image of `ι`. The base change along `ι` of a point tower
over `Z` on `S` is a point tower over `ι ⁻¹' Z` on `S'`. -/
theorem exists_isPointTowerOver_preimage_isPullback {Z : Set S} (hZ : Z ⊆ Set.range ι)
    {T' : BlowupTower S n Y} (hT' : IsPointTowerOver S Z T') :
    ∃ (Y₀ : Scheme.{u}) (T : BlowupTower S' n Y₀) (g : Y₀ ⟶ Y),
      IsPointTowerOver S' (ι ⁻¹' Z) T ∧ IsPullback g T.toBase T'.toBase ι := by
  induction hT' with
  | nil => exact ⟨_, .nil, ι, .nil, by simpa using IsPullback.id_vert ι⟩
  | @snoc n Y T' _ y' hy' hy'Z ih =>
    obtain ⟨Y₀, T, g, hT, h⟩ := ih
    obtain ⟨x, hx⟩ := hZ hy'Z
    obtain ⟨y, rfl, hy⟩ := Scheme.exists_preimage_of_isPullback h y' x hx.symm
    -- `g` is a preimmersion, being the base change of one, so it is injective.
    have : IsPreimmersion g := MorphismProperty.of_isPullback h.flip inferInstance
    have hyc := hy'.preimage g.continuous
    rw [← Set.image_singleton, g.isEmbedding.injective.preimage_image] at hyc
    obtain ⟨g', h'⟩ := exists_isPullback_snoc h y
    exact ⟨_, _, g', hT.snoc y hyc (by rwa [Set.mem_preimage, hy, hx]), h'⟩

variable {s : S}

/-- **A tower of point blowups over a local ring spreads out** (Stacks, Lemma 54.6.4 (0BFY), for
one point). Let `s` be a closed point of a scheme `S`. Every tower of blowups of `Spec 𝒪_{S,s}` in
closed points over its closed point is the base change, along `Spec 𝒪_{S,s} ⟶ S`, of a tower of
blowups of `S` in closed points over `s`. The tower over `S` is an isomorphism away from `s`
(`TauCeti.AlgebraicGeometry.BlowupTower.IsPointTowerOver.isIso_toBase_restrict`). -/
@[stacks 0BFY "the direction from the local rings to `S`, for a single closed point"]
theorem exists_isPointTowerOver_singleton_isPullback_fromSpecStalk (hs : IsClosed ({s} : Set S))
    {T : BlowupTower (Spec (S.presheaf.stalk s)) n Y}
    (hT : IsPointTowerOver (Spec (S.presheaf.stalk s)) {closedPoint (S.presheaf.stalk s)} T) :
    ∃ (Y' : Scheme.{u}) (T' : BlowupTower S n Y') (g : Y ⟶ Y'),
      IsPointTowerOver S {s} T' ∧ IsPullback g T.toBase T'.toBase (S.fromSpecStalk s) := by
  obtain ⟨Y', T', g, hT', h⟩ := exists_isPointTowerOver_image_isPullback (ι := S.fromSpecStalk s)
    (fun z hz ↦ by rwa [Set.mem_singleton_iff.mp hz, Scheme.fromSpecStalk_closedPoint]) hT
  refine ⟨Y', T', g, hT'.mono ?_, h⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [Set.mem_singleton_iff.mp hz]
  exact Scheme.fromSpecStalk_closedPoint

/-- **A tower of point blowups localizes** (Stacks, Lemma 54.6.4 (0BFY), for one point). Let `s`
be a point of a scheme `S`. The base change along `Spec 𝒪_{S,s} ⟶ S` of a tower of
blowups of `S` in closed points over `s` is a tower of blowups of `Spec 𝒪_{S,s}` in closed points
over its closed point. -/
@[stacks 0BFY "the direction from `S` to the local rings, for a single closed point"]
theorem exists_isPointTowerOver_closedPoint_isPullback_fromSpecStalk {T' : BlowupTower S n Y}
    (hT' : IsPointTowerOver S {s} T') :
    ∃ (Y₀ : Scheme.{u}) (T : BlowupTower (Spec (S.presheaf.stalk s)) n Y₀) (g : Y₀ ⟶ Y),
      IsPointTowerOver (Spec (S.presheaf.stalk s)) {closedPoint (S.presheaf.stalk s)} T ∧
        IsPullback g T.toBase T'.toBase (S.fromSpecStalk s) := by
  obtain ⟨Y₀, T, g, hT, h⟩ := exists_isPointTowerOver_preimage_isPullback
    (ι := S.fromSpecStalk s)
    (Set.singleton_subset_iff.mpr ⟨_, Scheme.fromSpecStalk_closedPoint⟩) hT'
  -- `Spec 𝒪_{S,s} ⟶ S` is injective, so only its closed point lies over `s`.
  refine ⟨Y₀, T, g, hT.mono fun x hx ↦ ?_, h⟩
  exact (S.fromSpecStalk s).isEmbedding.injective
    ((Set.mem_singleton_iff.mp hx).trans Scheme.fromSpecStalk_closedPoint.symm)

end IsPointTowerOver

end BlowupTower

end TauCeti.AlgebraicGeometry
