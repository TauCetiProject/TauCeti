/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import TauCeti.AlgebraicGeometry.Blowup.Tower.Basic
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Localization
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Towers of blowups in closed points over a point, and localization

A tower of blowups over a scheme `X` is a *point tower over* a subset `Z` of `X`
(`TauCeti.AlgebraicGeometry.BlowupTower.IsPointTowerOver`) when every centre is a closed point
of the scheme reached so far, with its reduced structure, lying over a point of `Z`. Such a tower
changes nothing away from `Z` (`IsPointTowerOver.isIso_toBase_restrict`).

Let `s` be a closed point of a scheme `S` and `ι : Spec 𝒪_{S,s} ⟶ S` the canonical morphism.
Towers of blowups in closed points over `s` are the same over `S` and over `Spec 𝒪_{S,s}`:

* every point tower over the closed point of `Spec 𝒪_{S,s}` is the base change along `ι` of a
  point tower over `s` on `S` (`IsPointTowerOver.exists_isPullback_fromSpecStalk`);
* conversely the base change along `ι` of a point tower over `s` on `S` is a point tower over
  the closed point of `Spec 𝒪_{S,s}` (`IsPointTowerOver.exists_isPullback_baseChange`); this
  direction holds for every point `s`.

This is the case of one point of Stacks, Lemma 54.6.4 (0BFY), in the form in which Lipman's
resolution of two-dimensional schemes uses it: a sequence of blowups found over the local ring at
a singular point is realised by blowups of the whole scheme which change nothing elsewhere.

Both constructions go one blowup at a time. For a cartesian square
`h : IsPullback g p q ι`, with `g : Y ⟶ Y'` over `ι`, the morphism `g` is flat and an embedding,
and it identifies the points of `Y` over the closed point of `Spec 𝒪_{S,s}` with the points of
`Y'` over `s` (`CategoryTheory.IsPullback.exists_apply_eq_of_fromSpecStalk`), closed points with
closed points (`CategoryTheory.IsPullback.isClosed_singleton_apply_iff_of_fromSpecStalk`).
The reduced closed point `g y` pulls back to the reduced closed point `y`
(`CategoryTheory.IsPullback.comap_vanishingIdeal_closure_singleton_apply_of_fromSpecStalk`), and
since blowing up commutes with flat base change
(`AlgebraicGeometry.Scheme.IdealSheafData.isPullback_blowupMapOfEq_of_flat`), the blowups of `Y`
in `y` and of `Y'` in `g y` again form a cartesian square over `ι`.

## Main definitions

* `TauCeti.AlgebraicGeometry.BlowupTower.IsPointTowerOver X Z T`: every centre of the tower `T`
  over `X` is a reduced closed point lying over a point of `Z`.

## Main results

* `TauCeti.AlgebraicGeometry.BlowupTower.IsPointTowerOver.isIso_toBase_restrict`: a point tower
  over `Z` is an isomorphism over every open disjoint from `Z`.
* `TauCeti.AlgebraicGeometry.BlowupTower.IsPointTowerOver.exists_isPullback_fromSpecStalk`: a point
  tower over the closed point of `Spec 𝒪_{S,s}` is the base change of a point tower over `s`.
* `TauCeti.AlgebraicGeometry.BlowupTower.IsPointTowerOver.exists_isPullback_baseChange`: the base
  change of a point tower over `s` to `Spec 𝒪_{S,s}` is a point tower over its closed point.

## References

* [The Stacks Project, Lemma 54.6.4 (0BFY)](https://stacks.math.columbia.edu/tag/0BFY), for a
  single closed point.
* [The Stacks Project, Section 54.6](https://stacks.math.columbia.edu/tag/0AE1), modifying over
  local rings.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace TauCeti.AlgebraicGeometry

namespace BlowupTower

variable {X Y : Scheme.{u}} {n : ℕ}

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
    have hle : T.toBase ⁻¹ᵁ U ≤ I.support.compl := by
      intro z hz hzI
      rw [SetLike.mem_coe, Scheme.IdealSheafData.support_vanishingIdeal, Closeds.mem_mk,
        hp.closure_eq, Set.mem_singleton_iff] at hzI
      subst hzI
      exact Set.disjoint_left.mp hU hz hpZ
    have : IsIso (I.blowupToBase ∣_ (T.toBase ⁻¹ᵁ U)) :=
      (Scheme.Hom.le_isoLocus_iff _).mp
        (hle.trans ((Scheme.Hom.le_isoLocus_iff _).mpr I.isIso_blowupToBase_restrict_compl_support))
    exact IsIso.comp_isIso' this ih

variable {S : Scheme.{u}} {s : S}

/-- **A tower of point blowups over a local ring spreads out** (Stacks, Lemma 54.6.4 (0BFY), for
one point). Let `s` be a closed point of a scheme `S`. Every tower of blowups of `Spec 𝒪_{S,s}` in
closed points over its closed point is the base change, along `Spec 𝒪_{S,s} ⟶ S`, of a tower of
blowups of `S` in closed points over `s`. The tower over `S` is an isomorphism away from `s`
(`TauCeti.AlgebraicGeometry.BlowupTower.IsPointTowerOver.isIso_toBase_restrict`). -/
@[stacks 0BFY "the direction from the local rings to `S`, for a single closed point"]
theorem exists_isPullback_fromSpecStalk (hs : IsClosed ({s} : Set S))
    {T : BlowupTower (Spec (S.presheaf.stalk s)) n Y}
    (hT : IsPointTowerOver (Spec (S.presheaf.stalk s)) {closedPoint (S.presheaf.stalk s)} T) :
    ∃ (Y' : Scheme.{u}) (T' : BlowupTower S n Y') (g : Y ⟶ Y'),
      IsPointTowerOver S {s} T' ∧ IsPullback g T.toBase T'.toBase (S.fromSpecStalk s) := by
  induction hT with
  | nil => exact ⟨S, .nil, S.fromSpecStalk s, .nil, by simpa using IsPullback.id_vert _⟩
  | @snoc n Y T _ y hy hyZ ih =>
    obtain ⟨Y', T', g, hT', h⟩ := ih
    replace hyZ : T.toBase y = closedPoint (S.presheaf.stalk s) := hyZ
    have hJ := (h.comap_vanishingIdeal_closure_singleton_apply_of_fromSpecStalk y).symm
    have : Flat g := MorphismProperty.of_isPullback h.flip inferInstance
    refine ⟨_, T'.snoc (vanishingIdeal ⟨closure {g y}, isClosed_closure⟩),
      (vanishingIdeal ⟨closure {g y}, isClosed_closure⟩).blowupMapOfEq hJ,
      hT'.snoc (g y) ((h.isClosed_singleton_apply_iff_of_fromSpecStalk hs hyZ).mpr hy)
        (h.apply_apply_eq_of_fromSpecStalk hyZ), ?_⟩
    rw [toBase_snoc, toBase_snoc]
    exact (Scheme.IdealSheafData.isPullback_blowupMapOfEq_of_flat _ hJ).flip.paste_vert h

/-- **A tower of point blowups localizes** (Stacks, Lemma 54.6.4 (0BFY), for one point). Let `s`
be a point of a scheme `S`. The base change along `Spec 𝒪_{S,s} ⟶ S` of a tower of
blowups of `S` in closed points over `s` is a tower of blowups of `Spec 𝒪_{S,s}` in closed points
over its closed point. -/
@[stacks 0BFY "the direction from `S` to the local rings, for a single closed point"]
theorem exists_isPullback_baseChange {T' : BlowupTower S n Y}
    (hT' : IsPointTowerOver S {s} T') :
    ∃ (Y₀ : Scheme.{u}) (T : BlowupTower (Spec (S.presheaf.stalk s)) n Y₀) (g : Y₀ ⟶ Y),
      IsPointTowerOver (Spec (S.presheaf.stalk s)) {closedPoint (S.presheaf.stalk s)} T ∧
        IsPullback g T.toBase T'.toBase (S.fromSpecStalk s) := by
  induction hT' with
  | nil => exact ⟨_, .nil, S.fromSpecStalk s, .nil, by simpa using IsPullback.id_vert _⟩
  | @snoc n Y T' _ y' hy' hy'Z ih =>
    obtain ⟨Y₀, T, g, hT, h⟩ := ih
    rw [Set.mem_singleton_iff] at hy'Z
    obtain ⟨y, rfl, hy⟩ := h.exists_apply_eq_of_fromSpecStalk hy'Z
    have hJ := (h.comap_vanishingIdeal_closure_singleton_apply_of_fromSpecStalk y).symm
    have : Flat g := MorphismProperty.of_isPullback h.flip inferInstance
    refine ⟨_, T.snoc (vanishingIdeal ⟨closure {y}, isClosed_closure⟩),
      (vanishingIdeal ⟨closure {g y}, isClosed_closure⟩).blowupMapOfEq hJ,
      hT.snoc y (h.isClosed_singleton_of_isClosed_singleton_apply_of_fromSpecStalk hy') hy, ?_⟩
    rw [toBase_snoc, toBase_snoc]
    exact (Scheme.IdealSheafData.isPullback_blowupMapOfEq_of_flat _ hJ).flip.paste_vert h

end IsPointTowerOver

end BlowupTower

end TauCeti.AlgebraicGeometry
