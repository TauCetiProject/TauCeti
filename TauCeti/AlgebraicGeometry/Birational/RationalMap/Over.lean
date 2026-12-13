/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.Basic

/-!
# Relative maximal representatives of rational maps

Mathlib's `Scheme.RationalMap.domain` and `Scheme.RationalMap.toPartialMap` take the supremum over
all partial maps representing a rational map `f : X ⤏ Y` and glue them when `X` is reduced and
`Y` is separated over the terminal scheme. When working over an arbitrary base scheme `S` (not
necessarily separated) with `sX : X ⟶ S` and `sY : Y ⟶ S` where only `sY` is separated, two
`S`-partial maps representing the same rational map still agree on the overlap of their domains,
even though `Y` need not be absolutely separated.

This file defines the relative domain of definition `RationalMap.domainOver sX sY f` as the
supremum of domains of `S`-partial maps representing `f`, and glues them into the canonical
`S`-partial map `RationalMap.toPartialMapOver`. When `S` is separated and `X` is reduced, every
partial map representing an `S`-rational map is automatically over `S`, so `domainOver` recovers
`RationalMap.domain`. If `Y` is also separated, `toPartialMapOver` recovers
`RationalMap.toPartialMap`.

The construction and proofs are adapted from Mathlib's `RationalMap.domain`,
`RationalMap.openCoverDomain`, `RationalMap.toPartialMap`, and
`PartialMap.toPartialMap_toRationalMap_restrict` in
`Mathlib.AlgebraicGeometry.Birational.RationalMap`, using compatibility over `S`.

## Main definitions

* `AlgebraicGeometry.Scheme.RationalMap.domainOver`: the relative domain of definition of a
  rational map over `S`, i.e. the supremum of domains of `S`-partial maps representing it.
* `AlgebraicGeometry.Scheme.RationalMap.toPartialMapOver`: for `X` reduced and `sY : Y ⟶ S`
  separated, the canonical `S`-partial map representing an `S`-rational map `f : X ⤏ Y` on
  `f.domainOver sX sY`.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.mem_domainOver`: characterization of points in
  `f.domainOver sX sY`.
* `AlgebraicGeometry.Scheme.RationalMap.domainOver_eq_domain`: when `X` is reduced and `S` is
  separated, `f.domainOver sX sY = f.domain`.
* `AlgebraicGeometry.Scheme.PartialMap.hom_eq_homOfLE_comp_toPartialMapOver`: any `S`-partial map
  representing `f` is the restriction of `f.toPartialMapOver`.
* `AlgebraicGeometry.Scheme.RationalMap.toRationalMap_toPartialMapOver`: `f.toPartialMapOver`
  represents `f`.
* `AlgebraicGeometry.Scheme.RationalMap.toPartialMapOver_eq_toPartialMap`: when `Y` and `S` are
  separated, `f.toPartialMapOver` equals `f.toPartialMap`.

## References

* [The Stacks Project, Tag 0A1X](https://stacks.math.columbia.edu/tag/0A1X) (domain of definition
  of a rational map).
* [The Stacks Project, Tag 0A1Y](https://stacks.math.columbia.edu/tag/0A1Y) (maximal representative
  of a rational map).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y S : Scheme.{u}}

/-! ### Relative domain of definition -/

/-- The family of domains of all `S`-partial maps representing `f`. -/
private def domainOverSet (sX : X ⟶ S) (sY : Y ⟶ S) (f : X ⤏ Y) : Set X.Opens :=
  { PartialMap.domain g | (g : X.PartialMap Y) (_ : g.IsOver sX sY) (_ : g.toRationalMap = f) }

/-- The relative domain of definition of a rational map `f : X ⤏ Y` over `S`: the union of the
domains of all `S`-partial maps representing `f`. -/
@[stacks 0A1X "relative version"]
def RationalMap.domainOver (sX : X ⟶ S) (sY : Y ⟶ S) (f : X ⤏ Y) : X.Opens :=
  sSup (domainOverSet sX sY f)

private theorem le_domainOver_of_mem {sX : X ⟶ S} {sY : Y ⟶ S} {f : X ⤏ Y} {U : X.Opens}
    (hU : U ∈ domainOverSet sX sY f) : U ≤ f.domainOver sX sY :=
  le_sSup hU

/-- The domain of an `S`-partial map is contained in the relative domain of definition of its
rational map. -/
theorem PartialMap.le_domainOver_toRationalMap (g : X.PartialMap Y) (sX : X ⟶ S) (sY : Y ⟶ S)
    [g.IsOver sX sY] : g.domain ≤ g.toRationalMap.domainOver sX sY :=
  le_domainOver_of_mem ⟨g, ‹_›, rfl, rfl⟩

/-- A point lies in `f.domainOver sX sY` if and only if it lies in the domain of some `S`-partial
map representing `f`. -/
theorem RationalMap.mem_domainOver {sX : X ⟶ S} {sY : Y ⟶ S} {f : X ⤏ Y} {x : X} :
    x ∈ f.domainOver sX sY ↔
      ∃ g : X.PartialMap Y, g.IsOver sX sY ∧ x ∈ g.domain ∧ g.toRationalMap = f := by
  rw [RationalMap.domainOver, TopologicalSpace.Opens.mem_sSup]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl, rfl⟩, hx⟩
    exact ⟨g, hg, hx, rfl⟩
  · rintro ⟨g, hg, hx, rfl⟩
    exact ⟨g.domain, ⟨g, hg, rfl, rfl⟩, hx⟩

/-- The relative domain of definition is contained in the absolute domain of definition. -/
theorem RationalMap.domainOver_le_domain (sX : X ⟶ S) (sY : Y ⟶ S) (f : X ⤏ Y) :
    f.domainOver sX sY ≤ f.domain :=
  sSup_le fun _ ⟨g, _, hgf, hU⟩ ↦ hU ▸ hgf ▸ g.le_domain_toRationalMap

/-- The relative domain of definition of an `S`-rational map is dense. -/
theorem RationalMap.dense_domainOver (sX : X ⟶ S) (sY : Y ⟶ S) (f : X ⤏ Y) [f.IsOver sX sY] :
    Dense (X := X) (f.domainOver sX sY) := by
  obtain ⟨g, _, rfl⟩ := f.exists_partialMap_over sX sY
  exact g.dense_domain.mono (g.le_domainOver_toRationalMap sX sY)

/-- When `X` is reduced and `S` is separated, every partial map representing an `S`-rational map
is over `S`, so the relative domain of definition equals `f.domain`. -/
theorem RationalMap.domainOver_eq_domain [IsReduced X] [S.IsSeparated] (sX : X ⟶ S) (sY : Y ⟶ S)
    (f : X ⤏ Y) [f.IsOver sX sY] : f.domainOver sX sY = f.domain := by
  refine le_antisymm (f.domainOver_le_domain sX sY) (sSup_le fun _ ⟨g, hg, hU⟩ ↦ ?_)
  have : g.toRationalMap.IsOver sX sY := hg ▸ ‹_›
  have : g.IsOver sX sY := (PartialMap.isOver_toRationalMap_iff_of_isSeparated).mp this
  exact hU ▸ hg ▸ g.le_domainOver_toRationalMap sX sY

/-- The rational map of an `S`-morphism has relative domain of definition `⊤`. -/
@[simp]
theorem Hom.domainOver_toRationalMap (g : X ⟶ Y) {sX : X ⟶ S} {sY : Y ⟶ S}
    (hg : g ≫ sY = sX) :
    g.toRationalMap.domainOver sX sY = ⊤ :=
  have := g.isOver_toPartialMap hg
  top_le_iff.mp (g.toPartialMap.le_domainOver_toRationalMap sX sY)

/-! ### Relative maximal representative -/

/-- The open cover of `f.domainOver sX sY` consisting of the domains of all `S`-partial maps
representing `f`. -/
private noncomputable def openCoverDomainOver (sX : X ⟶ S) (sY : Y ⟶ S) (f : X ⤏ Y) :
    (f.domainOver sX sY).toScheme.OpenCover where
  I₀ := domainOverSet sX sY f
  X U := U.val.toScheme
  f U := X.homOfLE (le_domainOver_of_mem U.property)
  mem₀ := by
    rw [presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun U ↦ by dsimp only; infer_instance⟩
    obtain ⟨U, hU, hxU⟩ := TopologicalSpace.Opens.mem_sSup.mp x.property
    refine ⟨⟨U, hU⟩, ⟨x.val, hxU⟩, Subtype.ext (by dsimp only; simp)⟩

/-- Auxiliary helper extracting the chosen `S`-partial map on each chart of `domainOverSet`. -/
private noncomputable def domainOverRep {sX : X ⟶ S} {sY : Y ⟶ S} {f : X ⤏ Y}
    (U : domainOverSet sX sY f) : X.PartialMap Y :=
  U.property.choose

private theorem domainOverRep_isOver {sX : X ⟶ S} {sY : Y ⟶ S} {f : X ⤏ Y}
    (U : domainOverSet sX sY f) : (domainOverRep U).IsOver sX sY :=
  U.property.choose_spec.choose

private theorem domainOverRep_toRationalMap {sX : X ⟶ S} {sY : Y ⟶ S} {f : X ⤏ Y}
    (U : domainOverSet sX sY f) : (domainOverRep U).toRationalMap = f :=
  U.property.choose_spec.choose_spec.1

private theorem domainOverRep_domain {sX : X ⟶ S} {sY : Y ⟶ S} {f : X ⤏ Y}
    (U : domainOverSet sX sY f) : (domainOverRep U).domain = U.val :=
  U.property.choose_spec.choose_spec.2

/-- Compatibility on chart overlaps for gluing `RationalMap.toPartialMapOver`. -/
private theorem toPartialMapOver_compat [IsReduced X] {sX : X ⟶ S} {sY : Y ⟶ S}
    [IsSeparated sY] {f : X ⤏ Y} (U V : domainOverSet sX sY f) :
    pullback.fst (X.homOfLE (le_domainOver_of_mem U.property))
        (X.homOfLE (le_domainOver_of_mem V.property)) ≫
        (X.isoOfEq (domainOverRep_domain U)).inv ≫ (domainOverRep U).hom =
      pullback.snd (X.homOfLE (le_domainOver_of_mem U.property))
        (X.homOfLE (le_domainOver_of_mem V.property)) ≫
        (X.isoOfEq (domainOverRep_domain V)).inv ≫ (domainOverRep V).hom := by
  have := domainOverRep_isOver U
  have := domainOverRep_isOver V
  have hUV : (domainOverRep U).equiv (domainOverRep V) := PartialMap.toRationalMap_eq_iff.mp
    ((domainOverRep_toRationalMap U).trans (domainOverRep_toRationalMap V).symm)
  have heq := (PartialMap.equiv_iff_of_isSeparated sX sY).mp hUV
  rw [PartialMap.restrict_hom, PartialMap.restrict_hom] at heq
  let fU := X.homOfLE (le_domainOver_of_mem U.property)
  let fV := X.homOfLE (le_domainOver_of_mem V.property)
  have hp := isPullback_opens_inf_le (le_domainOver_of_mem U.property)
    (le_domainOver_of_mem V.property)
  have hdom : U.val ⊓ V.val = (domainOverRep U).domain ⊓ (domainOverRep V).domain :=
    congrArg₂ (· ⊓ ·) (domainOverRep_domain U).symm (domainOverRep_domain V).symm
  refine (cancel_epi hp.isoPullback.hom).mp ?_
  rw [← cancel_epi (X.isoOfEq hdom).inv, ← Category.assoc, ← Category.assoc]
  have h1 : (X.isoOfEq hdom).inv ≫ hp.isoPullback.hom ≫
      pullback.fst fU fV ≫ (X.isoOfEq (domainOverRep_domain U)).inv = X.homOfLE inf_le_left := by
    rw [← Category.assoc, ← cancel_mono (domainOverRep U).domain.ι,
      Category.assoc, Category.assoc, Category.assoc, Scheme.isoOfEq_inv_ι,
      reassoc_of% hp.isoPullback_hom_fst, Scheme.homOfLE_ι, Scheme.isoOfEq_inv_ι,
      Scheme.homOfLE_ι]
  have h2 : (X.isoOfEq hdom).inv ≫ hp.isoPullback.hom ≫
      pullback.snd fU fV ≫ (X.isoOfEq (domainOverRep_domain V)).inv = X.homOfLE inf_le_right := by
    rw [← Category.assoc, ← cancel_mono (domainOverRep V).domain.ι,
      Category.assoc, Category.assoc, Category.assoc, Scheme.isoOfEq_inv_ι,
      reassoc_of% hp.isoPullback_hom_snd, Scheme.homOfLE_ι, Scheme.isoOfEq_inv_ι,
      Scheme.homOfLE_ι]
  calc (((X.isoOfEq hdom).inv ≫ hp.isoPullback.hom) ≫ pullback.fst fU fV) ≫
        (X.isoOfEq (domainOverRep_domain U)).inv ≫ (domainOverRep U).hom
      = ((X.isoOfEq hdom).inv ≫ hp.isoPullback.hom ≫ pullback.fst fU fV ≫
          (X.isoOfEq (domainOverRep_domain U)).inv) ≫ (domainOverRep U).hom := by
        simp only [Category.assoc]
    _ = _ := by
        rw [h1, heq, ← h2]
        -- The local morphisms fU and fV are the two open-cover inclusions.
        simp only [Category.assoc, fU, fV]

private noncomputable def toPartialMapOverHom [IsReduced X] {sX : X ⟶ S} {sY : Y ⟶ S}
    [IsSeparated sY] (f : X ⤏ Y) : (f.domainOver sX sY).toScheme ⟶ Y :=
  (openCoverDomainOver sX sY f).glueMorphisms
    (fun U : domainOverSet sX sY f ↦
      (X.isoOfEq (domainOverRep_domain U)).inv ≫ (domainOverRep U).hom)
    toPartialMapOver_compat

private theorem homOfLE_toPartialMapOverHom [IsReduced X] {sX : X ⟶ S} {sY : Y ⟶ S}
    [IsSeparated sY] (f : X ⤏ Y) (U : domainOverSet sX sY f)
    (h : U.val ≤ f.domainOver sX sY) :
    X.homOfLE h ≫ toPartialMapOverHom f =
      (X.isoOfEq (domainOverRep_domain U)).inv ≫ (domainOverRep U).hom :=
  (openCoverDomainOver sX sY f).ι_glueMorphisms _ _ U

private theorem toPartialMapOverHom_comp [IsReduced X] {sX : X ⟶ S} {sY : Y ⟶ S}
    [IsSeparated sY] (f : X ⤏ Y) :
    toPartialMapOverHom f ≫ sY = (f.domainOver sX sY).ι ≫ sX := by
  refine (openCoverDomainOver sX sY f).hom_ext _ _ fun U ↦ ?_
  dsimp only [openCoverDomainOver] at U ⊢
  have := domainOverRep_isOver U
  have hι := homOfLE_toPartialMapOverHom f U (le_domainOver_of_mem U.property)
  rw [← Category.assoc, hι, Category.assoc, (domainOverRep U).over sX sY,
    Scheme.isoOfEq_inv_ι_assoc, Scheme.homOfLE_ι_assoc]

private theorem homOfLE_toPartialMapOverHom_eq [IsReduced X] {sX : X ⟶ S} {sY : Y ⟶ S}
    [IsSeparated sY] (g : X.PartialMap Y) [g.IsOver sX sY] :
    X.homOfLE (g.le_domainOver_toRationalMap sX sY) ≫
      toPartialMapOverHom (sX := sX) (sY := sY) g.toRationalMap = g.hom := by
  let U : domainOverSet sX sY g.toRationalMap := ⟨g.domain, g, ‹_›, rfl, rfl⟩
  have hι := homOfLE_toPartialMapOverHom g.toRationalMap U (g.le_domainOver_toRationalMap sX sY)
  have := domainOverRep_isOver U
  have hrep : domainOverRep U = g :=
    (PartialMap.equiv_iff_of_domain_eq_of_isSeparated sX sY (domainOverRep_domain U)).mp
      (PartialMap.toRationalMap_eq_iff.mp (domainOverRep_toRationalMap U))
  obtain ⟨e, he⟩ := (PartialMap.ext_iff _ _).mp hrep
  have hcancel : (X.isoOfEq (domainOverRep_domain U)).inv ≫ (X.isoOfEq e).hom =
      𝟙 g.domain.toScheme := by
    rw [← cancel_mono g.domain.ι, Category.id_comp, Category.assoc, Scheme.isoOfEq_hom_ι,
      Scheme.isoOfEq_inv_ι]
  rw [hι, he, ← Category.assoc, hcancel, Category.id_comp]

/-- If `f : X ⤏ Y` is an `S`-rational map from a reduced scheme `X` to a scheme `Y` separated
over `S`, then `f` is canonically represented by an `S`-partial map on `f.domainOver sX sY`. -/
@[stacks 0A1Y "relative version"]
noncomputable def RationalMap.toPartialMapOver [IsReduced X] (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsSeparated sY] (f : X ⤏ Y) [f.IsOver sX sY] : X.PartialMap Y :=
  ⟨f.domainOver sX sY, f.dense_domainOver sX sY, toPartialMapOverHom f⟩

/-- The domain of `f.toPartialMapOver sX sY` is `f.domainOver sX sY`. -/
@[simp]
theorem RationalMap.toPartialMapOver_domain [IsReduced X] (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsSeparated sY] (f : X ⤏ Y) [f.IsOver sX sY] :
    (f.toPartialMapOver sX sY).domain = f.domainOver sX sY :=
  (rfl)

/-- The maximal representative `f.toPartialMapOver sX sY` is an `S`-partial map. -/
instance RationalMap.isOver_toPartialMapOver [IsReduced X] (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsSeparated sY] (f : X ⤏ Y) [f.IsOver sX sY] :
    (f.toPartialMapOver sX sY).IsOver sX sY :=
  ⟨toPartialMapOverHom_comp f⟩

/-- Restricting `(g.toRationalMap.toPartialMapOver sX sY)` back to `g.domain` recovers `g.hom`. -/
theorem PartialMap.toPartialMapOver_toRationalMap_restrict [IsReduced X] (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsSeparated sY] (g : X.PartialMap Y) [g.IsOver sX sY] :
    ((g.toRationalMap.toPartialMapOver sX sY).restrict _ g.dense_domain
      ((g.le_domainOver_toRationalMap sX sY).trans_eq
        (g.toRationalMap.toPartialMapOver_domain sX sY).symm)).hom = g.hom := by
  rw [PartialMap.restrict_hom]
  exact homOfLE_toPartialMapOverHom_eq (sX := sX) (sY := sY) g

/-- Any `S`-partial map representing `f` is the restriction of `f.toPartialMapOver sX sY` on any
open contained in `f.domainOver sX sY`. -/
theorem PartialMap.hom_eq_homOfLE_comp_toPartialMapOver [IsReduced X] (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsSeparated sY] (P : X.PartialMap Y) [P.IsOver sX sY] {f : X ⤏ Y} [f.IsOver sX sY]
    (hP : P.toRationalMap = f)
    (h : P.domain ≤ (f.toPartialMapOver sX sY).domain) :
    P.hom = X.homOfLE h ≫ (f.toPartialMapOver sX sY).hom := by
  subst hP
  exact (P.toPartialMapOver_toRationalMap_restrict sX sY).symm

/-- The canonical `S`-partial map `f.toPartialMapOver sX sY` represents `f`. -/
@[simp]
theorem RationalMap.toRationalMap_toPartialMapOver [IsReduced X] (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsSeparated sY] (f : X ⤏ Y) [f.IsOver sX sY] :
    (f.toPartialMapOver sX sY).toRationalMap = f := by
  obtain ⟨g, _, rfl⟩ := f.exists_partialMap_over sX sY
  rw [← (g.toRationalMap.toPartialMapOver sX sY).restrict_toRationalMap
    g.domain g.dense_domain ((g.le_domainOver_toRationalMap sX sY).trans_eq
      (g.toRationalMap.toPartialMapOver_domain sX sY).symm)]
  congr 1
  refine PartialMap.ext _ _ rfl ?_
  dsimp only [PartialMap.restrict]
  rw [Scheme.isoOfEq_rfl, Iso.refl_hom, Category.id_comp]
  exact PartialMap.toPartialMapOver_toRationalMap_restrict sX sY g

/-- At the generic point of an integral scheme, `f.toPartialMapOver sX sY` agrees with
`f.fromFunctionField`. -/
@[simp]
theorem RationalMap.fromFunctionField_toPartialMapOver [IsIntegral X] (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsSeparated sY] (f : X ⤏ Y) [f.IsOver sX sY] :
    (f.toPartialMapOver sX sY).fromFunctionField = f.fromFunctionField := by
  rw [← RationalMap.fromFunctionField_toRationalMap, f.toRationalMap_toPartialMapOver sX sY]

/-- When `Y` and `S` are separated, `f.toPartialMapOver sX sY` equals Mathlib's
`f.toPartialMap`. -/
theorem RationalMap.toPartialMapOver_eq_toPartialMap [IsReduced X] [Y.IsSeparated] [S.IsSeparated]
    (sX : X ⟶ S) (sY : Y ⟶ S) (f : X ⤏ Y) [f.IsOver sX sY] :
    f.toPartialMapOver sX sY = f.toPartialMap := by
  have hdom : (f.toPartialMapOver sX sY).domain = f.toPartialMap.domain :=
    (f.toPartialMapOver_domain sX sY).trans (f.domainOver_eq_domain sX sY)
  refine (PartialMap.equiv_iff_of_domain_eq_of_isSeparated
    (terminal.from X) (terminal.from Y) hdom).mp ?_
  have h1 := toRationalMap_toPartialMapOver sX sY f
  rw [← PartialMap.toRationalMap_eq_iff, h1, f.toRationalMap_toPartialMap]

/-- Any `S`-morphism from `(f.toPartialMapOver sX sY).domain.toScheme` to `Y` extending a
representing `S`-partial map equals `(f.toPartialMapOver sX sY).hom`. -/
theorem RationalMap.eq_toPartialMapOver_hom_of_restrict [IsReduced X] (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsSeparated sY] {f : X ⤏ Y} [f.IsOver sX sY] (P : X.PartialMap Y) [P.IsOver sX sY]
    (hP : P.toRationalMap = f)
    {g : (f.toPartialMapOver sX sY).domain.toScheme ⟶ Y}
    (hg : g ≫ sY = (f.toPartialMapOver sX sY).domain.ι ≫ sX)
    (hext : X.homOfLE ((hP ▸ P.le_domainOver_toRationalMap sX sY).trans_eq
      (f.toPartialMapOver_domain sX sY).symm) ≫ g = P.hom) :
    g = (f.toPartialMapOver sX sY).hom := by
  have : IsDominant (X.homOfLE ((hP ▸ P.le_domainOver_toRationalMap sX sY).trans_eq
      (f.toPartialMapOver_domain sX sY).symm)) :=
    Opens.isDominant_homOfLE P.dense_domain _
  refine ext_of_isDominant_of_isSeparated sY ?_
    (X.homOfLE ((hP ▸ P.le_domainOver_toRationalMap sX sY).trans_eq
      (f.toPartialMapOver_domain sX sY).symm)) ?_
  · rw [hg, (f.toPartialMapOver sX sY).over sX sY]
  · rw [hext, P.hom_eq_homOfLE_comp_toPartialMapOver sX sY hP _]

end AlgebraicGeometry.Scheme
