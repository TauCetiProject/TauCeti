/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.JacobsonSpace

import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.Spectrum.Prime.DimensionTwoOpens

/-!
# Closed points of locally Noetherian schemes

Every nonempty closed subset of a locally Noetherian scheme contains a point closed in the
ambient scheme. The proof uses the reduced closure of a point closed in an affine open.
A proper specialization of that point is closed because the reduced closure has local
dimension at most one at each specialization.

This proof adapts AxiomMath/Stacks at `0fda22615cc667db43a1f335ab21abba659c976e`,
`StacksFrontier/AlgebraicGeometry/Properties/NoetherianClosedPoints.lean`, lines 44–283
(Apache 2.0). See [Stacks, Tag 02IL](https://stacks.math.columbia.edu/tag/02IL).
-/

public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- On an integral, locally Noetherian scheme, if a point `x` specializing to `y` is itself an
open point, then the local ring at `y` has Krull dimension less than two. -/
private theorem local_stalk_dim_lt_two_of_open_singleton {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsIntegral Y] (x y : Y) (hxy : x ⤳ y) (U : Set Y)
    (hU : U = {x}) (hUopen : IsOpen U) :
    ringKrullDim (Y.presheaf.stalk y) < 2 := by
  let R := Y.presheaf.stalk y
  let f := Y.fromSpecStalk y
  let V : Set (PrimeSpectrum R) := f ⁻¹' U
  have hVopen : IsOpen V := hUopen.preimage f.continuous
  have hxrange : x ∈ Set.range f := by
    rw [Scheme.range_fromSpecStalk]
    exact hxy
  obtain ⟨p, hp⟩ := hxrange
  have hpV : p ∈ V := by
    change f p ∈ U
    rw [hp, hU]
    simp
  have hf_inj : Function.Injective f := f.isEmbedding.injective
  have hV : V = {p} := by
    ext q
    constructor
    · intro hq
      apply Set.mem_singleton_iff.mpr
      apply hf_inj
      have hq' : f q ∈ ({x} : Set Y) := by
        change f q ∈ U at hq
        rw [hU] at hq
        exact hq
      exact (Set.mem_singleton_iff.mp hq').trans hp.symm
    · rintro rfl
      exact hpV
  have hnot : ¬ 2 ≤ ringKrullDim R := by
    intro hdim
    have hinf := TauCeti.PrimeSpectrum.infinite_of_two_le_ringKrullDim R hdim V hVopen
      ⟨p, hpV⟩
    exact hinf (hV ▸ Set.finite_singleton p)
  exact lt_of_not_ge hnot

/-- The range of the inclusion of the reduced induced subscheme on a closed set `Z` is `Z`. -/
private theorem range_subschemeι_vanishingIdeal {X : Scheme.{u}} (Z : Closeds X) :
    Set.range (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = Z := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]

/-- If `{x}` is not closed, then its closure contains a point other than `x`. -/
private theorem exists_mem_closure_singleton_ne {X : Type*} [TopologicalSpace X] {x : X}
    (hx : ¬ IsClosed ({x} : Set X)) : ∃ y ∈ closure ({x} : Set X), y ≠ x := by
  by_contra! h
  exact hx (closure_subset_iff_isClosed.mp fun y hy => h y hy)

/-- A point closed in a nonempty affine open. -/
private theorem exists_closedPoint_in_open (X : Scheme.{u}) (x₀ : X) :
    ∃ (U : X.Opens) (x : U), IsClosed ({x} : Set U) := by
  let U : X.Opens := (X.affineCover.f (X.affineCover.idx x₀)).opensRange
  have hUaff : IsAffineOpen U :=
    isAffineOpen_opensRange (X.affineCover.f (X.affineCover.idx x₀))
  let : CompactSpace {y : X // y ∈ U.carrier} := isCompact_iff_compactSpace.mp hUaff.isCompact
  have hx₀U : x₀ ∈ U.carrier := by
    simpa [U] using X.affineCover.covers x₀
  let : Nonempty {y : X // y ∈ U.carrier} := ⟨⟨x₀, hx₀U⟩⟩
  obtain ⟨xU, -, hxUclosed⟩ :=
    IsClosed.exists_closed_singleton (X := {y : X // y ∈ U.carrier}) isClosed_univ
      Set.univ_nonempty
  exact ⟨U, xU, hxUclosed⟩

/-- The ambient closure of a point closed in an open meets that open only at the given point. -/
private theorem closure_singleton_inter_of_isClosed_in_open {X : Scheme.{u}}
    (U : X.Opens) (xU : U) (hxUclosed : IsClosed ({xU} : Set U)) :
    closure ({xU.val} : Set X) ∩ U.carrier = {xU.val} := by
  let x : X := xU.val
  have hxU : x ∈ U.carrier := xU.property
  have hpre : (Subtype.val : {y : X // y ∈ U.carrier} → X) ⁻¹'
      closure ({x} : Set X) = closure ({xU} : Set {y : X // y ∈ U.carrier}) := by
    calc
      (Subtype.val : {y : X // y ∈ U.carrier} → X) ⁻¹' closure ({x} : Set X) =
          closure ((Subtype.val : {y : X // y ∈ U.carrier} → X) ⁻¹' ({x} : Set X)) :=
        U.is_open'.isOpenMap_subtypeVal.preimage_closure_eq_closure_preimage
          continuous_subtypeVal _
      _ = closure ({xU} : Set {y : X // y ∈ U.carrier}) := by
        congr 1
        ext y
        change y.val = xU.val ↔ y = xU
        exact Subtype.ext_iff.symm
  ext y
  constructor
  · rintro ⟨hyc, hyU⟩
    have hy' : (⟨y, hyU⟩ : {y : X // y ∈ U.carrier}) ∈
        closure ({xU} : Set {y : X // y ∈ U.carrier}) := by
      have : (⟨y, hyU⟩ : {y : X // y ∈ U.carrier}) ∈
          (Subtype.val : {y : X // y ∈ U.carrier} → X) ⁻¹'
          closure ({x} : Set X) := by
        change (⟨y, hyU⟩ : {y : X // y ∈ U.carrier}).val ∈ closure ({x} : Set X)
        exact hyc
      exact hpre.symm ▸ this
    have hy'' : (⟨y, hyU⟩ : {y : X // y ∈ U.carrier}) ∈
        ({xU} : Set {y : X // y ∈ U.carrier}) := by
      have heqClosure : closure ({xU} : Set {y : X // y ∈ U.carrier}) =
          ({xU} : Set {y : X // y ∈ U.carrier}) :=
        hxUclosed.closure_eq
      simpa only [heqClosure] using hy'
    have : (⟨y, hyU⟩ : U) = xU := Set.mem_singleton_iff.mp hy''
    simpa [x] using congrArg Subtype.val this
  · intro hy
    have : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact ⟨subset_closure (Set.mem_singleton x), hxU⟩

/-- In a locally Noetherian integral scheme an open singleton has a closed specialization. -/
private theorem exists_closedPoint_of_isOpen_singleton (Y : Scheme.{u}) [IsLocallyNoetherian Y]
    [IsIntegral Y] (x : Y) (hx : IsOpen ({x} : Set Y)) : (closedPoints Y).Nonempty := by
  by_cases hxclosed : IsClosed ({x} : Set Y)
  · exact ⟨x, mem_closedPoints_iff.mpr hxclosed⟩
  obtain ⟨y, hyC, hyx⟩ := exists_mem_closure_singleton_ne hxclosed
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hyC
  refine ⟨y, mem_closedPoints_iff.mpr ?_⟩
  by_contra hyclosed
  obtain ⟨z, hzyC, hzy⟩ := exists_mem_closure_singleton_ne hyclosed
  have hyz : y ⤳ z := specializes_iff_mem_closure.mpr hzyC
  have hdimZ := local_stalk_dim_lt_two_of_open_singleton x z (hxy.trans hyz) {x} rfl hx
  let : PartialOrder Y := specializationOrder Y
  have hyz' : z < y := lt_of_le_of_ne hyz hzy
  have hyx' : y < x := lt_of_le_of_ne hxy hyx
  have hcy : 1 ≤ Order.coheight y :=
    (show (1 : ℕ∞) ≤ Order.coheight x + 1 by simp).trans (Order.coheight_add_one_le hyx')
  have hcw : 2 ≤ Order.coheight z := by
    calc
      (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ Order.coheight y + 1 := add_le_add_left hcy 1
      _ ≤ Order.coheight z := Order.coheight_add_one_le hyz'
  have hdimlow : (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk z) := by
    rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight]
    exact WithBot.coe_le_coe.mpr hcw
  exact (not_lt_of_ge hdimlow) hdimZ

/-- The reduced induced subscheme on an irreducible closed subset is integral. -/
private theorem isIntegral_subscheme_vanishingIdeal {X : Scheme.{u}} (Z : Closeds X)
    (hZ : IsIrreducible (Z : Set X)) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let Y := I.subscheme
  let i := I.subschemeι
  have hrange : Set.range i = Z := range_subschemeι_vanishingIdeal Z
  have hpre : i ⁻¹' (Z : Set X) = (Set.univ : Set Y) := by
    rw [← hrange, Set.preimage_range]
  let e : Y ≃ₜ (Z : Set X) :=
    (Homeomorph.Set.univ Y).symm.trans <| (Homeomorph.setCongr hpre.symm).trans <|
      i.isEmbedding.homeomorphOfSubsetRange (by rw [hrange])
  have hY : IrreducibleSpace Y := (e.irreducibleSpace_iff).mpr
    ((isIrreducible_iff_irreducibleSpace).mp hZ)
  exact (isIntegral_iff_irreducibleSpace_and_isReduced Y).mpr
    ⟨hY, Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal Z⟩

/-- Every nonempty locally Noetherian scheme has a closed point. -/
theorem closedPoints_nonempty (X : Scheme.{u}) [IsLocallyNoetherian X] [Nonempty X] :
    (closedPoints X).Nonempty := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨U, xU, hxUclosed⟩ := exists_closedPoint_in_open X x₀
  let x : X := xU.val
  have hxU : x ∈ U.carrier := xU.property
  have hclosureInter := closure_singleton_inter_of_isClosed_in_open U xU hxUclosed
  let C : Closeds X := ⟨closure ({x} : Set X), isClosed_closure⟩
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal C
  let Y : Scheme := I.subscheme
  let i : Y ⟶ X := I.subschemeι
  have hrange : Set.range i = closure ({x} : Set X) := range_subschemeι_vanishingIdeal C
  have hmem_range (y : X) (hxy : x ⤳ y) : y ∈ Set.range i := by
    rw [hrange]
    exact hxy.mem_closure
  obtain ⟨xY, hixY⟩ := hmem_range x specializes_rfl
  let : IsClosedImmersion i := inferInstance
  let : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian i
  let : IsIntegral Y := isIntegral_subscheme_vanishingIdeal C
    (isIrreducible_iff_closure.mpr isIrreducible_singleton)
  let UY : Set Y := i ⁻¹' U.carrier
  have hUYopen : IsOpen UY := U.is_open'.preimage i.continuous
  have hUY : UY = {xY} := by
    ext y
    constructor
    · intro hy
      apply Set.mem_singleton_iff.mpr
      apply i.isEmbedding.injective
      have hycl : i y ∈ closure ({x} : Set X) := hrange ▸ ⟨y, rfl⟩
      have hyx : i y = x := by
        have : i y ∈ closure ({x} : Set X) ∩ U.carrier := ⟨hycl, hy⟩
        have hmem : i y ∈ ({x} : Set X) :=
          (congrArg (fun s : Set X => i y ∈ s) hclosureInter).mp this
        exact Set.mem_singleton_iff.mp hmem
      exact hyx.trans hixY.symm
    · intro hy
      have hy' : y = xY := Set.mem_singleton_iff.mp hy
      subst y
      change i xY ∈ U.carrier
      rw [hixY]
      exact hxU
  obtain ⟨y, hy⟩ := exists_closedPoint_of_isOpen_singleton Y xY (hUY ▸ hUYopen)
  refine ⟨i y, ?_⟩
  change y ∈ i ⁻¹' closedPoints X
  rw [i.isClosedEmbedding.preimage_closedPoints]
  exact hy

/-- Every nonempty closed subset of a locally Noetherian scheme contains a point that is
closed in the ambient scheme. -/
theorem nonempty_inter_closedPoints_of_isClosed (X : Scheme.{u}) [IsLocallyNoetherian X]
    {Z : Set X} (hZ : Z.Nonempty) (hZ' : IsClosed Z) :
    (Z ∩ closedPoints X).Nonempty := by
  classical
  let T : Closeds X := ⟨Z, hZ'⟩
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal T
  let Y : Scheme := I.subscheme
  let i : Y ⟶ X := I.subschemeι
  have hrange : Set.range i = Z := range_subschemeι_vanishingIdeal T
  have hYnonempty : Nonempty Y := by
    obtain ⟨z, hz⟩ := hZ
    obtain ⟨y, -⟩ : z ∈ Set.range i := by simpa [hrange] using hz
    exact ⟨y⟩
  let : IsClosedImmersion i := inferInstance
  let : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian i
  obtain ⟨y, hyclosed⟩ := closedPoints_nonempty Y
  refine ⟨i y, ?_, ?_⟩
  · simp [← hrange]
  · change y ∈ i ⁻¹' closedPoints X
    rw [i.isClosedEmbedding.preimage_closedPoints]
    exact hyclosed

/-- Every point of a locally Noetherian scheme specializes to a closed point. -/
theorem exists_specializes_closedPoint (X : Scheme.{u}) [IsLocallyNoetherian X] (x : X) :
    ∃ y ∈ closedPoints X, Specializes x y := by
  obtain ⟨y, ⟨hyclosure, hyclosed⟩⟩ := nonempty_inter_closedPoints_of_isClosed X
    ⟨x, subset_closure (Set.mem_singleton x)⟩ isClosed_closure
  exact ⟨y, hyclosed, specializes_iff_mem_closure.mpr hyclosure⟩

end AlgebraicGeometry
