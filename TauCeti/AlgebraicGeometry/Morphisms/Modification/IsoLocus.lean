/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Birational.FunctionField.Basic
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.NoetherianSpace.ClosedPoints
import TauCeti.Topology.Sober


/-!
# Where a modification is an isomorphism

Let `f : X ⟶ Y` be a modification, that is, a proper morphism which is an isomorphism over a dense
open of `Y` with dense preimage, with `X` reduced and `Y` integral. This file locates its iso locus,
the largest open of `Y` over which `f` is an isomorphism.

Over the generic point of `Y`, the inverse of `f` gives a dominant section. By the valuative
criterion this section extends over a neighbourhood of every point of `Y` whose local ring is a
valuation ring, so `f` is an isomorphism near each such point. If `Y` is moreover normal, then `f`
is an isomorphism near every point of `Y` over which it is quasi-finite at some point, for
instance every point with finite fibre: since `Y` is its own normalization in its function field,
the relative normalization of `Y` in `X` is `Y` itself, and Zariski's main theorem makes `f` an
open immersion on its quasi-finite locus.

If `Y` is normal and locally Noetherian, its local rings at codimension-one points are discrete
valuation rings, so the centre of `f`, the closed set of points over which `f` is not an
isomorphism, has codimension at least two. On a surface it consists of closed points, finitely
many when `Y` is Noetherian. This is the first step in factoring a proper birational morphism
of Noetherian regular surfaces into blowups of closed points: the morphism is an isomorphism
away from finitely many closed points, at each of which one shows it factors through the blowup.

## Main results

* `AlgebraicGeometry.Scheme.Hom.mem_isoLocus_of_valuationRing`: a modification with reduced source
  and integral target is an isomorphism near each point whose local ring is a valuation ring.
* `AlgebraicGeometry.Scheme.Hom.isIso_fromNormalization_of_isModification`: the relative
  normalization of a normal integral scheme in the source of a modification is trivial.
* `AlgebraicGeometry.Scheme.Hom.mem_isoLocus_iff_exists_quasiFiniteAt`: over a normal integral
  target, a modification with reduced source is an isomorphism near a point exactly when it is
  quasi-finite at some point of its fibre.
* `AlgebraicGeometry.Scheme.Hom.mem_isoLocus_of_finite_preimage_singleton`: such a modification is
  an isomorphism near every point with finite fibre.
* `AlgebraicGeometry.Scheme.Hom.exists_not_isClosed_of_mem_centre`: for such a modification, the
  fibre over a point of the centre contains a point which is not closed.
* `AlgebraicGeometry.Scheme.Hom.mem_isoLocus_of_coheight_eq_one`: over a locally Noetherian
  normal integral target, it is an isomorphism near every point of codimension one.
* `AlgebraicGeometry.Scheme.Hom.two_le_coheight_of_mem_centre`: under the same hypotheses, each
  point of the centre has codimension at least two.
* `AlgebraicGeometry.Scheme.Hom.centre_subset_closedPoints` and
  `AlgebraicGeometry.Scheme.Hom.finite_centre`: over a normal, locally Noetherian, integral scheme
  of dimension at most two, its centre consists of closed points; when the target is Noetherian,
  it is finite.
* `AlgebraicGeometry.Scheme.Hom.ringKrullDim_stalk_eq_two_of_mem_centre`: the local ring at
  each centre point of a normal surface has dimension two.
* `AlgebraicGeometry.Scheme.Hom.exists_specializes_ne_of_mem_exceptionalLocus`: over a normal
  surface, a point over the centre that is not closed specializes to a different point of its
  fibre.
* `AlgebraicGeometry.Scheme.Hom.one_le_coheight_of_mem_exceptionalLocus`: for a modification with
  locally Noetherian source, the points of the exceptional locus have codimension at least one.
* `AlgebraicGeometry.Scheme.Hom.finite_setOf_mem_exceptionalLocus_coheight_eq_one`: from a
  Noetherian source, only finitely many points of codimension one lie over the centre.

## References

* [The Stacks Project, Lemma 33.17.3](https://stacks.math.columbia.edu/tag/0BFP), the iso locus of
  a proper birational morphism with reduced source.
* [The Stacks Project, Lemma 54.17.1](https://stacks.math.columbia.edu/tag/0C5R), whose proof
  starts from the codimension-one case on a regular surface.
* This file adapts `QPainleve/AlgebraicGeometry/Morphisms/Modification/IsoLocus.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

open CategoryTheory Order TopologicalSpace TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A modification with irreducible target has a dominant section over the generic point of its
target: the inverse of `f` over a dense open, restricted to the generic point. -/
theorem exists_isDominant_section_genericPoint [IrreducibleSpace Y] [IsModification f] :
    ∃ s : Spec Y.functionField ⟶ X,
      s ≫ f = Y.fromSpecStalk (genericPoint Y) ∧ IsDominant s := by
  obtain ⟨U, hU, hpre, hIso⟩ := IsModification.exists_isIso_morphismRestrict (f := f)
  obtain ⟨z, hz⟩ := hU.nonempty
  have hη : genericPoint Y ∈ U := (genericPoint_specializes z).mem_open U.isOpen hz
  let s := U.fromSpecStalkOfMem (genericPoint Y) hη ≫ inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι
  have hs : s ≫ f = Y.fromSpecStalk (genericPoint Y) := by
    simp [s, ← morphismRestrict_ι]
  have : IsDominant (f ⁻¹ᵁ U).ι := Opens.isDominant_ι hpre
  exact ⟨s, hs, inferInstanceAs (IsDominant (_ ≫ inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι))⟩

/-- **A modification is an isomorphism at valuation rings.** A modification with reduced source and
integral target is an isomorphism over a neighbourhood of every point of the target whose local
ring is a valuation ring. -/
@[stacks 0BFP "(2), for valuation rings and an integral target"]
theorem mem_isoLocus_of_valuationRing [IsReduced X] [IsIntegral Y] [IsModification f]
    (y : Y) [ValuationRing (Y.presheaf.stalk y)] : y ∈ f.isoLocus := by
  obtain ⟨s, hs, hdom⟩ := f.exists_isDominant_section_genericPoint
  obtain ⟨g, hy, hover, hff⟩ :=
    Scheme.exists_partialMap_of_valuationRing (𝟙 Y) f s (by simpa using hs) y
  have : IrreducibleSpace X := (IsModification.birational f).irreducibleSpace
  have : IsDominant g.hom := by
    apply g.isDominant_hom_iff_genericPoint_eq.mpr
    rw [← g.fromFunctionField_closedPoint_eq_hom, hff]
    have hη : IsLocalRing.closedPoint Y.functionField = genericPoint (Spec Y.functionField) :=
      Subsingleton.elim _ _
    rw [hη, s.genericPoint_eq_of_isDominant]
  exact f.le_isoLocus_of_isDominant_of_comp_eq_ι g.hom (by simpa using hover.over) hy

section Normal

variable [IsReduced X] [IsIntegral Y] [IsNormalScheme Y] [IsModification f]

/-- **The relative normalization along a modification of a normal scheme is trivial.** For a
modification `f : X ⟶ Y` with reduced source and normal integral target, the normalization of `Y`
in `X` is an isomorphism onto `Y`. -/
theorem isIso_fromNormalization_of_isModification : IsIso f.fromNormalization := by
  obtain ⟨s, hs, hdom⟩ := f.exists_isDominant_section_genericPoint
  exact f.isIso_fromNormalization_of_isDominant_section s hs

/-- A modification with reduced source and normal integral target is an isomorphism over a
neighbourhood of the image of any point at which it is quasi-finite. -/
theorem mem_isoLocus_of_quasiFiniteAt {x : X} (hx : f.QuasiFiniteAt x) : f x ∈ f.isoLocus := by
  let U := f.quasiFiniteLocus
  have := f.isIso_fromNormalization_of_isModification
  -- By Zariski's main theorem `f` is an open immersion on its quasi-finite locus, since its
  -- relative normalization is trivial.
  let g := U.ι ≫ f
  have : IsOpenImmersion g := by
    have h : g = (U.ι ≫ f.toNormalization) ≫ f.fromNormalization := by
      simp [g]
    rw [h]
    infer_instance
  have := (IsModification.birational f).irreducibleSpace
  have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense ⟨x, f.mem_quasiFiniteLocus.mpr hx⟩)
  have hs : (g.isoOpensRange.inv ≫ U.ι) ≫ f = g.opensRange.ι := by
    simpa only [Category.assoc] using g.isoOpensRange_inv_comp
  exact f.le_isoLocus_of_isDominant_of_comp_eq_ι _ hs ⟨⟨x, f.mem_quasiFiniteLocus.mpr hx⟩, rfl⟩

/-- **Zariski's main theorem for modifications.** A modification with reduced source and normal
integral target is an isomorphism over a neighbourhood of a point exactly when it is quasi-finite
at some point of the fibre. -/
@[stacks 0BFP "(4), for a normal integral target"]
theorem mem_isoLocus_iff_exists_quasiFiniteAt {y : Y} :
    y ∈ f.isoLocus ↔ ∃ x : X, f x = y ∧ f.QuasiFiniteAt x := by
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hq⟩ ↦ hx ▸ f.mem_isoLocus_of_quasiFiniteAt hq⟩
  obtain ⟨x, rfl⟩ := f.surjective y
  exact ⟨x, rfl, f.quasiFiniteAt_of_mem_isoLocus hy⟩

/-- A modification with reduced source and normal integral target is an isomorphism over a
neighbourhood of every point with finite fibre. -/
@[stacks 0BFP "(3), for a normal integral target"]
theorem mem_isoLocus_of_finite_preimage_singleton (y : Y) (hy : (f ⁻¹' {y}).Finite) :
    y ∈ f.isoLocus := by
  obtain ⟨x, rfl⟩ := f.surjective y
  have : Finite (f.fiber (f x)) := (f.fiberHomeo (f x)).finite_iff.mpr hy
  exact f.mem_isoLocus_of_quasiFiniteAt
    (quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _))

/-- **The fibre over a point of the centre has a non-closed point.** For a modification with
reduced source and normal integral target, the fibre over every point of the centre contains a point
which is not closed in the source, for example the generic point of an irreducible component of
positive dimension of the fibre. -/
theorem exists_not_isClosed_of_mem_centre {y : Y} (hy : y ∈ f.centre) :
    ∃ x : X, f x = y ∧ ¬ IsClosed ({x} : Set X) := by
  by_contra! h
  -- Otherwise the fibre, a Noetherian space since it is of finite type over a field, is finite,
  -- and `f` is an isomorphism near `y` by Zariski's main theorem.
  have : IsNoetherian (f.fiber y) := isNoetherian_of_finiteType (f.fiberToSpecResidueField y)
  refine f.mem_isoLocus_iff_notMem_centre.mp (f.mem_isoLocus_of_finite_preimage_singleton y ?_) hy
  rw [← f.range_fiberι, ← Set.image_univ]
  refine (isClosed_univ.finite_of_subset_closedPoints fun z _ ↦ ?_).image _
  exact preimage_closedPoints_subset (f.fiberι y).isEmbedding.injective (f.fiberι y).continuous
    (h _ ((f.range_fiberι y).le ⟨z, rfl⟩))

/-- A modification with reduced source and normal, locally Noetherian, integral target is an
isomorphism over a neighbourhood of every point of codimension one. -/
@[stacks 0BFP "(2), for a normal integral target"]
theorem mem_isoLocus_of_coheight_eq_one [IsLocallyNoetherian Y] {y : Y} (hy : coheight y = 1) :
    y ∈ f.isoLocus :=
  have := IsNormalScheme.isDiscreteValuationRing_stalk y hy
  f.mem_isoLocus_of_valuationRing y

/-- For a modification with reduced source and normal, locally Noetherian, integral target,
every point of its centre has codimension at least two. -/
theorem two_le_coheight_of_mem_centre [IsLocallyNoetherian Y] {y : Y} (hy : y ∈ f.centre) :
    2 ≤ coheight y := by
  have hnot : y ∉ f.isoLocus := by
    simpa only [f.centre_def, Set.mem_compl_iff, SetLike.mem_coe] using hy
  exact Scheme.two_le_coheight_of_notMem (IsModification.dense_isoLocus f).nonempty
    (fun _ hz ↦ f.mem_isoLocus_of_coheight_eq_one hz) hnot

/-- **The centre of a modification of a normal surface consists of closed points.** On a normal,
locally Noetherian, integral scheme of dimension at most two, the points over which a modification
with reduced source is not an isomorphism are closed. -/
theorem centre_subset_closedPoints [IsLocallyNoetherian Y] (hY : topologicalKrullDim Y ≤ 2) :
    f.centre ⊆ closedPoints Y := by
  intro y hy
  exact isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight hY
    (f.two_le_coheight_of_mem_centre hy)

/-- **The centre of a modification of a normal surface is finite.** On a normal Noetherian integral
scheme of dimension at most two, a modification with reduced source is an isomorphism away from
finitely many closed points. -/
theorem finite_centre [IsNoetherian Y] (hY : topologicalKrullDim Y ≤ 2) : f.centre.Finite :=
  f.isClosed_centre.finite_of_subset_closedPoints (f.centre_subset_closedPoints hY)

/-- **A point over the centre of a modification of a normal surface specializes within its
fibre.** For a modification with reduced source onto a normal, locally Noetherian, integral
scheme of dimension at most two, a point `x` over the centre which is not closed specializes to a
different point `x'` over the same point: a closed point of the closure of `x`, which lies over
`f x` since the centre consists of closed points. Such `x` is, for instance, the generic point of a
curve contracted by `f`. -/
theorem exists_specializes_ne_of_mem_exceptionalLocus [IsLocallyNoetherian Y]
    (hY : topologicalKrullDim Y ≤ 2) {x : X} (hx : x ∈ f.exceptionalLocus)
    (hcl : ¬ IsClosed ({x} : Set X)) : ∃ x', x ⤳ x' ∧ x ≠ x' ∧ f x' = f x := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨x', h, hx'cl⟩ := Scheme.exists_specializes_closedPoint x
  exact ⟨x', h, fun he ↦ hcl (he ▸ hx'cl),
    (h.map f.continuous).mem_closed (f.centre_subset_closedPoints hY
      (f.mem_exceptionalLocus_iff_mem_centre.mp hx)) rfl⟩

end Normal

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

attribute [local instance] specializationOrder

/-- The local ring at a centre point of a modification of a normal surface has dimension two. -/
lemma Scheme.Hom.ringKrullDim_stalk_eq_two_of_mem_centre {X Y : Scheme.{u}} [IsReduced X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (hY : topologicalKrullDim Y ≤ 2) (f : X ⟶ Y) [IsModification f] {y : Y} (hy : y ∈ f.centre) :
    ringKrullDim (Y.presheaf.stalk y) = 2 := by
  rw [ringKrullDim_stalk_eq_coheight]
  have h2 : coheight y = 2 := le_antisymm
    (WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim y).trans hY))
    (f.two_le_coheight_of_mem_centre hy)
  rw [h2, WithBot.coe_ofNat]

/-- The points of the exceptional locus of a modification with locally Noetherian source have
codimension at least one: the exceptional locus contains no generic point of a component. -/
theorem Scheme.Hom.one_le_coheight_of_mem_exceptionalLocus {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] (f : X ⟶ Y) [IsModification f] {x : X}
    (hx : x ∈ f.exceptionalLocus) : 1 ≤ coheight x :=
  Scheme.Opens.one_le_coheight_of_notMem (IsModification.witness_isoLocus f).dense_preimage
    (f.mem_exceptionalLocus_iff.mp hx)

/-- **A modification lies over its centre at only finitely many points of codimension one.** For a
modification `f : X ⟶ Y` from a scheme with Noetherian underlying space, the points of codimension
one of `X` over the centre of `f` are finitely many: the preimage of the iso locus is dense, so it
contains the generic points of `X`, and hence they are generic points of components of the
exceptional locus. If `X` is reduced and `Y` is a normal surface, these are the generic points of
the curves contracted by `f`, together with finitely many closed points. -/
theorem Scheme.Hom.finite_setOf_mem_exceptionalLocus_coheight_eq_one {X Y : Scheme.{u}}
    [NoetherianSpace X] (f : X ⟶ Y) [IsModification f] :
    {x ∈ f.exceptionalLocus | coheight x = 1}.Finite := by
  have : QuasiSober f.exceptionalLocus :=
    f.isClosed_exceptionalLocus.isClosedEmbedding_subtypeVal.quasiSober
  have hgen : genericPoints X ⊆ f ⁻¹ᵁ f.isoLocus :=
    Dense.genericPoints_subset (IsModification.witness_isoLocus f).dense_preimage
      (f ⁻¹ᵁ f.isoLocus).isOpen
  refine ((genericPoints.finite (X := f.exceptionalLocus)
    NoetherianSpace.finite_irreducibleComponents).image Subtype.val).subset ?_
  rintro x ⟨hx, h1⟩
  refine ⟨⟨x, hx⟩, isMax_iff_mem_genericPoints.mp fun y hxy ↦ ?_, rfl⟩
  by_contra hyx
  -- A proper generization of `x` has codimension zero, so it is a generic point of `X`.
  have hlt : x < (y : X) := lt_of_le_not_ge
    (Scheme.le_iff_specializes.mpr (Specializes.map hxy continuous_subtypeVal))
    fun h ↦ hyx (Topology.IsInducing.subtypeVal.specializes_iff.mp (Scheme.le_iff_specializes.mp h))
  have h0 : coheight (y : X) = 0 := by
    have h := coheight_add_one_le hlt
    rw [h1] at h
    exact nonpos_iff_eq_zero.mp
      ((ENat.add_le_add_iff_right ENat.one_ne_top).mp (h.trans_eq (zero_add 1).symm))
  exact f.mem_exceptionalLocus_iff.mp y.property
    (hgen (isMax_iff_mem_genericPoints.mp (coheight_eq_zero.mp h0)))

end AlgebraicGeometry
