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
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.ValuativeCriterion
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.NoetherianSpace.ClosedPoints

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
isomorphism, has codimension at least two. On a surface it therefore consists of finitely many
closed points. This is the first step in factoring a proper birational morphism of regular
surfaces into blowups of closed points: the morphism is an isomorphism away from finitely many
closed points, at each of which one shows it factors through the blowup.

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
* `AlgebraicGeometry.Scheme.Hom.mem_isoLocus_of_coheight_eq_one`: over a locally Noetherian
  normal integral target, it is an isomorphism near every point of codimension one.
* `AlgebraicGeometry.Scheme.Hom.centre_subset_closedPoints` and
  `AlgebraicGeometry.Scheme.Hom.finite_centre`: over a normal Noetherian integral scheme of
  dimension at most two, its centre is a finite set of closed points.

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
  have : IsDominant (U.fromSpecStalkOfMem (genericPoint Y) hη ≫ U.ι) := by
    rw [Opens.fromSpecStalkOfMem_ι]
    infer_instance
  have : IsDominant (U.fromSpecStalkOfMem (genericPoint Y) hη) :=
    IsDominant.of_comp_of_isOpenImmersion _ U.ι
  exact ⟨s, hs, inferInstanceAs (IsDominant (_ ≫ inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι))⟩

/-- **A modification is an isomorphism at valuation rings.** A modification with reduced source and
integral target is an isomorphism over a neighbourhood of every point of the target whose local
ring is a valuation ring. -/
@[stacks 0BFP "(2), for valuation rings and an integral target"]
theorem mem_isoLocus_of_valuationRing [IsReduced X] [IsIntegral Y] [IsModification f]
    (y : Y) [ValuationRing (Y.presheaf.stalk y)] : y ∈ f.isoLocus := by
  obtain ⟨s, hs, hdom⟩ := f.exists_isDominant_section_genericPoint
  obtain ⟨V, hy, g, hg, hdom'⟩ := f.exists_isDominant_section_of_valuationRing y s hs
  exact f.le_isoLocus_of_isDominant_of_comp_eq_ι g hg hy

section Normal

variable [IsReduced X] [IsIntegral Y] [IsNormalScheme Y] [IsModification f]

/-- **The relative normalization along a modification of a normal scheme is trivial.** For a
modification `f : X ⟶ Y` with reduced source and normal integral target, the normalization of `Y`
in `X` is an isomorphism onto `Y`. -/
theorem isIso_fromNormalization_of_isModification : IsIso f.fromNormalization := by
  let g := Y.fromSpecStalk (genericPoint Y)
  obtain ⟨s, hs, hdom⟩ := f.exists_isDominant_section_genericPoint
  -- The generic section `s` induces `m` from the normalization of `Y` in its function field,
  -- which is `Y` itself, to the normalization of `Y` in `X`; it is a section with dense range.
  let m := g.normalizationMap f s hs
  have : IsDominant (g.toNormalization ≫ m) :=
    (g.toNormalization_normalizationMap f s hs).symm ▸
      inferInstanceAs (IsDominant (s ≫ f.toNormalization))
  have : IsDominant m := IsDominant.of_comp g.toNormalization m
  have : IsDominant (inv g.fromNormalization ≫ m) := inferInstance
  exact isIso_of_isDominant_of_comp_eq_id (s := inv g.fromNormalization ≫ m)
    (by rw [Category.assoc, g.normalizationMap_fromNormalization, IsIso.inv_hom_id])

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

/-- A modification with reduced source and normal, locally Noetherian, integral target is an
isomorphism over a neighbourhood of every point of codimension one. -/
@[stacks 0BFP "(2), for a normal integral target"]
theorem mem_isoLocus_of_coheight_eq_one [IsLocallyNoetherian Y] {y : Y} (hy : coheight y = 1) :
    y ∈ f.isoLocus :=
  have := IsNormalScheme.isDiscreteValuationRing_stalk y hy
  f.mem_isoLocus_of_valuationRing y

/-- **The centre of a modification of a normal surface consists of closed points.** On a normal,
locally Noetherian, integral scheme of dimension at most two, the points over which a modification
with reduced source is not an isomorphism are closed. -/
theorem centre_subset_closedPoints [IsLocallyNoetherian Y] (hY : topologicalKrullDim Y ≤ 2) :
    f.centre ⊆ closedPoints Y := by
  intro y hy
  have hnot : y ∉ f.isoLocus := by
    simpa only [f.centre_def, Set.mem_compl_iff, SetLike.mem_coe] using hy
  -- The generic point and the codimension-one points lie in the iso locus.
  have hcodim0 : coheight y ≠ 0 := by
    intro h
    have he := Scheme.eq_genericPoint_of_isMax (coheight_eq_zero.mp h)
    obtain ⟨z, hz⟩ := (IsModification.dense_isoLocus f).nonempty
    exact hnot (he ▸ (genericPoint_specializes z).mem_open f.isoLocus.isOpen hz)
  have hcodim1 : coheight y ≠ 1 := fun h ↦ hnot (f.mem_isoLocus_of_coheight_eq_one h)
  have hy2 : 2 ≤ coheight y := by
    contrapose! hcodim1
    have h1 : coheight y ≤ 1 := Order.le_of_lt_add_one hcodim1
    exact le_antisymm h1 (Order.one_le_iff_ne_zero.mpr hcodim0)
  have hdim : ∀ z : Y, coheight z ≤ 2 := fun z ↦ by
    have h := (coheight_le_topologicalKrullDim z).trans hY
    rw [← WithBot.coe_ofNat, WithBot.coe_le_coe] at h
    exact_mod_cast h
  -- A proper specialization `z` of `y` would have codimension above two.
  refine mem_closedPoints_iff.mpr (closure_eq_iff_isClosed.mp
    (Set.Subset.antisymm (fun z hz ↦ Set.mem_singleton_iff.mpr ?_) subset_closure))
  have hzy : z ≤ y := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hz)
  by_contra hne
  have hlt := coheight_strictAnti (lt_of_le_not_ge hzy fun hyz ↦ hne
    ((Scheme.le_iff_specializes.mp hzy).antisymm (Scheme.le_iff_specializes.mp hyz)).eq.symm)
    ((hdim y).trans_lt (by decide : (2 : ℕ∞) < ⊤))
  exact absurd (hdim z) (not_le.mpr (hy2.trans_lt hlt))

/-- **The centre of a modification of a normal surface is finite.** On a normal Noetherian integral
scheme of dimension at most two, a modification with reduced source is an isomorphism away from
finitely many closed points. -/
theorem finite_centre [IsNoetherian Y] (hY : topologicalKrullDim Y ≤ 2) : f.centre.Finite := by
  -- As a subspace, the centre is Noetherian, quasi-sober and `T₁`, hence finite.
  have hcl := f.centre_subset_closedPoints hY
  have : QuasiSober f.centre := f.isClosed_centre.isClosedEmbedding_subtypeVal.quasiSober
  have : T1Space f.centre := by
    refine ⟨fun z ↦ ?_⟩
    have h := (hcl z.property).preimage (continuous_subtypeVal (p := (· ∈ f.centre)))
    rwa [← Set.image_singleton, Set.preimage_image_eq _ Subtype.val_injective] at h
  have : Finite f.centre := NoetherianSpace.finite_of_t1Space
  exact Set.toFinite _

end Normal

end AlgebraicGeometry.Scheme.Hom
