/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Directed
public import TauCeti.CategoryTheory.Thin
public import TauCeti.Topology.Sets.OpenCover
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Affine atlases of a scheme

Let `X` be a scheme. An *affine atlas* of `X` (`AlgebraicGeometry.Scheme.AffineAtlas`) is a
preordered family of affine opens `Uᵢ` of `X`, increasing with the index, which cover `X` and
such that every point of `Uᵢ ∩ Uⱼ` lies in some `Uₖ` with `k ≤ i` and `k ≤ j`. The charts need not
be all the affine opens of `X`: a chart can carry extra data, such as a presentation of its ring.
The spectra of the charts form a locally directed open cover of `X`, so `X` is their colimit
(`AlgebraicGeometry.Scheme.OpenCover.isColimitCoconeOfLocallyDirected`).

## Main definitions

* `AlgebraicGeometry.Scheme.AffineAtlas`: an affine atlas of a scheme.
* `Scheme.AffineAtlas.openCover`: the locally directed open cover by the spectra of the charts.
* `Scheme.AffineAtlas.colimitIso`: the isomorphism of the colimit of these spectra with `X`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

universe u

/-- An **affine atlas** of a scheme `X`: a preordered family of affine opens of `X`, the charts,
increasing with the index, which cover `X` and in which every point of the intersection of two
charts lies in a chart smaller than both. -/
structure AffineAtlas (X : Scheme.{u}) where
  /-- The type indexing the charts. -/
  Index : Type u
  /-- The preorder on the indices, for which the charts are increasing. -/
  [preorder : Preorder Index]
  /-- The open subset of a chart. -/
  chart : Index → X.Opens
  /-- The charts are affine. -/
  isAffineOpen_chart (i : Index) : IsAffineOpen (chart i)
  /-- The charts increase with the index. -/
  chart_mono {i j : Index} (h : i ≤ j) : chart i ≤ chart j
  /-- A point of two charts lies in a chart smaller than both. -/
  exists_le_of_mem {i j : Index} {x : X} (hi : x ∈ chart i) (hj : x ∈ chart j) :
    ∃ k, k ≤ i ∧ k ≤ j ∧ x ∈ chart k
  /-- The charts cover `X`. -/
  exists_mem (x : X) : ∃ i, x ∈ chart i

namespace AffineAtlas

attribute [instance] AffineAtlas.preorder

variable {X : Scheme.{u}} (𝒜 : X.AffineAtlas)

/-- The restriction of functions from a chart of an affine atlas to a smaller chart. The restriction
from a chart to itself is the identity, which `simp` proves without unfolding anything. -/
abbrev res {i j : 𝒜.Index} (h : i ≤ j) : Γ(X, 𝒜.chart j) ⟶ Γ(X, 𝒜.chart i) :=
  X.presheaf.map (homOfLE (𝒜.chart_mono h)).op

/-- The inclusion `Spec Γ(X, Uᵢ) ⟶ X` of a chart of an affine atlas. -/
abbrev fromSpec (i : 𝒜.Index) : Spec Γ(X, 𝒜.chart i) ⟶ X :=
  (𝒜.isAffineOpen_chart i).fromSpec

/-- The restrictions of functions between three charts compose. -/
@[reassoc (attr := simp ←)]
theorem res_trans {i j k : 𝒜.Index} (h : i ≤ j) (h' : j ≤ k) :
    𝒜.res (h.trans h') = 𝒜.res h' ≫ 𝒜.res h :=
  (X.presheaf.map_comp_map_eq _ _ _).symm

/-- The maps of spectra induced by the restrictions of functions between three charts compose. -/
@[reassoc (attr := simp ←)]
theorem specMap_res_trans {i j k : 𝒜.Index} (h : i ≤ j) (h' : j ≤ k) :
    Spec.map (𝒜.res (h.trans h')) = Spec.map (𝒜.res h) ≫ Spec.map (𝒜.res h') := by
  rw [res_trans, Spec.map_comp]

/-- The map of spectra induced by the restriction of functions to a smaller chart commutes with
the inclusions of the two charts in `X`. -/
@[reassoc (attr := simp)]
theorem specMap_res_fromSpec {i j : 𝒜.Index} (h : i ≤ j) :
    Spec.map (𝒜.res h) ≫ 𝒜.fromSpec j = 𝒜.fromSpec i :=
  (𝒜.isAffineOpen_chart j).map_fromSpec (𝒜.isAffineOpen_chart i) _

instance isOpenImmersion_specMap_res {i j : 𝒜.Index} (h : i ≤ j) :
    IsOpenImmersion (Spec.map (𝒜.res h)) :=
  (𝒜.isAffineOpen_chart j).isOpenImmersion_SpecMap_presheaf_map (𝒜.isAffineOpen_chart i) _

/-- The open cover of `X` by the spectra of the rings of functions on the charts of an affine
atlas, with the inclusions of the charts. -/
abbrev openCover : X.OpenCover :=
  (Scheme.AffineOpenCover.ofIsOpenCover 𝒜.chart (.of_forall_exists_mem 𝒜.exists_mem)
    𝒜.isAffineOpen_chart).openCover

/-- The cover by the spectra of the charts is indexed by the preorder of the atlas. -/
instance : Preorder 𝒜.openCover.I₀ := inferInstanceAs (Preorder 𝒜.Index)

/-- The open cover of an affine atlas is locally directed, with the maps of spectra induced by the
restrictions of functions as transition maps.

The proof that it is directed follows that for the cover of a morphism by affine pairs
(`Scheme.Hom.affinePairCover`, in `TauCeti/AlgebraicGeometry/Sites/SmallAffineZariski.lean`), whose
final pullback argument adapts Mathlib's `Scheme.Cover.LocallyDirected.ofIsBasisOpensRange`. -/
instance : 𝒜.openCover.LocallyDirected where
  trans hij := Spec.map (𝒜.res (leOfHom hij))
  -- The member `𝒜.openCover.X i` of the cover is by definition the spectrum of the chart.
  trans_id i := show Spec.map (𝒜.res (le_refl i)) = 𝟙 (Spec _) by simp
  trans_comp hij hjk := 𝒜.specMap_res_trans (leOfHom hij) (leOfHom hjk)
  w hij := 𝒜.specMap_res_fromSpec (leOfHom hij)
  directed {i j} x := by
    obtain ⟨hi, hj⟩ := (IsOpenImmersion.range_pullback_to_base_of_left (𝒜.openCover.f i)
      (𝒜.openCover.f j)).le ⟨x, rfl⟩
    obtain ⟨k, hki, hkj, hk⟩ := 𝒜.exists_le_of_mem
      ((𝒜.isAffineOpen_chart i).range_fromSpec.le hi)
      ((𝒜.isAffineOpen_chart j).range_fromSpec.le hj)
    rw [← (𝒜.isAffineOpen_chart k).opensRange_fromSpec] at hk
    obtain ⟨y, hy⟩ := hk
    refine ⟨k, homOfLE hki, homOfLE hkj, y, ?_⟩
    apply (pullback.fst (𝒜.openCover.f i) (𝒜.openCover.f j) ≫
      𝒜.openCover.f i).isOpenEmbedding.injective
    exact (Scheme.Hom.comp_apply _ _ y).symm.trans ((congrArg (fun g : Spec _ ⟶ X ↦ g y)
      ((pullback.lift_fst_assoc _ _ _ _).trans (𝒜.specMap_res_fromSpec hki))).trans hy)
  property_trans hij := 𝒜.isOpenImmersion_specMap_res (leOfHom hij)

/-- The transition maps of the cover by the spectra of the charts are the maps of spectra induced
by the restrictions of functions. -/
@[simp]
theorem openCover_trans {i j : 𝒜.Index} (h : i ≤ j) :
    𝒜.openCover.trans (homOfLE h) = Spec.map (𝒜.res h) := rfl

/-- The isomorphism with `X` of the colimit of the spectra of the charts of an affine atlas. -/
def colimitIso : colimit 𝒜.openCover.functorOfLocallyDirected ≅ X :=
  (colimit.isColimit _).coconePointUniqueUpToIso 𝒜.openCover.isColimitCoconeOfLocallyDirected

/-- The inclusion of the spectrum of a chart in the colimit of the spectra of the charts is its
inclusion in `X`. -/
@[reassoc (attr := simp)]
theorem ι_colimitIso_hom (i : 𝒜.Index) :
    colimit.ι 𝒜.openCover.functorOfLocallyDirected i ≫ 𝒜.colimitIso.hom = 𝒜.fromSpec i :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ 𝒜.openCover.isColimitCoconeOfLocallyDirected i

end AffineAtlas

end AlgebraicGeometry.Scheme
