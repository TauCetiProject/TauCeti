/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Fibers
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Modification.IsoLocus
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Lift
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Modifications of models

Let `R` be a discrete valuation ring with fraction field `K`, and let `C` be a scheme over `K`. A
morphism from a proper model of `C` to a separated one is a modification of total spaces
(`TauCeti.Model.isModification_hom`).

Conversely, a modification `g : Z ⟶ M.total` from a reduced scheme which is an isomorphism over
the generic fibre of `M` makes `Z` the total space of a model of `C`
(`TauCeti.Model.ofModification`). For a model of a curve with normal integral total space, every
modification from a reduced scheme is an isomorphism over the generic fibre: its centre has
codimension at least two, while the points of the generic fibre have codimension at most one
(`TauCeti.Model.range_genericι_subset_isoLocus`).

## Main definitions

* `TauCeti.Model.ofModification M g hg`: the model with total space `Z` given by a modification
  `g : Z ⟶ M.total` from a reduced scheme which is an isomorphism over the generic fibre, with the
  morphism of models `TauCeti.Model.ofModificationHom M g hg` to `M`.
* `TauCeti.Model.liftOfComp e f g hg`: a lift `g` of a morphism of models `f` along a morphism of
  models `e` which is a modification of total spaces, as a morphism of models.

## Main results

* `TauCeti.Model.isModification_hom`: a morphism from a proper model to a separated model is a
  modification of total spaces.
* `TauCeti.Model.exists_comp_hom_eq`: along such a morphism, every morphism from the spectrum of a
  valuation ring whose generic point lies in the generic fibre lifts.
* `TauCeti.Model.range_genericι_subset_isoLocus`: a modification of the normal total space of a
  model of a curve is an isomorphism over the generic fibre.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, Chapter 10
  (models of curves).
* The Stacks Project, Section 55.8, Models.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.Model

universe u

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}

/-- A morphism from a proper model to a model separated over the base is proper on total
spaces. -/
theorem isProper_hom {M N : Model R K C toK} [M.IsProper] [IsSeparated N.toBase] (f : M ⟶ N) :
    AlgebraicGeometry.IsProper f.hom := by
  have : AlgebraicGeometry.IsProper (f.hom ≫ N.toBase) := f.overBase.symm ▸ ‹M.IsProper›
  exact IsProper.of_comp f.hom N.toBase

/-- **Morphisms of models are modifications.** A morphism `f : M ⟶ N` from a proper model to a
model separated over the base is a modification of total spaces: it is an isomorphism over the
generic fibre of `N`, which is dense, as is its preimage, the generic fibre of `M`. -/
theorem isModification_hom {M N : Model R K C toK} [M.IsProper] [IsSeparated N.toBase]
    (f : M ⟶ N) : IsModification f.hom := by
  have := isProper_hom f
  have := M.isOpenImmersion_genericι
  have := N.isOpenImmersion_genericι
  let U := N.genericι.opensRange
  -- The preimage of the generic fibre of `N` is the generic fibre of `M`.
  have hpre : Set.range (f.hom ⁻¹ᵁ U).ι = Set.range M.genericι := by
    ext x
    simp only [U, Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage,
      Scheme.Hom.mem_opensRange, ← Set.mem_range, N.range_genericι_eq_preimage_genericPoint,
      M.range_genericι_eq_preimage_genericPoint, Set.mem_preimage, ← Scheme.Hom.comp_apply,
      f.overBase]
  -- Over it, `f` is the identity of `C`.
  let i := IsOpenImmersion.lift (f.hom ⁻¹ᵁ U).ι M.genericι hpre.ge
  have : IsIso i := (isIso_iff_isOpenImmersion_and_surjective i).mpr
    ⟨IsOpenImmersion.of_comp i (f.hom ⁻¹ᵁ U).ι, ⟨fun x ↦ by
      obtain ⟨c, hc⟩ := hpre.le (Set.mem_range_self x)
      exact ⟨c, (f.hom ⁻¹ᵁ U).ι.isOpenEmbedding.injective (by
        rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac, hc])⟩⟩⟩
  have hi : i ≫ f.hom ∣_ U = N.genericι.isoOpensRange.hom := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc,
      genericι_hom, Scheme.Hom.isoOpensRange_hom_ι]
  have : IsIso (f.hom ∣_ U) := by
    rw [(IsIso.eq_inv_comp i).mpr hi]; infer_instance
  refine ⟨⟨U, N.genericι.denseRange.mono (by simp [U]), ?_, ‹_›⟩⟩
  rw [← Scheme.Opens.range_ι, hpre]
  exact M.genericι.denseRange

/-- **Valuations lift along morphisms from proper models.** Let `f : M ⟶ N` be a morphism from
a proper model to a model separated over the base, and `s : Spec V ⟶ N.total` a morphism from the
spectrum of a valuation ring whose composite to `Spec R` is dominant, so that the generic point of
`Spec V` lies in the generic fibre of `N`. Then `s` lifts along `f`, by the valuative criterion of
properness: over the generic point, `f` is the identity of `C`. -/
theorem exists_comp_hom_eq {M N : Model R K C toK} [M.IsProper] [IsSeparated N.toBase]
    (f : M ⟶ N) {V : CommRingCat.{u}} [IsDomain V] [ValuationRing V] (s : Spec V ⟶ N.total)
    [IsDominant (s ≫ N.toBase)] : ∃ t : Spec V ⟶ M.total, t ≫ f.hom = s := by
  have := isProper_hom f
  have := N.isOpenImmersion_genericι
  let L := FractionRing V
  let j : Spec (.of L) ⟶ Spec V := Spec.map (CommRingCat.ofHom (algebraMap V L))
  have : IsDominant j := ⟨RingHom.denseRange_comap_of_injective _ (IsFractionRing.injective V L)⟩
  -- The point of `Spec L` maps to the generic point of `Spec R`, hence into the generic fibre.
  have hrange : Set.range (j ≫ s) ⊆ Set.range N.genericι := by
    rintro _ ⟨ξ, rfl⟩
    rw [N.range_genericι_eq_preimage_genericPoint, Set.mem_preimage, Set.mem_singleton_iff,
      ← Scheme.Hom.comp_apply, Category.assoc, Subsingleton.elim ξ (genericPoint _)]
    exact (j ≫ s ≫ N.toBase).genericPoint_eq_of_isDominant
  let g := IsOpenImmersion.lift N.genericι (j ≫ s) hrange
  have hsq : CommSq (g ≫ M.genericι) j f.hom s := ⟨by
    rw [Category.assoc, genericι_hom, IsOpenImmersion.lift_fac]⟩
  have hf : ValuativeCriterion f.hom :=
    (AlgebraicGeometry.IsProper.eq_valuativeCriterion ▸ ‹AlgebraicGeometry.IsProper f.hom›).1.1.1
  obtain ⟨l⟩ := hf { R := V, K := L, i₁ := g ≫ M.genericι, i₂ := s, commSq := hsq }
  exact ⟨l.default.l, l.default.fac_right⟩

/-- **Lifts along modifications are morphisms of models.** Let `e : W ⟶ M` be a morphism of models
which is a modification of total spaces, and `f : P ⟶ M` a morphism of models from a model with
integral total space. A morphism of total spaces `g : P.total ⟶ W.total` with `g ≫ e.hom = f.hom`
is a morphism of models. -/
def liftOfComp {M P W : Model R K C toK} [IsIntegral P.total] [IrreducibleSpace M.total]
    (e : W ⟶ M) [IsModification e.hom] (f : P ⟶ M) (g : P.total ⟶ W.total)
    (hg : g ≫ e.hom = f.hom) : P ⟶ W where
  hom := g
  overBase := by rw [← e.overBase, reassoc_of% hg, f.overBase]
  genericFiber := genericFiberMapOfHom_genericFiberIso_hom_left _ _ (by
    have := P.isOpenImmersion_genericι
    have := M.isOpenImmersion_genericι
    have := P.nonempty_generic
    have : IsIntegral C := isIntegral_of_isOpenImmersion P.genericι
    have : IsDominant ((P.genericι ≫ g) ≫ e.hom) := by
      rw [Category.assoc, hg, genericι_hom]
      infer_instance
    refine IsModification.hom_ext e.hom ?_
    rw [Category.assoc, hg, genericι_hom, genericι_hom])

/-- The morphism of total spaces underlying `TauCeti.Model.liftOfComp` is the given lift. -/
@[simp]
lemma liftOfComp_hom {M P W : Model R K C toK} [IsIntegral P.total] [IrreducibleSpace M.total]
    (e : W ⟶ M) [IsModification e.hom] (f : P ⟶ M) (g : P.total ⟶ W.total)
    (hg : g ≫ e.hom = f.hom) : (liftOfComp e f g hg).hom = g :=
  (rfl)

/-- **The generic fibre lies in the iso locus of a modification.** For a model `M` of a curve
whose total space is normal and integral, every modification `g : Z ⟶ M.total` with reduced
source is an isomorphism over the generic fibre: its centre has codimension at least two, while
the points of the generic fibre have codimension at most one. -/
theorem range_genericι_subset_isoLocus (M : Model R K C toK)
    [AlgebraicGeometry.RelativeDimensionLE 1 toK] [IsIntegral M.total] [IsNormalScheme M.total]
    {Z : Scheme.{u}} [IsReduced Z] (g : Z ⟶ M.total) [IsModification g] :
    Set.range M.genericι ⊆ g.isoLocus := by
  have := M.isOpenImmersion_genericι
  have := M.isNoetherian_total
  rintro _ ⟨c, rfl⟩
  refine g.mem_isoLocus_iff_notMem_centre.mpr fun hc ↦ ?_
  have h2 := g.two_le_coheight_of_mem_centre hc
  rw [coheight_eq_of_isOpenImmersion M.genericι] at h2
  have h1 := coheight_le_of_relativeDimensionLE_of_field (d := 1) toK c
  exact absurd (h2.trans h1) (by norm_num)

section OfModification

variable (M : Model R K C toK) {Z : Scheme.{u}} (g : Z ⟶ M.total)
  (hg : Set.range M.genericι ⊆ g.isoLocus)

/-- The generic fibre of `M`, lifted through a morphism `g` that is an isomorphism over it, is the
generic fibre of `Z` over the discrete valuation ring. -/
lemma isPullback_liftOfRangeSubsetIsoLocus_genericι :
    IsPullback (g.liftOfRangeSubsetIsoLocus M.genericι hg) toK (g ≫ M.toBase)
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  simpa using (g.isPullback_of_isIso_of_range_subset_isoLocus (e := 𝟙 C)
    (by simp) hg).paste_vert M.isPullback_genericι

variable [IsReduced Z] [IsModification g]

include hg in
/-- A modification `g : Z ⟶ M.total` from a reduced scheme which is an isomorphism over the
generic fibre of `M` makes `Z` flat over the discrete valuation ring: the lifted generic fibre is
a dense open of `Z`, hence schematically dense. -/
lemma flat_comp_toBase_of_range_genericι_subset_isoLocus : Flat (g ≫ M.toBase) := by
  have := M.isOpenImmersion_genericι
  have : Flat (g.liftOfRangeSubsetIsoLocus M.genericι hg ≫ g ≫ M.toBase) := by
    rw [Scheme.Hom.liftOfRangeSubsetIsoLocus_comp_assoc]; infer_instance
  -- The lifted generic fibre is the preimage of the generic fibre of `M`, which is dense, as `g`
  -- is a modification; so it is schematically dense in the reduced scheme `Z`.
  have : IsDominant (g.liftOfRangeSubsetIsoLocus M.genericι hg) := by
    refine ⟨((IsModification.dense_preimage (f := g) inferInstance
      (V := M.genericι.opensRange) M.genericι.denseRange).mono ?_)⟩
    intro z hz
    obtain ⟨c, hc⟩ := Scheme.Hom.mem_opensRange.mp (g.mem_preimage.mp hz)
    exact ⟨c, g.liftOfRangeSubsetIsoLocus_apply_eq hg hc.symm⟩
  have : IsSchemeTheoreticallyDominant (g.liftOfRangeSubsetIsoLocus M.genericι hg) :=
    .of_isDominant _
  exact Scheme.Hom.flat_of_isSchemeTheoreticallyDominant_of_flat_comp
    (g.liftOfRangeSubsetIsoLocus M.genericι hg) _

/-- **A modification of a model which is an isomorphism over the generic fibre is a model.** For
a modification `g : Z ⟶ M.total` from a reduced scheme which is an isomorphism over the generic
fibre of `M`, the scheme `Z` over the discrete valuation ring is a model of `C`, with generic
fibre lifted from that of `M`. -/
-- The body is exposed so that the total space is `Z` by definition.
@[expose] def ofModification : Model R K C toK :=
  have := M.flat_comp_toBase_of_range_genericι_subset_isoLocus g hg
  have := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  ofIsPullback (g ≫ M.toBase) (M.isPullback_liftOfRangeSubsetIsoLocus_genericι g hg)

/-- The total space of `M.ofModification g hg` is the source of `g`. -/
@[simp]
lemma ofModification_total : (M.ofModification g hg).total = Z :=
  (rfl)

/-- The structure morphism of `M.ofModification g hg` is `g` followed by that of `M`. -/
@[simp]
lemma ofModification_toBase : (M.ofModification g hg).toBase = g ≫ M.toBase :=
  (rfl)

/-- The generic fibre of `M.ofModification g hg` is that of `M`, lifted through `g`. -/
@[simp]
lemma genericι_ofModification :
    (M.ofModification g hg).genericι = g.liftOfRangeSubsetIsoLocus M.genericι hg := by
  have := M.flat_comp_toBase_of_range_genericι_subset_isoLocus g hg
  have := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  exact (genericι_ofIsPullback (g ≫ M.toBase)
    (M.isPullback_liftOfRangeSubsetIsoLocus_genericι g hg)).trans (Category.comp_id _)

/-- The morphism of models from `M.ofModification g hg` to `M` given by `g`. -/
def ofModificationHom : M.ofModification g hg ⟶ M where
  hom := g
  overBase := (rfl)
  genericFiber := genericFiberMapOfHom_genericFiberIso_hom_left _ _ (by
    rw [genericι_ofModification]
    exact g.liftOfRangeSubsetIsoLocus_comp _ _)

/-- The morphism of models `M.ofModificationHom g hg` is `g` on total spaces. -/
@[simp]
lemma ofModificationHom_hom : (M.ofModificationHom g hg).hom = g :=
  (rfl)

/-- A modification of a proper model is a proper model. -/
instance isProper_ofModification [M.IsProper] : (M.ofModification g hg).IsProper := by
  have : AlgebraicGeometry.IsProper M.toBase := ‹M.IsProper›
  -- The structure morphism is `g ≫ M.toBase` by definition; rewriting with
  -- `ofModification_toBase` instead leaves a composite typed through the total space of
  -- `M.ofModification g hg`, on which instance search does not see `IsProper g`.
  change AlgebraicGeometry.IsProper (g ≫ M.toBase)
  infer_instance

end OfModification

end TauCeti.Model
