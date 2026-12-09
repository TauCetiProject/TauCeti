/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Fibers
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction
public import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
public import TauCeti.AlgebraicGeometry.Scheme.Regular.IsoLocus

import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-!
# Contracting a model over a discrete valuation ring

A contraction over a discrete valuation ring whose centre lies in the special fibre
carries the source model's chosen generic-fibre identification to the target.
If the target is locally of finite type over the base, it forms a model with that
identification. Properness passes to this model. If the source is regular, regularity
of the target needs to be checked only at the centre.

## References

* [The Stacks Project, Lemmas 54.16.4](https://stacks.math.columbia.edu/tag/0C2L) and
  [54.16.8](https://stacks.math.columbia.edu/tag/0C2M).
-/

public section

noncomputable section

open CategoryTheory Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.Model

universe u

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable {C Y : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
variable (M : Model R K C toK) (f : M.total ⟶ Y) (g : Y ⟶ Spec (.of R))

/-- A morphism over the base whose centre lies in the special fibre of the target
transports the model's chosen generic-fibre pullback square. -/
theorem isPullback_genericι_comp_of_centre_subset_specialFiber (w : f ≫ g = M.toBase)
    (hc : f.centre ⊆ g ⁻¹' {IsLocalRing.closedPoint R}) :
    IsPullback (M.genericι ≫ f) toK g (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  let ι := genericFiberι R K g
  have hpre : ι ⁻¹ᵁ f.isoLocus = ⊤ := by
    have hη : Disjoint (Set.range ι) f.centre := by
      rw [range_genericFiberι_of_isDiscreteValuationRing, Set.disjoint_left]
      exact fun _ hx h ↦ hx (hc h)
    refine top_unique fun x _ ↦ ?_
    apply ι.mem_preimage.mpr
    rw [← SetLike.mem_coe, ← f.compl_centre]
    exact fun h ↦ Set.disjoint_left.mp hη (Set.mem_range_self x) h
  have := ι.isIso_pullbackFst_of_preimage_eq_top f hpre f.isIso_morphismRestrict_isoLocus
  have hM : IsPullback M.genericι toK (f ≫ g)
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) := w.symm ▸ M.isPullback_genericι
  have hY := isPullback_genericFiber R K g
  -- The induced map of generic fibres is a base change of the isomorphism over the generic open.
  have h := hM.of_bot' hY
  -- So the lift into the generic fibre of `Y` is an isomorphism; `asIso` below uses this.
  have : IsIso (hY.lift (M.genericι ≫ f) toK (Category.assoc _ _ _ |>.trans hM.w)) := by
    rw [← h.flip.isoPullback_hom_fst]
    infer_instance
  exact hY.of_iso' (asIso (hY.lift (M.genericι ≫ f) toK _)) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

variable (w : f ≫ g = M.toBase)
variable (hc : f.centre ⊆ g ⁻¹' {IsLocalRing.closedPoint R})
variable [IsContraction f] [LocallyOfFiniteType g]

/-- A contraction with centre in the special fibre descends the given model to a locally
finite type target, with its original generic-fibre identification. -/
-- The total space and structure morphism are definitionally the given target and its map,
-- so that the underlying morphism of `contractionHom` is the given contraction.
@[expose] def ofContraction : Model R K C toK := by
  have : Flat (f ≫ g) := w.symm ▸ M.flat
  have : QuasiCompact (f ≫ g) := w.symm ▸ M.quasiCompact
  have : QuasiSeparated (f ≫ g) := w.symm ▸ M.quasiSeparated
  have : Flat g := f.flat_of_isSchemeTheoreticallyDominant_of_flat_comp g
  have : QuasiCompact g := QuasiCompact.of_comp_surjective f g
  have : QuasiSeparated g := QuasiSeparated.of_comp_surjective f g
  exact ofIsPullback g (M.isPullback_genericι_comp_of_centre_subset_specialFiber f g w hc)

/-- The target scheme is the total space of the contracted model. -/
@[simp]
theorem ofContraction_total : (M.ofContraction f g w hc).total = Y :=
  (rfl)

/-- The contracted model has the given target structure morphism. -/
@[simp]
theorem ofContraction_toBase : (M.ofContraction f g w hc).toBase = g :=
  (rfl)

/-- The generic-fibre inclusion into the contracted model is the original inclusion
followed by the contraction. -/
@[simp]
theorem genericι_ofContraction : (M.ofContraction f g w hc).genericι = M.genericι ≫ f := by
  simp only [ofContraction, genericι_ofIsPullback]
  -- The total space of `ofIsPullback` is `Y` by definition (`ofIsPullback_total` is `rfl`),
  -- so the transport is `eqToHom_refl`.
  exact (congrArg ((M.genericι ≫ f) ≫ ·) (eqToHom_refl Y rfl)).trans (Category.comp_id _)

/-- The contraction of total spaces defines a morphism of models. -/
def contractionHom : M ⟶ M.ofContraction f g w hc where
  hom := f
  overBase := w
  genericFiber := genericFiberMapOfHom_genericFiberIso_hom_left _ _
    (M.genericι_ofContraction f g w hc).symm

/-- The morphism of models induced by a contraction acts by the contraction on total spaces. -/
@[simp]
theorem contractionHom_hom : (M.contractionHom f g w hc).hom = f :=
  (rfl)

/-- A contraction of a proper model with centre in the special fibre is a proper model. -/
theorem isProper_ofContraction [M.IsProper] : (M.ofContraction f g w hc).IsProper := by
  have : AlgebraicGeometry.IsProper (f ≫ g) := w.symm ▸ ‹M.IsProper›
  have : IsSeparated g := .of_comp_surjective f g
  exact AlgebraicGeometry.IsProper.of_comp_surjective f g

/-- A contraction of a regular model with centre in the special fibre gives a regular
model if the target local rings at the centre are regular. -/
theorem isRegular_total_ofContraction [IsRegular M.total]
    (h : ∀ y ∈ f.centre, IsRegularLocalRing (Y.presheaf.stalk y)) :
    IsRegular (M.ofContraction f g w hc).total := by
  have := LocallyOfFiniteType.isLocallyNoetherian g
  exact f.isRegular_of_isRegularLocalRing_of_mem_centre h

end TauCeti.Model
