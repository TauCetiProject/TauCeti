/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.GlobalSections

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Units
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis

/-!
# Units among the sections of the structure presheaf

Let `A` be a Huber ring and `A⁺` a subring of power-bounded elements that contains a ring of
definition. A section over an open `V` of `Spa(A,A⁺)` that comes from an element `a` of `A` is a
unit exactly when `a` vanishes at no point of `V`, that is, when `a` lies outside the support of
every point of `V`. This holds on each rational subset, by
`TauCeti.ValuationSpectrum.isUnit_toCompletionLoc_iff_forall_notMem_supp`, and units of
`presentationLimit` are detected on the rational subsets contained in `V`, by
`TauCeti.ValuationSpectrum.isUnit_presentationLimit_iff`. So the sheaf condition is not needed.

## Main results

* `TauCeti.ValuationSpectrum.isUnit_presentationLimit_iff_forall_notMem_supp` : the criterion for a
  section whose image in `A⟨T/s⟩` is that of `a`, for every presentation refining `V`.
* `TauCeti.ValuationSpectrum.isUnit_natCast_presentationLimit_iff` : the case of a natural number.
* `TauCeti.ValuationSpectrum.isUnit_toPresentationLimit_iff` : the case of the image of `a` under
  the canonical map `toPresentationLimit`, for complete Hausdorff `A`. For a Huber ring `A`, not
  necessarily complete, see `TauCeti.ValuationSpectrum.isUnit_toPresentationLimitTopHom_iff`.
-/

open CategoryTheory CategoryTheory.Limits _root_.TopologicalSpace

public section

universe v

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber TauCeti.Huber.PairOfDefinition

section

variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {P : PairOfDefinition A} {Aplus : Subring A} {V : Opens ↥(spa Aplus)}

/-- **A section given by an element `a` of `A` is a unit exactly when `a` vanishes at no point.**
Here `x` is a section over `V` whose image in `A⟨T/s⟩` is that of `a`, for every presentation
refining `V`, and the condition is that `a` lies outside the support of every point of `V`. The
subring `A⁺` consists of power-bounded elements and contains the ring of definition; no sheaf
condition is needed. For complete Hausdorff `A` the section `x` is the image of `a` under
`toPresentationLimit` (`isUnit_toPresentationLimit_iff`). -/
theorem isUnit_presentationLimit_iff_forall_notMem_supp (hP : P.ringOfDefinition ≤ Aplus)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (a : A) (x : presentationLimit (P := P) Aplus V)
    (hx : ∀ i, (presentationLimitπToPresentation (P := P) Aplus V i).hom.val x =
      i.pres.toCompletionLocTopHom.val a) :
    IsUnit x ↔ ∀ y ∈ V, a ∉ y.val.supp := by
  have key (i : PresentationIndex (P := P) Aplus V) :
      IsUnit ((presentationLimitπToPresentation (P := P) Aplus V i).hom.val x) ↔
        ∀ v ∈ rationalSubset Aplus i.pres.num i.pres.den, a ∉ supp v := by
    let _ := locUniformSpace P i.pres.num i.pres.den _ i.pres.hasDenominatorPower
    have _ := isUniformAddGroup_locUniformSpace P i.pres.num i.pres.den _ i.pres.hasDenominatorPower
    have _ := isTopologicalRing_locUniformSpace P i.pres.num i.pres.den _ i.pres.hasDenominatorPower
    rw [hx, Presentation.toCompletionLocTopHom_eq]
    -- the transport across `completionLocObj_obj` is an isomorphism of rings
    exact (isUnit_map_iff ((forget₂ _root_.TopCommRingCat CommRingCat).mapIso (eqToIso
      (completionLocObj_obj P i.pres.num i.pres.den _
        i.pres.hasDenominatorPower).symm)).commRingCatIsoToRingEquiv _).trans
      (isUnit_toCompletionLoc_iff_forall_notMem_supp P Aplus hP hAplus _ _ _
        i.pres.hasDenominatorPower a)
  rw [isUnit_presentationLimit_iff]
  refine ⟨fun h y hy ↦ ?_, fun h i ↦ (key i).mpr fun v hv ↦ ?_⟩
  · obtain ⟨q, hq, hyq, hqV⟩ := exists_presentation_mem_spaBasicOpen_le P hy
    exact (key ⟨q, hq, hqV⟩).mp (h _) y.val (mem_spaBasicOpen.mp hyq)
  · exact h ⟨v, rationalSubset_subset_spa _ _ _ hv⟩ (i.le_open (mem_spaBasicOpen.mpr hv))

/-- **A natural number is a unit in the sections over `V` exactly when it vanishes at no point of
`V`**, that is, when it lies outside the support of every point, if `A⁺` consists of power-bounded
elements and contains the ring of definition. -/
theorem isUnit_natCast_presentationLimit_iff (hP : P.ringOfDefinition ≤ Aplus)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (n : ℕ) :
    IsUnit (n : presentationLimit (P := P) Aplus V) ↔ ∀ x ∈ V, (n : A) ∉ x.val.supp :=
  isUnit_presentationLimit_iff_forall_notMem_supp hP hAplus n n fun i ↦
    (map_natCast (presentationLimitπToPresentation (P := P) Aplus V i).hom.val n).trans
      (map_natCast i.pres.toCompletionLocTopHom.val n).symm

/-- **The image of `a` in the sections over `V` is a unit exactly when `a` vanishes at no point of
`V`**, for a Huber ring `A`, not necessarily complete, and a subring `A⁺` of power-bounded elements
that contains the ring of definition. -/
theorem isUnit_toPresentationLimitTopHom_iff (hP : P.ringOfDefinition ≤ Aplus)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (a : A) :
    IsUnit ((toPresentationLimitTopHom (P := P) Aplus V).val a) ↔ ∀ y ∈ V, a ∉ y.val.supp :=
  -- a composite of morphisms of topological rings is evaluated one map at a time, by definition
  isUnit_presentationLimit_iff_forall_notMem_supp hP hAplus a _ fun i ↦
    congrArg (fun m ↦ m.val a) (toPresentationLimitTopHom_comp_πToPresentation Aplus V i)

end

section Complete

variable {A : Type v} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A] {P : PairOfDefinition A} {Aplus : Subring A}

/-- **The image of `a` in the sections over `V` is a unit exactly when `a` vanishes at no point of
`V`**, for a complete Hausdorff ring `A` and a subring `A⁺` of power-bounded elements that contains
the ring of definition. -/
theorem isUnit_toPresentationLimit_iff (hP : P.ringOfDefinition ≤ Aplus)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) {V : Opens ↥(spa Aplus)} (a : A) :
    IsUnit ((toPresentationLimit (P := P) Aplus V).hom.val
      ((eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm).val a)) ↔
        ∀ y ∈ V, a ∉ y.val.supp := by
  have h : eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫
      (toPresentationLimit (P := P) Aplus V).hom = toPresentationLimitTopHom Aplus V := by
    rw [toPresentationLimit_hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← isUnit_toPresentationLimitTopHom_iff hP hAplus, ← h]
  -- a composite of morphisms of topological rings is evaluated one map at a time, by definition
  rfl

end Complete

end TauCeti.ValuationSpectrum
