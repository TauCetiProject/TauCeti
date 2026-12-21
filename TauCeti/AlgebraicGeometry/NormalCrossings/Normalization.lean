/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.NormalCrossings.Branches
public import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.Topology.Sober
import TauCeti.Topology.Sets.Closeds

/-!
# Normalization of a strict normal crossings divisor

Let `C : X.SNCData` be a strict normal crossings datum on a scheme `X`, with branch scheme
`C.branches = ∐ i, (C.comp i).subscheme` and branch map `C.branchMap : C.branches ⟶ X`.

The finite unramified morphism `C.branchToDivisor : C.branches ⟶ C.divisor.subscheme`
identifies `C.branches` with the relative normalization of `C.divisor.subscheme` in its dense
non-crossing open locus `C.nonCrossingOpen` for transverse data.

* `nonCrossingOpen` is the open locus where at most one component passes through each point.
  `IsTransverse.dense_nonCrossingOpen` proves its density for transverse data.
* `nonCrossingToBranches` is the section of `C.branchToDivisor` over this open.
* `isIso_morphismRestrict_branchToDivisor_nonCrossingOpen`: `C.branchToDivisor` restricts to an
  isomorphism over `C.nonCrossingOpen`.
* `IsTransverse.isModification_branchToDivisor` and
  `IsTransverse.isIso_normalizationDesc_branchToDivisor`: `C.branchToDivisor` is a finite
  modification and satisfies the universal property of the relative normalization of
  `C.divisor.subscheme` in `C.nonCrossingOpen`.

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.4).
-/

public section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.SNCData

universe u

variable {X : Scheme.{u}} (C : X.SNCData)

/-- The open locus of `C.divisor.subscheme` where at most one component of `C` passes through a
point (the complement of all pairwise intersections of distinct components). -/
noncomputable def nonCrossingOpen : C.divisor.subscheme.Opens :=
  ⟨(⋃ (i : C.ι) (j : C.ι) (_ : i ≠ j),
      C.divisor.subschemeι ⁻¹' ((C.comp i).support ∩ (C.comp j).support : Set X))ᶜ,
    isOpen_compl_iff.mpr <| isClosed_iUnion_of_finite fun i ↦
      isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
        ((C.comp i).support.isClosed.inter (C.comp j).support.isClosed).preimage
          C.divisor.subschemeι.continuous⟩

/-- Membership characterization for `C.nonCrossingOpen`. -/
@[simp] theorem mem_nonCrossingOpen_iff (y : C.divisor.subscheme) :
    y ∈ C.nonCrossingOpen ↔
      ∀ i j : C.ι, i ≠ j → C.divisor.subschemeι y ∈ (C.comp i).support →
        C.divisor.subschemeι y ∉ (C.comp j).support := by
  simp only [nonCrossingOpen, TopologicalSpace.Opens.mem_mk, Set.mem_compl_iff,
    Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff, not_exists, SetLike.mem_coe, Ne, not_and]

private noncomputable def nonCrossingAmbientOpen (i : C.ι) : X.Opens :=
  ⟨(⋃ (j : C.ι) (_ : j ≠ i), ((C.comp j).support : Set X))ᶜ,
    isOpen_compl_iff.mpr <| isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
      (C.comp j).support.isClosed⟩

private lemma mem_nonCrossingAmbientOpen_iff (i : C.ι) (x : X) :
    x ∈ C.nonCrossingAmbientOpen i ↔ ∀ j : C.ι, j ≠ i → x ∉ (C.comp j).support := by
  simp [nonCrossingAmbientOpen]

private noncomputable abbrev nonCrossingCompOpen (i : C.ι) : C.divisor.subscheme.Opens :=
  C.divisor.subschemeι ⁻¹ᵁ C.nonCrossingAmbientOpen i

private lemma mem_nonCrossingCompOpen_iff (i : C.ι) (y : C.divisor.subscheme) :
    y ∈ C.nonCrossingCompOpen i ↔
      ∀ j : C.ι, j ≠ i → C.divisor.subschemeι y ∉ (C.comp j).support := by
  rw [nonCrossingCompOpen, Scheme.Hom.mem_preimage, C.mem_nonCrossingAmbientOpen_iff]

private lemma nonCrossingCompOpen_le_nonCrossingOpen (i : C.ι) :
    C.nonCrossingCompOpen i ≤ C.nonCrossingOpen := fun y hy ↦ by
  classical
  rw [C.mem_nonCrossingOpen_iff]
  intro a b hab ha hb
  have hy' : ∀ j : C.ι, j ≠ i → C.divisor.subschemeι y ∉ (C.comp j).support := by
    exact (C.mem_nonCrossingCompOpen_iff i y).mp hy
  exact if hai : a = i then hy' b (hai ▸ hab.symm) hb else hy' a hai ha

private lemma iSup_nonCrossingCompOpen_eq :
    ⨆ i : C.ι, C.nonCrossingCompOpen i = C.nonCrossingOpen := by
  refine le_antisymm (iSup_le C.nonCrossingCompOpen_le_nonCrossingOpen) fun y hy ↦ ?_
  have hmem : C.divisor.subschemeι y ∈ C.divisor.support :=
    C.divisor.range_subschemeι.le ⟨y, rfl⟩
  obtain ⟨i, hi⟩ := C.mem_support_divisor.mp hmem
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
  rw [C.mem_nonCrossingCompOpen_iff]
  exact fun j hji hj ↦ (C.mem_nonCrossingOpen_iff y).mp hy i j hji.symm hi hj

private lemma comap_divisor_nonCrossingAmbientOpen (i : C.ι) :
    C.divisor.comap (C.nonCrossingAmbientOpen i).ι =
      (C.comp i).comap (C.nonCrossingAmbientOpen i).ι := by
  rw [SNCData.divisor_def, IdealSheafData.comap_prod, Fintype.prod_eq_single i]
  intro j hji
  rw [IdealSheafData.one_eq_top, IdealSheafData.comap_eq_top_iff, eq_top_iff]
  intro z _
  rw [Scheme.Hom.mem_preimage, TopologicalSpace.Closeds.mem_compl]
  exact fun hz ↦ (C.mem_nonCrossingAmbientOpen_iff i z.val).mp z.property j hji
    (Scheme.Opens.ι_apply (C.nonCrossingAmbientOpen i) z ▸ hz)

private lemma isIso_morphismRestrict_branchToDivisor_nonCrossingCompOpen (i : C.ι) :
    IsIso (C.branchToDivisor ∣_ C.nonCrossingCompOpen i) := by
  let ιi := Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i
  refine C.branchToDivisor.isIso_morphismRestrict_of_isIso_comp ιi ?_ ?_
  · intro z hz
    obtain ⟨j, w, rfl⟩ := sigmaι_jointly_surjective (fun i : C.ι ↦ (C.comp i).subscheme) z
    rw [Scheme.Hom.mem_preimage, C.mem_nonCrossingCompOpen_iff] at hz
    have hji : j = i := by
      by_contra hne
      apply hz j hne
      rw [C.subschemeι_branchToDivisor_sigmaι_apply]
      exact (C.comp j).range_subschemeι.le ⟨w, rfl⟩
    subst j
    exact ⟨w, rfl⟩
  exact (ιi ≫ C.branchToDivisor).isIso_morphismRestrict_of_comap_eq
    (C.comp i).subschemeι C.divisor.subschemeι
    (by rw [Category.assoc, C.branchToDivisor_subschemeι, C.sigmaι_branchMap])
    _ (by simpa only [IdealSheafData.ker_subschemeι] using C.comap_divisor_nonCrossingAmbientOpen i)

/-- `C.branchToDivisor` is an isomorphism over `C.nonCrossingOpen`. -/
instance isIso_morphismRestrict_branchToDivisor_nonCrossingOpen :
    IsIso (C.branchToDivisor ∣_ C.nonCrossingOpen) := by
  rw [← C.iSup_nonCrossingCompOpen_eq]
  exact C.branchToDivisor.isIso_morphismRestrict_iSup _
    C.isIso_morphismRestrict_branchToDivisor_nonCrossingCompOpen

private lemma mem_nonCrossingOpen_of_isMax_comp {C : X.SNCData} (hC : C.IsTransverse)
    (i : C.ι) {η : (C.comp i).subscheme} (hη_max : IsMax η) :
    C.branchToDivisor (Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i η) ∈
      C.nonCrossingOpen := by
  classical
  refine (C.mem_nonCrossingOpen_iff _).mpr fun a b hab ha hb ↦ ?_
  have hdim_η : ringKrullDim ((C.comp i).subscheme.presheaf.stalk η) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr hη_max, WithBot.coe_zero]
  rw [C.subschemeι_branchToDivisor_sigmaι_apply] at ha hb
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ (C.comp i).subschemeι η ∈ (C.comp j).support :=
    if h : a = i then ⟨b, h ▸ hab.symm, hb⟩ else ⟨a, h, ha⟩
  have hηi : (C.comp i).subschemeι η ∈ (C.comp i).support :=
    (C.comp i).range_subschemeι.le ⟨η, rfl⟩
  let x := (C.comp i).subschemeι η
  have h1 := hC.ringKrullDim_stalk (Finset.singleton_nonempty i)
    (x := x) (by rwa [C.stratum_singleton])
  rw [C.stratum_singleton, Finset.card_singleton,
    ringKrullDim_eq_of_ringEquiv ((C.comp i).stalkQuotientStalkIdealEquiv η), hdim_η] at h1
  have hle := hC.two_le_ringKrullDim_stalk_of_mem_inf hji.symm ⟨hηi, hj⟩
  rw [h1] at hle
  norm_num at hle

/-- For a transverse datum, the preimage of `C.nonCrossingOpen` in
`C.branches` is dense. -/
theorem IsTransverse.dense_preimage_branchToDivisor_nonCrossingOpen {C : X.SNCData}
    (hC : C.IsTransverse) :
    Dense (C.branchToDivisor ⁻¹ᵁ C.nonCrossingOpen : Set C.branches) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨z, hzU⟩
  obtain ⟨i, w, rfl⟩ := sigmaι_jointly_surjective (fun i : C.ι ↦ (C.comp i).subscheme) z
  obtain ⟨η, -, hη_spec, hmax⟩ := isClosed_univ.exists_maximal_specializes (Set.mem_univ w)
  have hη_max : IsMax η := fun y hy ↦ by
    rw [Scheme.le_iff_specializes] at hy ⊢
    rw [hmax y (Set.mem_univ y) hy]
  let ιi : (C.comp i).subscheme ⟶ C.branches :=
    Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i
  exact ⟨ιi η, (hη_spec.map ιi.continuous).mem_open hU hzU,
    mem_nonCrossingOpen_of_isMax_comp hC i hη_max⟩

/-- For a transverse datum, `C.nonCrossingOpen` is dense in `C.divisor.subscheme`. -/
theorem IsTransverse.dense_nonCrossingOpen {C : X.SNCData} (hC : C.IsTransverse) :
    Dense (C.nonCrossingOpen : Set C.divisor.subscheme) := by
  have hd := hC.dense_preimage_branchToDivisor_nonCrossingOpen
  exact C.branchToDivisor.surjective.denseRange.dense_of_mapsTo
    C.branchToDivisor.continuous hd (fun _ h ↦ h)

/-- For a transverse datum, `C.branchToDivisor` is a modification. -/
theorem IsTransverse.isModification_branchToDivisor {C : X.SNCData} (hC : C.IsTransverse) :
    IsModification C.branchToDivisor where
  exists_isIso_morphismRestrict :=
    ⟨C.nonCrossingOpen, hC.dense_nonCrossingOpen,
      hC.dense_preimage_branchToDivisor_nonCrossingOpen, inferInstance⟩

/-- The canonical open immersion `C.nonCrossingOpen ⟶ C.branches` over `C.divisor.subscheme`. -/
noncomputable def nonCrossingToBranches : C.nonCrossingOpen.toScheme ⟶ C.branches :=
  inv (C.branchToDivisor ∣_ C.nonCrossingOpen) ≫ (C.branchToDivisor ⁻¹ᵁ C.nonCrossingOpen).ι

/-- The non-crossing lift is the inverse of the restricted branch map followed by inclusion. -/
theorem nonCrossingToBranches_def :
    C.nonCrossingToBranches =
      inv (C.branchToDivisor ∣_ C.nonCrossingOpen) ≫ (C.branchToDivisor ⁻¹ᵁ C.nonCrossingOpen).ι :=
  (rfl)

instance isOpenImmersion_nonCrossingToBranches : IsOpenImmersion C.nonCrossingToBranches := by
  rw [C.nonCrossingToBranches_def]
  infer_instance

/-- The image of the non-crossing lift is the preimage of the non-crossing open. -/
@[simp] theorem opensRange_nonCrossingToBranches :
    C.nonCrossingToBranches.opensRange = C.branchToDivisor ⁻¹ᵁ C.nonCrossingOpen := by
  apply TopologicalSpace.Opens.ext
  rw [Scheme.Hom.coe_opensRange, C.nonCrossingToBranches_def, ← Scheme.Hom.coe_opensRange,
    Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

/-- `nonCrossingToBranches` is a section of `C.branchToDivisor` over `C.nonCrossingOpen`. -/
@[reassoc (attr := simp)] theorem nonCrossingToBranches_branchToDivisor :
    C.nonCrossingToBranches ≫ C.branchToDivisor = C.nonCrossingOpen.ι := by
  rw [C.nonCrossingToBranches_def, Category.assoc, ← morphismRestrict_ι,
    IsIso.inv_hom_id_assoc]

/-- The non-crossing open of a transverse strict normal crossings divisor has quasi-compact
inclusion into the divisor. -/
theorem IsTransverse.quasiCompact_nonCrossingOpen_ι {C : X.SNCData} (hC : C.IsTransverse) :
    QuasiCompact C.nonCrossingOpen.ι := by
  -- Regularity makes the branch scheme locally Noetherian, so its open inclusion is quasi-compact.
  have := hC.isRegular_branches
  exact C.branchToDivisor.quasiCompact_ι_of_surjective_morphismRestrict C.nonCrossingOpen

/-- **Normalization of a strict normal crossings divisor.** For a transverse datum,
`C.branches` is canonically the relative normalization of `C.divisor.subscheme`
in the non-crossing locus. -/
theorem IsTransverse.isIso_normalizationDesc_branchToDivisor {C : X.SNCData} (hC : C.IsTransverse) :
    haveI := hC.quasiCompact_nonCrossingOpen_ι
    IsIso (C.nonCrossingOpen.ι.normalizationDesc C.nonCrossingToBranches C.branchToDivisor
      C.nonCrossingToBranches_branchToDivisor.symm) := by
  have := hC.isRegular_branches
  have := hC.quasiCompact_nonCrossingOpen_ι
  simpa only [C.nonCrossingToBranches_def] using
    C.branchToDivisor.isIso_normalizationDesc_of_isIso_morphismRestrict
      C.nonCrossingOpen hC.dense_preimage_branchToDivisor_nonCrossingOpen

end AlgebraicGeometry.Scheme.SNCData
