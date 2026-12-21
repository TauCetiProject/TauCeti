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
import TauCeti.AlgebraicGeometry.IdealSheaf.Noetherian
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.Sober

/-!
# Normalization of a strict normal crossings divisor

Let `C : X.SNCData` be a strict normal crossings datum on a scheme `X`, with branch scheme
`C.branches = ∐ i, (C.comp i).subscheme` and branch map `C.branchMap : C.branches ⟶ X`.

The finite unramified morphism `C.branchToDivisor : C.branches ⟶ C.divisor.subscheme`
identifies `C.branches` with the relative normalization of `C.divisor.subscheme` in its dense
non-crossing open locus `C.nonCrossingOpen` for transverse data, provided the inclusion of that
locus is quasi-compact.

Specifically:
* `ker_branchMap_eq_iInf` identifies the scheme-theoretic image of `C.branchMap` with the
  intersection of the components. For transverse data with regular ambient stalks along the
  divisor, `IsTransverse.ker_branchMap` identifies that image with `C.divisor`.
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
theorem mem_nonCrossingOpen_iff (y : C.divisor.subscheme) :
    y ∈ C.nonCrossingOpen ↔
      ∀ i j : C.ι, i ≠ j →
        ¬ (C.divisor.subschemeι y ∈ (C.comp i).support ∧
            C.divisor.subschemeι y ∈ (C.comp j).support) := by
  simp only [nonCrossingOpen, TopologicalSpace.Opens.mem_mk, Set.mem_compl_iff,
    Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff, not_exists]
  rfl

private noncomputable def nonCrossingAmbientOpen (i : C.ι) : X.Opens :=
  ⟨(⋃ (j : C.ι) (_ : j ≠ i), ((C.comp j).support : Set X))ᶜ,
    isOpen_compl_iff.mpr <| isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
      (C.comp j).support.isClosed⟩

private noncomputable abbrev nonCrossingCompOpen (i : C.ι) : C.divisor.subscheme.Opens :=
  C.divisor.subschemeι ⁻¹ᵁ C.nonCrossingAmbientOpen i

private lemma mem_nonCrossingCompOpen_iff (i : C.ι) (y : C.divisor.subscheme) :
    y ∈ C.nonCrossingCompOpen i ↔
      ∀ j : C.ι, j ≠ i → C.divisor.subschemeι y ∉ (C.comp j).support := by
  rw [nonCrossingCompOpen, Scheme.Hom.mem_preimage]
  simp [nonCrossingAmbientOpen]

private lemma nonCrossingCompOpen_le_nonCrossingOpen (i : C.ι) :
    C.nonCrossingCompOpen i ≤ C.nonCrossingOpen := fun y hy ↦ by
  classical
  rw [C.mem_nonCrossingOpen_iff]
  intro a b hab ⟨ha, hb⟩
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
  exact fun j hji hj ↦ (C.mem_nonCrossingOpen_iff y).mp hy i j hji.symm ⟨hi, hj⟩

private lemma comap_divisor_nonCrossingAmbientOpen (i : C.ι) :
    C.divisor.comap (C.nonCrossingAmbientOpen i).ι =
      (C.comp i).comap (C.nonCrossingAmbientOpen i).ι := by
  rw [SNCData.divisor_def, IdealSheafData.comap_prod, Finset.prod_eq_single i]
  · intro j _ hji
    rw [IdealSheafData.one_eq_top, ← IdealSheafData.support_eq_bot_iff,
      IdealSheafData.support_comap]
    ext z
    exact ⟨fun hz ↦ (z.property (Set.mem_iUnion₂.mpr ⟨j, hji, hz⟩)).elim, False.elim⟩
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma isIso_restrict_of_comap_eq {Y : Scheme.{u}} {I J : X.IdealSheafData}
    (f : Y ⟶ I.subscheme) (g : Y ⟶ X) [IsClosedImmersion g]
    (he : f ≫ I.subschemeι = g) (hker : g.ker = J) (U : X.Opens)
    (hU : I.comap U.ι = J.comap U.ι) :
    IsIso (f ∣_ I.subschemeι ⁻¹ᵁ U) := by
  have hc : IsClosedImmersion (f ≫ I.subschemeι) := by rw [he]; infer_instance
  refine IsClosedImmersion.isIso_of_ker_eq ((f ≫ I.subschemeι) ∣_ U)
    (I.subschemeι ∣_ U) _ (morphismRestrict_comp f I.subschemeι U).symm ?_
  rw [he, IdealSheafData.ker_eq_comap_of_isPullback _ (isPullback_morphismRestrict g U),
    IdealSheafData.ker_eq_comap_of_isPullback _ (isPullback_morphismRestrict I.subschemeι U),
    hker, IdealSheafData.ker_subschemeι, hU]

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
      rw [← Scheme.Hom.comp_apply, C.branchToDivisor_subschemeι,
        ← Scheme.Hom.comp_apply, C.sigmaι_branchMap]
      exact (C.comp j).range_subschemeι.le ⟨w, rfl⟩
    subst j
    exact ⟨w, rfl⟩
  exact isIso_restrict_of_comap_eq (ιi ≫ C.branchToDivisor) (C.comp i).subschemeι
    (by rw [Category.assoc, C.branchToDivisor_subschemeι, C.sigmaι_branchMap])
    (C.comp i).ker_subschemeι _ (C.comap_divisor_nonCrossingAmbientOpen i)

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
  let ιi : (C.comp i).subscheme ⟶ C.branches :=
    Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i
  refine (C.mem_nonCrossingOpen_iff _).mpr fun a b hab ⟨ha, hb⟩ ↦ ?_
  have hdim_η : ringKrullDim ((C.comp i).subscheme.presheaf.stalk η) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr hη_max]; rfl
  have hx_eq : C.divisor.subschemeι (C.branchToDivisor (ιi η)) = (C.comp i).subschemeι η := by
    rw [← Scheme.Hom.comp_apply, C.branchToDivisor_subschemeι,
      ← Scheme.Hom.comp_apply, C.sigmaι_branchMap]
  rw [hx_eq] at ha hb
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ (C.comp i).subschemeι η ∈ (C.comp j).support :=
    if h : a = i then ⟨b, h ▸ hab.symm, hb⟩ else ⟨a, h, ha⟩
  have hηi : (C.comp i).subschemeι η ∈ (C.comp i).support :=
    (C.comp i).range_subschemeι.le ⟨η, rfl⟩
  let x := (C.comp i).subschemeι η
  have hx : x ∈ (C.stratum {i, j}).support := by
    simp only [C.stratum_pair, IdealSheafData.support_sup]
    exact ⟨hηi, hj⟩
  have h1 := hC.ringKrullDim_stalk (Finset.singleton_nonempty i)
    (x := x) (by rwa [C.stratum_singleton])
  have h2 := hC.ringKrullDim_stalk (Finset.insert_nonempty i {j}) hx
  rw [C.stratum_singleton, Finset.card_singleton,
    ringKrullDim_eq_of_ringEquiv ((C.comp i).stalkQuotientStalkIdealEquiv η), hdim_η] at h1
  rw [h1, Finset.card_pair hji.symm] at h2
  have := hC.isRegularLocalRing_quotient (Finset.insert_nonempty i {j}) hx
  have hnn : 0 ≤ ringKrullDim (X.presheaf.stalk x ⧸ (C.stratum {i, j}).stalkIdeal x) :=
    ringKrullDim_nonneg_of_nontrivial
  have hle2 : (2 : WithBot ℕ∞) ≤
      ringKrullDim (X.presheaf.stalk x ⧸ (C.stratum {i, j}).stalkIdeal x) + 2 := by
    simpa [add_comm] using add_le_add_right hnn (2 : WithBot ℕ∞)
  exact (by decide : ¬ ((2 : WithBot ℕ∞) ≤ 1)) (hle2.trans (by simpa using h2.symm.le))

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

instance isOpenImmersion_nonCrossingToBranches : IsOpenImmersion C.nonCrossingToBranches := by
  unfold nonCrossingToBranches
  infer_instance

/-- `nonCrossingToBranches` is a section of `C.branchToDivisor` over `C.nonCrossingOpen`. -/
@[reassoc (attr := simp)] theorem nonCrossingToBranches_branchToDivisor :
    C.nonCrossingToBranches ≫ C.branchToDivisor = C.nonCrossingOpen.ι := by
  rw [nonCrossingToBranches, Category.assoc, ← morphismRestrict_ι,
    IsIso.inv_hom_id_assoc]

/-- **Normalization of a strict normal crossings divisor.** For a transverse datum with a
quasi-compact inclusion of its non-crossing locus, `C.branches` is canonically the relative
normalization of `C.divisor.subscheme` in that locus. -/
theorem IsTransverse.isIso_normalizationDesc_branchToDivisor {C : X.SNCData} (hC : C.IsTransverse)
    [QuasiCompact C.nonCrossingOpen.ι] :
    IsIso (C.nonCrossingOpen.ι.normalizationDesc C.nonCrossingToBranches C.branchToDivisor
      C.nonCrossingToBranches_branchToDivisor.symm) := by
  have := hC.isRegular_branches
  exact C.branchToDivisor.isIso_normalizationDesc_of_isIso_morphismRestrict
    C.nonCrossingOpen hC.dense_preimage_branchToDivisor_nonCrossingOpen

end AlgebraicGeometry.Scheme.SNCData
