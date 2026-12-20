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
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Noetherian
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits
import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.Topology.Sober

/-!
# Normalization of a strict normal crossings divisor

Let `C : X.SNCData` be a strict normal crossings datum on a scheme `X`, with branch scheme
`C.branches = ∐ i, (C.comp i).subscheme` and branch map `C.branchMap : C.branches ⟶ X`.

This file proves that `C.branchMap` factors through a finite unramified morphism
`C.branchToDivisor : C.branches ⟶ C.divisor.subscheme` which, for a transverse datum on a
locally Noetherian scheme, identifies `C.branches` with the relative normalization of
`C.divisor.subscheme` in its dense non-crossing open locus `C.nonCrossingOpen`.

Specifically:
* `ker_branchMap_eq_iInf` and `IsTransverse.ker_branchMap`: on a regular scheme, the
  scheme-theoretic image of `C.branchMap` is `C.divisor`.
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

/-- The divisor ideal sheaf is contained in each component ideal sheaf. -/
theorem divisor_le_comp (i : C.ι) : C.divisor ≤ C.comp i := by
  classical
  rw [SNCData.divisor_def, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact mul_le_of_le_one_left bot_le le_top

/-- The kernel of `C.branchMap` is the intersection of the component ideal sheaves. -/
theorem ker_branchMap_eq_iInf : C.branchMap.ker = ⨅ i : C.ι, C.comp i := by
  have hb : C.branchMap = Sigma.desc fun i : C.ι ↦ (C.comp i).subschemeι :=
    Sigma.hom_ext _ _ fun i ↦ by simp
  have : QuasiCompact (Sigma.desc fun i : C.ι ↦ (C.comp i).subschemeι) := by
    rw [← hb]; infer_instance
  rw [hb, Scheme.Hom.ker_sigmaDesc]
  exact iInf_congr fun i ↦ IdealSheafData.ker_subschemeι (C.comp i)

/-- The finite unramified morphism from the branch scheme `C.branches` to the closed subscheme
cut out by `C.divisor`. -/
noncomputable def branchToDivisor : C.branches ⟶ C.divisor.subscheme :=
  IsClosedImmersion.lift C.divisor.subschemeι C.branchMap <| by
    rw [IdealSheafData.ker_subschemeι, C.ker_branchMap_eq_iInf]
    exact le_iInf (divisor_le_comp C)

/-- `branchToDivisor` lies over `C.branchMap`. -/
@[reassoc (attr := simp)] theorem branchToDivisor_subschemeι :
    C.branchToDivisor ≫ C.divisor.subschemeι = C.branchMap :=
  IsClosedImmersion.lift_fac _ _ _

/-- On each summand `i`, `branchToDivisor` is the canonical inclusion into `C.divisor`. -/
@[reassoc (attr := simp)] theorem sigmaι_branchToDivisor (i : C.ι) :
    Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i ≫ C.branchToDivisor =
      IdealSheafData.inclusion (divisor_le_comp C i) := by
  rw [← cancel_mono C.divisor.subschemeι, Category.assoc, C.branchToDivisor_subschemeι,
    C.sigmaι_branchMap, IdealSheafData.inclusion_subschemeι]

/-- `C.branchToDivisor` is finite. -/
instance isFinite_branchToDivisor : IsFinite C.branchToDivisor :=
  have : IsFinite (C.branchToDivisor ≫ C.divisor.subschemeι) := by
    rw [C.branchToDivisor_subschemeι]; infer_instance
  IsFinite.of_comp _ C.divisor.subschemeι

/-- `C.branchToDivisor` is formally unramified. -/
instance formallyUnramified_branchToDivisor : FormallyUnramified C.branchToDivisor :=
  have : FormallyUnramified (C.branchToDivisor ≫ C.divisor.subschemeι) := by
    rw [C.branchToDivisor_subschemeι]; infer_instance
  FormallyUnramified.of_comp _ C.divisor.subschemeι

/-- `C.branchToDivisor` is unramified. -/
instance unramified_branchToDivisor : Unramified C.branchToDivisor where

/-- `C.branchToDivisor` is surjective on underlying topological spaces. -/
instance surjective_branchToDivisor : Surjective C.branchToDivisor := ⟨fun y ↦ by
  have hy : C.divisor.subschemeι y ∈ C.divisor.support :=
    C.divisor.range_subschemeι.le ⟨y, rfl⟩
  obtain ⟨i, hi⟩ := C.mem_support_divisor.mp hy
  obtain ⟨z, hz⟩ : C.divisor.subschemeι y ∈ Set.range (C.comp i).subschemeι := by
    rwa [IdealSheafData.range_subschemeι]
  refine ⟨Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i z,
    C.divisor.subschemeι.isClosedEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, C.branchToDivisor_subschemeι,
    ← Scheme.Hom.comp_apply, C.sigmaι_branchMap, hz]⟩

private lemma iInf_span_singleton_eq_prod {R : Type*} [CommRing R] {α : Type*}
    (s : Finset α) (f : α → R)
    (hprime : ∀ i ∈ s, (Ideal.span {f i}).IsPrime)
    (hndvd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ∉ Ideal.span {f j}) :
    (⨅ i ∈ s, Ideal.span {f i}) = ∏ i ∈ s, Ideal.span {f i} := by
  classical
  induction s using Finset.induction with
  | empty => simp [Ideal.one_eq_top]
  | insert a t hat ih =>
    have iht := ih (fun i hi ↦ hprime i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj ↦ hndvd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    rw [Finset.iInf_insert, Finset.prod_insert hat, iht]
    refine le_antisymm ?_ (le_inf Ideal.mul_le_left Ideal.mul_le_right)
    intro x ⟨hxa, hxt⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hxa
    have hy : y ∈ ∏ i ∈ t, Ideal.span {f i} := by
      rw [← iht]
      refine Ideal.mem_iInf.mpr fun i ↦ Ideal.mem_iInf.mpr fun hi ↦ ?_
      have hx : f a * y ∈ Ideal.span {f i} := by
        rw [← iht] at hxt
        exact Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hxt i) hi
      exact ((hprime i (Finset.mem_insert_of_mem hi)).mem_or_mem hx).resolve_left
        (hndvd a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ hat (h ▸ hi)))
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hy

private lemma notMem_span_singleton_of_linearIndependent_toCotangent
    {R : Type*} [CommRing R] [IsLocalRing R] {α : Type*}
    (f : α → IsLocalRing.maximalIdeal R)
    (hli : LinearIndependent (IsLocalRing.ResidueField R) fun i ↦
      (IsLocalRing.maximalIdeal R).toCotangent (f i))
    {i j : α} (hij : i ≠ j) :
    (f i : R) ∉ Ideal.span {(f j : R)} := by
  intro hmem
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  have hcot : (IsLocalRing.maximalIdeal R).toCotangent (f i) =
      IsLocalRing.residue R r • (IsLocalRing.maximalIdeal R).toCotangent (f j) := by
    have hsub : f i = r • f j := Subtype.ext (by simp [hr, mul_comm])
    rw [hsub, map_smul]; rfl
  exact hij (hli.eq_of_smul_apply_eq_smul_apply 1 (IsLocalRing.residue R r) i j one_ne_zero
    (by simpa using hcot))

/-- For a transverse datum on a regular scheme, the intersection of the components equals the
divisor product. -/
theorem IsTransverse.iInf_comp_eq_divisor {C : X.SNCData} (hC : C.IsTransverse)
    [TauCeti.AlgebraicGeometry.IsRegular X] : (⨅ i : C.ι, C.comp i) = C.divisor := by
  classical
  refine le_antisymm ?_ (le_iInf (divisor_le_comp C))
  rw [IdealSheafData.le_iff_forall_stalkIdeal_le]
  intro x
  have hle : (⨅ i : C.ι, C.comp i).stalkIdeal x ≤ ⨅ i : C.ι, (C.comp i).stalkIdeal x :=
    le_iInf fun i ↦ IdealSheafData.stalkIdeal_mono (iInf_le _ i) x
  obtain ⟨f, hf, hli, hdiv⟩ := hC.exists_stalkIdeal_eq_span x
  refine hle.trans ?_
  rw [hdiv, ← Ideal.prod_span_singleton]
  have heq : (⨅ i : C.ι, (C.comp i).stalkIdeal x) =
      ⨅ i : {i : C.ι // x ∈ (C.comp i).support}, Ideal.span {(f i : X.presheaf.stalk x)} := by
    refine le_antisymm (le_iInf fun i ↦ by rw [← hf i]; exact iInf_le _ i.val)
      (le_iInf fun i ↦ ?_)
    by_cases hi : x ∈ (C.comp i).support
    · exact iInf_le_of_le ⟨i, hi⟩ (hf ⟨i, hi⟩).ge
    · rw [(C.comp i).stalkIdeal_eq_top_of_notMem_support hi]; exact le_top
  rw [heq, show (⨅ i : {i // x ∈ (C.comp i).support}, Ideal.span {(f i : X.presheaf.stalk x)}) =
      ⨅ i ∈ (Finset.univ : Finset {i // x ∈ (C.comp i).support}),
        Ideal.span {(f i : X.presheaf.stalk x)} by simp]
  refine (iInf_span_singleton_eq_prod Finset.univ (fun i ↦ (f i : X.presheaf.stalk x)) ?_
    fun _ _ _ _ hij ↦ notMem_span_singleton_of_linearIndependent_toCotangent f hli hij).le
  intro i _
  have hreg := hC.isRegularLocalRing_quotient (J := {i.val}) (Finset.singleton_nonempty i.val)
    (by simpa [C.support_stratum] using i.property)
  rw [C.stratum_singleton, hf i] at hreg
  exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

/-- For a transverse datum on a regular scheme, the scheme-theoretic image of `C.branchMap` is
`C.divisor`. -/
theorem IsTransverse.ker_branchMap {C : X.SNCData} (hC : C.IsTransverse)
    [TauCeti.AlgebraicGeometry.IsRegular X] : C.branchMap.ker = C.divisor :=
  C.ker_branchMap_eq_iInf.trans hC.iInf_comp_eq_divisor

/-- For a transverse datum on a regular scheme, `C.branchToDivisor` is scheme-theoretically
dominant. -/
theorem IsTransverse.isSchemeTheoreticallyDominant_branchToDivisor {C : X.SNCData}
    (hC : C.IsTransverse) [TauCeti.AlgebraicGeometry.IsRegular X] :
    IsSchemeTheoreticallyDominant C.branchToDivisor := by
  refine ⟨le_antisymm ?_ bot_le⟩
  rw [← Scheme.Hom.comap_ker_comp_of_isClosedImmersion C.branchToDivisor C.divisor.subschemeι,
    C.branchToDivisor_subschemeι, hC.ker_branchMap, ← IdealSheafData.le_map_iff_comap_le,
    IdealSheafData.map_bot, C.divisor.ker_subschemeι]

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
  change y ∈ (⋃ (i : C.ι) (j : C.ι) (_ : i ≠ j),
    C.divisor.subschemeι ⁻¹' ((C.comp i).support ∩ (C.comp j).support : Set X))ᶜ ↔ _
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff, not_exists]
  rfl

private noncomputable def nonCrossingAmbientOpen (i : C.ι) : X.Opens :=
  ⟨(⋃ (j : C.ι) (_ : j ≠ i), ((C.comp j).support : Set X))ᶜ,
    isOpen_compl_iff.mpr <| isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
      (C.comp j).support.isClosed⟩

private noncomputable abbrev nonCrossingCompOpen (i : C.ι) : C.divisor.subscheme.Opens :=
  C.divisor.subschemeι ⁻¹ᵁ C.nonCrossingAmbientOpen i

private lemma nonCrossingCompOpen_le_nonCrossingOpen (i : C.ι) :
    C.nonCrossingCompOpen i ≤ C.nonCrossingOpen := fun y hy ↦ by
  classical
  rw [C.mem_nonCrossingOpen_iff]
  intro a b hab ⟨ha, hb⟩
  have hy' : ∀ j : C.ι, j ≠ i → C.divisor.subschemeι y ∉ (C.comp j).support := by
    simpa [nonCrossingCompOpen, nonCrossingAmbientOpen] using hy
  exact if hai : a = i then hy' b (hai ▸ hab.symm) hb else hy' a hai ha

private lemma iSup_nonCrossingCompOpen_eq :
    ⨆ i : C.ι, C.nonCrossingCompOpen i = C.nonCrossingOpen := by
  refine le_antisymm (iSup_le C.nonCrossingCompOpen_le_nonCrossingOpen) fun y hy ↦ ?_
  have hmem : C.divisor.subschemeι y ∈ C.divisor.support :=
    C.divisor.range_subschemeι.le ⟨y, rfl⟩
  obtain ⟨i, hi⟩ := C.mem_support_divisor.mp hmem
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
  change C.divisor.subschemeι y ∉ ⋃ (j : C.ι) (_ : j ≠ i), ((C.comp j).support : Set X)
  simp only [Set.mem_iUnion, not_exists]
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

private lemma preimage_branchToDivisor_nonCrossingCompOpen (i : C.ι) :
    C.branchToDivisor ⁻¹ᵁ C.nonCrossingCompOpen i =
      Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i ''ᵁ
        ((C.comp i).subschemeι ⁻¹ᵁ C.nonCrossingAmbientOpen i) := by
  ext z; constructor
  · intro hz
    obtain ⟨j, w, rfl⟩ := sigmaι_jointly_surjective (fun i : C.ι ↦ (C.comp i).subscheme) z
    have hmem : (C.comp j).subschemeι w ∈ (C.comp j).support :=
      (C.comp j).range_subschemeι.le ⟨w, rfl⟩
    have hji : j = i := by
      by_contra hne
      exact hz (Set.mem_iUnion₂.mpr ⟨j, hne, by
        rwa [← Scheme.Hom.comp_apply, C.branchToDivisor_subschemeι,
          ← Scheme.Hom.comp_apply, C.sigmaι_branchMap]⟩)
    subst hji
    refine ⟨w, ?_, rfl⟩
    change C.divisor.subschemeι
      (C.branchToDivisor (Sigma.ι (fun k : C.ι ↦ (C.comp k).subscheme) j w)) ∈
      C.nonCrossingAmbientOpen j at hz
    rwa [← Scheme.Hom.comp_apply, C.branchToDivisor_subschemeι,
      ← Scheme.Hom.comp_apply, C.sigmaι_branchMap] at hz
  · rintro ⟨w, hw, rfl⟩
    change C.divisor.subschemeι
      (C.branchToDivisor (Sigma.ι (fun k : C.ι ↦ (C.comp k).subscheme) i w)) ∈
      C.nonCrossingAmbientOpen i
    rwa [← Scheme.Hom.comp_apply, C.branchToDivisor_subschemeι,
      ← Scheme.Hom.comp_apply, C.sigmaι_branchMap]

private lemma isIso_morphismRestrict_branchToDivisor_nonCrossingCompOpen (i : C.ι) :
    IsIso (C.branchToDivisor ∣_ C.nonCrossingCompOpen i) := by
  let Wi := C.nonCrossingAmbientOpen i
  let ιcomp : (C.comp i).subscheme ⟶ C.branches :=
    Sigma.ι (fun j : C.ι ↦ (C.comp j).subscheme) i
  have hrange := C.preimage_branchToDivisor_nonCrossingCompOpen i
  let ιi : ((C.comp i).subschemeι ⁻¹ᵁ Wi).toScheme ⟶
      (C.branchToDivisor ⁻¹ᵁ C.nonCrossingCompOpen i).toScheme :=
    (ιcomp.isoImage ((C.comp i).subschemeι ⁻¹ᵁ Wi) ≪≫ C.branches.isoOfEq hrange.symm).hom
  have hιi : ιi ≫ (C.branchToDivisor ⁻¹ᵁ C.nonCrossingCompOpen i).ι =
      ((C.comp i).subschemeι ⁻¹ᵁ Wi).ι ≫ ιcomp := by
    simp [ιi]
  let e1 := ((C.comp i).isPullback_comap_subschemeι Wi.ι).isoIsPullback _ _
    (isPullback_morphismRestrict (C.comp i).subschemeι Wi)
  let e2 := eqToIso (congrArg IdealSheafData.subscheme
    (C.comap_divisor_nonCrossingAmbientOpen i).symm)
  let e3 := (C.divisor.isPullback_comap_subschemeι Wi.ι).isoIsPullback _ _
    (isPullback_morphismRestrict C.divisor.subschemeι Wi)
  have hcomp_eq : ιi ≫ (C.branchToDivisor ∣_ C.nonCrossingCompOpen i) =
      (e1.symm ≪≫ e2 ≪≫ e3).hom := by
    rw [← cancel_mono ((C.nonCrossingCompOpen i).ι ≫ C.divisor.subschemeι)]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← Category.assoc (C.branchToDivisor ∣_ _), morphismRestrict_ι,
      Category.assoc, C.branchToDivisor_subschemeι, ← Category.assoc ιi, hιi,
      Category.assoc, C.sigmaι_branchMap,
      ← morphismRestrict_ι C.divisor.subschemeι Wi,
      ← Category.assoc e3.hom, IsPullback.isoIsPullback_hom_fst,
      ← Category.assoc e2.hom, show e2.hom = _ from eqToIso.hom _,
      IdealSheafData.eqToHom_subschemeι (C.comap_divisor_nonCrossingAmbientOpen i).symm,
      ← Category.assoc e1.inv, IsPullback.isoIsPullback_inv_fst,
      morphismRestrict_ι]
  have : IsIso (ιi ≫ (C.branchToDivisor ∣_ C.nonCrossingCompOpen i)) := by
    rw [hcomp_eq]; infer_instance
  exact IsIso.of_isIso_comp_left ιi _

/-- `C.branchToDivisor` is an isomorphism over `C.nonCrossingOpen`. -/
instance isIso_morphismRestrict_branchToDivisor_nonCrossingOpen :
    IsIso (C.branchToDivisor ∣_ C.nonCrossingOpen) := by
  rw [← C.iSup_nonCrossingCompOpen_eq]
  exact C.branchToDivisor.isIso_morphismRestrict_iSup _
    C.isIso_morphismRestrict_branchToDivisor_nonCrossingCompOpen

/-- The branch scheme of a transverse datum on a locally Noetherian scheme is regular. -/
theorem IsTransverse.isRegular_branches {C : X.SNCData} (hC : C.IsTransverse)
    [IsLocallyNoetherian X] : TauCeti.AlgebraicGeometry.IsRegular C.branches :=
  have : IsLocallyNoetherian C.branches := LocallyOfFiniteType.isLocallyNoetherian C.branchMap
  (isRegular_iff_openCover (sigmaOpenCover (fun i : C.ι ↦ (C.comp i).subscheme))).mpr
    hC.isRegular_comp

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
  obtain ⟨y, hy⟩ : (C.comp i).subschemeι η ∈ Set.range (C.stratum {i, j}).subschemeι := by
    rw [IdealSheafData.range_subschemeι]; simp [hηi, hj]
  let e := eqToIso (congrArg IdealSheafData.subscheme (C.stratum_singleton i).symm)
  have h1 := ((SNCData.isTransverse_iff C).mp hC {i} (Finset.singleton_nonempty i)).2 (e.hom η)
  have h2 := ((SNCData.isTransverse_iff C).mp hC {i, j} (by simp)).2 y
  rw [hy, Finset.card_pair hji.symm] at h2
  have he_map : (C.stratum {i}).subschemeι (e.hom η) = (C.comp i).subschemeι η := by
    rw [← Scheme.Hom.comp_apply, show e.hom = _ from eqToIso.hom _,
      IdealSheafData.eqToHom_subschemeι (C.stratum_singleton i).symm]
  have hstalk : ringKrullDim ((C.stratum {i}).subscheme.presheaf.stalk (e.hom η)) =
      ringKrullDim ((C.comp i).subscheme.presheaf.stalk η) :=
    ringKrullDim_eq_of_ringEquiv (asIso (e.hom.stalkMap η)).commRingCatIsoToRingEquiv
  have hcard1 : ringKrullDim (X.presheaf.stalk ((C.comp i).subschemeι η)) =
      ringKrullDim ((C.comp i).subscheme.presheaf.stalk η) + 1 := by
    rw [← he_map, h1, hstalk, Finset.card_singleton]; rfl
  rw [hcard1, hdim_η] at h2
  have hnn : 0 ≤ ringKrullDim ((C.stratum {i, j}).subscheme.presheaf.stalk y) :=
    ringKrullDim_nonneg_of_nontrivial
  have hle2 : (2 : WithBot ℕ∞) ≤
      ringKrullDim ((C.stratum {i, j}).subscheme.presheaf.stalk y) + 2 := by
    simpa [add_comm] using add_le_add_right hnn (2 : WithBot ℕ∞)
  exact (by decide : ¬ ((2 : WithBot ℕ∞) ≤ 1)) (hle2.trans (by simpa using h2.symm.le))

/-- For a transverse datum on a locally Noetherian scheme, the preimage of `C.nonCrossingOpen` in
`C.branches` is dense. -/
theorem IsTransverse.dense_preimage_branchToDivisor_nonCrossingOpen {C : X.SNCData}
    (hC : C.IsTransverse) [IsLocallyNoetherian X] :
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

/-- For a transverse datum on a locally Noetherian scheme, `C.nonCrossingOpen` is dense in
`C.divisor.subscheme`. -/
theorem IsTransverse.dense_nonCrossingOpen {C : X.SNCData} (hC : C.IsTransverse)
    [IsLocallyNoetherian X] : Dense (C.nonCrossingOpen : Set C.divisor.subscheme) := by
  have hd := hC.dense_preimage_branchToDivisor_nonCrossingOpen
  exact C.branchToDivisor.surjective.denseRange.dense_of_mapsTo
    C.branchToDivisor.continuous hd (fun _ h ↦ h)

/-- For a transverse datum on a locally Noetherian scheme, `C.branchToDivisor` is a
modification. -/
theorem IsTransverse.isModification_branchToDivisor {C : X.SNCData} (hC : C.IsTransverse)
    [IsLocallyNoetherian X] : IsModification C.branchToDivisor where
  exists_isIso_morphismRestrict :=
    ⟨C.nonCrossingOpen, hC.dense_nonCrossingOpen,
      hC.dense_preimage_branchToDivisor_nonCrossingOpen, inferInstance⟩

/-- The canonical open immersion `C.nonCrossingOpen ⟶ C.branches` over `C.divisor.subscheme`. -/
noncomputable def nonCrossingToBranches : C.nonCrossingOpen.toScheme ⟶ C.branches :=
  inv (C.branchToDivisor ∣_ C.nonCrossingOpen) ≫ (C.branchToDivisor ⁻¹ᵁ C.nonCrossingOpen).ι

/-- `nonCrossingToBranches` is a section of `C.branchToDivisor` over `C.nonCrossingOpen`. -/
@[reassoc (attr := simp)] theorem nonCrossingToBranches_branchToDivisor :
    C.nonCrossingToBranches ≫ C.branchToDivisor = C.nonCrossingOpen.ι := by
  rw [nonCrossingToBranches, Category.assoc, ← morphismRestrict_ι,
    IsIso.inv_hom_id_assoc]

/-- **Normalization of a strict normal crossings divisor.** For a transverse datum on a locally
Noetherian scheme, `C.branches` is canonically the relative normalization of `C.divisor.subscheme`
in its dense non-crossing locus `C.nonCrossingOpen`. -/
theorem IsTransverse.isIso_normalizationDesc_branchToDivisor {C : X.SNCData} (hC : C.IsTransverse)
    [IsLocallyNoetherian X] [QuasiCompact C.nonCrossingOpen.ι]
    [QuasiSeparated C.nonCrossingOpen.ι] :
    IsIso (C.nonCrossingOpen.ι.normalizationDesc C.nonCrossingToBranches C.branchToDivisor
      C.nonCrossingToBranches_branchToDivisor.symm) := by
  have := hC.isRegular_branches
  have : IsLocallyNoetherian C.branches := LocallyOfFiniteType.isLocallyNoetherian C.branchMap
  exact C.branchToDivisor.isIso_normalizationDesc_of_isIso_morphismRestrict
    C.nonCrossingOpen hC.dense_preimage_branchToDivisor_nonCrossingOpen

end AlgebraicGeometry.Scheme.SNCData
