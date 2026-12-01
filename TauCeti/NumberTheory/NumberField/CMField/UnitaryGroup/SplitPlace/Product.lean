/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# The unitary subgroup supported on finitely many split pairs

Projection to one place in each pair identifies the supported subgroup with a product of
local general linear groups. The inverse is an embedding of the whole product, not just its
integral points. This allows local operators involving nonintegral diagonal matrices and
integral translates to act through the same embedding.

The choice of one place in each pair is the one used for the split local action
`New.Data.formRepAtN` in `grh/src/New/UpperBound/Divisibility/SetupAtLevel.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
The inverse embedding, its support and projection laws, and its integral membership criterion
correspond to `New.ofSplitPlaces`, `New.ofSplitPlaces_mem_supportedOn`, `New.atPlace_ofSplitPlaces`,
and `New.ofSplitPlaces_mem_stdLevel` in
[`ComponentsAndBlockSums.lean`](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Type*}
  {w : σ → HeightOneSpectrum (𝓞 E)}

private def ofSplitPlaceToUnion (i : σ) (hi : (w i).conjPlace ≠ w i) :
    GL ι ((w i).adicCompletion E) →* supportedOn E ι (⋃ j, {w j, (w j).conjPlace}) :=
  (ofSplitPlace E ι (w i) hi).codRestrict _ fun g ↦
    supportedOn_mono (Set.subset_iUnion (fun j ↦ {w j, (w j).conjPlace}) i)
      (ofSplitPlace_mem_supportedOn hi g)

private theorem coe_ofSplitPlaceToUnion (i : σ) (hi : (w i).conjPlace ≠ w i)
    (g : GL ι ((w i).adicCompletion E)) :
    (ofSplitPlaceToUnion i hi g : finiteAdelicUnitaryGroup E ι) = ofSplitPlace E ι (w i) hi g := rfl

private theorem proj_ofSplitPlace_family [DecidableEq σ] (hw : Function.Injective w)
    (hc : ∀ i j, (w i).conjPlace ≠ w j) (i : σ) (g : GL ι ((w i).adicCompletion E)) :
    (fun j ↦ proj E ι (w j) (ofSplitPlace E ι (w i) (hc i i) g)) = Pi.mulSingle i g := by
  funext j
  by_cases h : i = j
  · subst j
    rw [Pi.mulSingle_eq_same, proj_ofSplitPlace_self]
  · rw [Pi.mulSingle_eq_of_ne' h]
    exact proj_ofSplitPlace_of_ne (hc i i) (fun e ↦ h (hw e.symm)) (hc i j).symm g

/-- Projection to the selected places is a multiplicative equivalence from the subgroup
supported on their conjugate pairs. The places must be distinct, with no two of them conjugate
(including no conjugation-fixed place). -/
def splitPlacesMulEquiv [Finite σ] (hw : Function.Injective w)
    (hc : ∀ i j, (w i).conjPlace ≠ w j) :
    supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) ≃* (∀ i, GL ι ((w i).adicCompletion E)) := by
  classical
  let projPi : supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) →*
      (∀ i, GL ι ((w i).adicCompletion E)) := MonoidHom.pi fun i ↦ (proj E ι (w i)).comp
        (supportedOn E ι (⋃ j, {w j, (w j).conjPlace})).subtype
  have hprojPi (g) (i : σ) : projPi g i = proj E ι (w i) g := rfl
  refine MulEquiv.ofBijective projPi ⟨?_, ?_⟩
  · intro g h hgh
    apply Subtype.ext
    refine ext_proj fun u ↦ ?_
    by_cases hu : u ∈ ⋃ i, ({w i, (w i).conjPlace} : Set (HeightOneSpectrum (𝓞 E)))
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      have hproj : proj E ι (w i) g = proj E ι (w i) h := by
        simpa only [hprojPi] using congrFun hgh i
      rcases hi with rfl | rfl
      · exact hproj
      · rw [proj_conjPlace, proj_conjPlace, hproj]
    · rw [mem_supportedOn_iff.mp g.property u hu, mem_supportedOn_iff.mp h.property u hu]
  · let := Fintype.ofFinite σ
    let F (i : σ) := ofSplitPlaceToUnion (ι := ι) i (hc i i)
    have hcomm : Pairwise fun i j ↦ ∀ g h, Commute (F i g) (F j h) := by
      intro i j hij g h
      apply Subtype.ext
      simp only [Subgroup.coe_mul, F, coe_ofSplitPlaceToUnion]
      refine (commute_ofSplitPlace (hc j j) (supportedOn_mono ?_
        (ofSplitPlace_mem_supportedOn (hc i i) g)) h).eq
      refine Set.pair_subset_iff.mpr ?_
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨⟨fun e ↦ hij (hw e), (hc j i).symm⟩,
        ⟨hc i j, fun e ↦ hij (hw ((Function.Involutive.injective conjPlace_conjPlace) e))⟩⟩
    let lift := MonoidHom.noncommPiCoprod F hcomm
    refine Function.RightInverse.surjective (g := lift) ?_
    have hcomp : projPi.comp lift = MonoidHom.id _ := by
      apply MonoidHom.pi_ext
      intro i g
      have hsingle : lift (Pi.mulSingle i g) = F i g := MonoidHom.noncommPiCoprod_mulSingle F i g
      rw [MonoidHom.comp_apply, hsingle, MonoidHom.id_apply]
      funext j
      simpa only [hprojPi, F, coe_ofSplitPlaceToUnion] using
        congrFun (proj_ofSplitPlace_family hw hc i g) j
    exact fun g ↦ DFunLike.congr_fun hcomp g

/-- The split-place product equivalence reads off the local component. -/
@[simp] theorem splitPlacesMulEquiv_apply [Finite σ] (hw : Function.Injective w)
    (hc : ∀ i j, (w i).conjPlace ≠ w j)
    (g : supportedOn E ι (⋃ i, {w i, (w i).conjPlace})) (i : σ) :
    splitPlacesMulEquiv hw hc g i = proj E ι (w i) g := (rfl)

/-- The embedding of the split-place product gives back each prescribed component. -/
@[simp] theorem proj_splitPlacesMulEquiv_symm [Finite σ] (hw : Function.Injective w)
    (hc : ∀ i j, (w i).conjPlace ≠ w j) (g : ∀ i, GL ι ((w i).adicCompletion E)) (i : σ) :
    proj E ι (w i) ((splitPlacesMulEquiv hw hc).symm g) = g i := by
  rw [← splitPlacesMulEquiv_apply hw hc, MulEquiv.apply_symm_apply]

/-- At the conjugate of a selected place, the inverse gives the inverse transpose of the
transport of that component under complex conjugation. -/
@[simp] theorem proj_conjPlace_splitPlacesMulEquiv_symm [Finite σ] (hw : Function.Injective w)
    (hc : ∀ i j, (w i).conjPlace ≠ w j) (g : ∀ i, GL ι ((w i).adicCompletion E)) (i : σ) :
    proj E ι (w i).conjPlace ((splitPlacesMulEquiv hw hc).symm g) =
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
        (adicCompletionCongr (w i) (w i).conjPlace (complexConj E).toRingEquiv
          (valuation_conjPlace (w i)) : (w i).adicCompletion E →+* (w i).conjPlace.adicCompletion E)
        (g i)) := by
  rw [proj_conjPlace, proj_splitPlacesMulEquiv_symm]

/-- The inverse gives the identity away from the union of the selected conjugate pairs. -/
@[simp] theorem proj_splitPlacesMulEquiv_symm_of_notMem [Finite σ] (hw : Function.Injective w)
    (hc : ∀ i j, (w i).conjPlace ≠ w j) (g : ∀ i, GL ι ((w i).adicCompletion E))
    {u : HeightOneSpectrum (𝓞 E)}
    (hu : u ∉ ⋃ i, ({w i, (w i).conjPlace} : Set (HeightOneSpectrum (𝓞 E)))) :
    proj E ι u ((splitPlacesMulEquiv hw hc).symm g) = 1 :=
  mem_supportedOn_iff.mp ((splitPlacesMulEquiv hw hc).symm g).property u hu

/-- Extending a tuple supported at a single index agrees with the embedding at that place. -/
@[simp] theorem coe_splitPlacesMulEquiv_symm_mulSingle [Finite σ] [DecidableEq σ]
    (hw : Function.Injective w) (hc : ∀ i j, (w i).conjPlace ≠ w j) (i : σ)
    (g : GL ι ((w i).adicCompletion E)) :
    ((splitPlacesMulEquiv hw hc).symm (Pi.mulSingle i g) : finiteAdelicUnitaryGroup E ι) =
      ofSplitPlace E ι (w i) (hc i i) g := by
  rw [← coe_ofSplitPlaceToUnion i (hc i i) g]
  congr 1
  apply (splitPlacesMulEquiv hw hc).injective
  rw [MulEquiv.apply_symm_apply]
  funext j
  rw [splitPlacesMulEquiv_apply, coe_ofSplitPlaceToUnion]
  exact (congrFun (proj_ofSplitPlace_family hw hc i g) j).symm

/-- The adelic embedding of a split-place tuple is integral exactly when all of the chosen
components lie in their local integral general linear groups. -/
theorem splitPlacesMulEquiv_symm_mem_integralAdelicUnitaryGroup_iff [Finite σ]
    (hw : Function.Injective w) (hc : ∀ i j, (w i).conjPlace ≠ w j)
    (g : ∀ i, GL ι ((w i).adicCompletion E)) :
    ((splitPlacesMulEquiv hw hc).symm g : finiteAdelicUnitaryGroup E ι) ∈
      integralAdelicUnitaryGroup E ι ↔
      ∀ i, g i ∈ (GeneralLinearGroup.map (n := ι)
        ((w i).adicCompletionIntegers E).subtype).range := by
  rw [mem_integralAdelicUnitaryGroup_iff_of_mem_supportedOn_iUnion
    ((splitPlacesMulEquiv hw hc).symm g).property]
  simp only [proj_splitPlacesMulEquiv_symm]

end TauCeti.finiteAdelicUnitaryGroup
