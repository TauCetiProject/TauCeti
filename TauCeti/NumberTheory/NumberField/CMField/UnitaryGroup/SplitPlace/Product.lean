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
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Type*}
  {w : σ → HeightOneSpectrum (𝓞 E)}

private theorem ofSplitPlace_mem_pair (i : σ) (hi : (w i).conjPlace ≠ w i)
    (g : GL ι ((w i).adicCompletion E)) :
    ofSplitPlace E ι (w i) hi g ∈ supportedOn E ι {w i, (w i).conjPlace} := by
  have hg : ofSplitPlace E ι (w i) hi g ∈ Set.range (ofSplitPlace E ι (w i) hi) := ⟨g, rfl⟩
  rw [range_ofSplitPlace hi] at hg
  refine mem_supportedOn_iff.mpr fun u hu ↦ hg u ?_ ?_
  · exact fun h ↦ hu (by simp [h])
  · exact fun h ↦ hu (by simp [h])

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
  refine MulEquiv.ofBijective projPi ⟨?_, ?_⟩
  · intro g h hgh
    apply Subtype.ext
    refine ext_proj fun u ↦ ?_
    by_cases hu : u ∈ ⋃ i, ({w i, (w i).conjPlace} : Set (HeightOneSpectrum (𝓞 E)))
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      have hproj : proj E ι (w i) g = proj E ι (w i) h := congrFun hgh i
      rcases hi with rfl | rfl
      · exact hproj
      · rw [proj_conjPlace, proj_conjPlace, hproj]
    · rw [mem_supportedOn_iff.mp g.property u hu, mem_supportedOn_iff.mp h.property u hu]
  · let := Fintype.ofFinite σ
    let f (i : σ) := ofSplitPlace E ι (w i) (hc i i)
    have hcomm : Pairwise fun i j ↦ ∀ g h, Commute (f i g) (f j h) := by
      intro i j hij g h
      apply commute_ofSplitPlace (hc j j) _ h
      refine supportedOn_mono (fun u hu ↦ ?_) (ofSplitPlace_mem_pair i (hc i i) g)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      rcases hu with rfl | rfl
      · exact ⟨fun h ↦ hij (hw h), (hc j i).symm⟩
      · exact ⟨hc i j, fun h ↦ hij (hw (by
          simpa only [HeightOneSpectrum.conjPlace_conjPlace] using
            congrArg HeightOneSpectrum.conjPlace h))⟩
    let F (i : σ) := (f i).codRestrict (supportedOn E ι (⋃ j, {w j, (w j).conjPlace}))
      fun g ↦ supportedOn_mono (Set.subset_iUnion (fun j ↦ {w j, (w j).conjPlace}) i)
        (ofSplitPlace_mem_pair i (hc i i) g)
    let lift := MonoidHom.noncommPiCoprod F fun i j hij g h ↦ Subtype.ext (hcomm hij g h).eq
    refine Function.RightInverse.surjective (g := lift) ?_
    have hcomp : projPi.comp lift = MonoidHom.id _ := by
      apply MonoidHom.pi_ext
      intro i g
      have hsingle : lift (Pi.mulSingle i g) = F i g := MonoidHom.noncommPiCoprod_mulSingle F i g
      rw [MonoidHom.comp_apply, hsingle, MonoidHom.id_apply]
      exact proj_ofSplitPlace_family hw hc i g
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

/-- Extending a tuple supported at a single index agrees with the embedding at that place. -/
@[simp] theorem coe_splitPlacesMulEquiv_symm_mulSingle [Finite σ] [DecidableEq σ]
    (hw : Function.Injective w) (hc : ∀ i j, (w i).conjPlace ≠ w j) (i : σ)
    (g : GL ι ((w i).adicCompletion E)) :
    ((splitPlacesMulEquiv hw hc).symm (Pi.mulSingle i g) : finiteAdelicUnitaryGroup E ι) =
      ofSplitPlace E ι (w i) (hc i i) g := by
  have hs := supportedOn_mono (E := E) (ι := ι)
    (Set.subset_iUnion (fun j ↦ {w j, (w j).conjPlace}) i) (ofSplitPlace_mem_pair i (hc i i) g)
  let g' : supportedOn E ι (⋃ j, {w j, (w j).conjPlace}) := ⟨_, hs⟩
  suffices he : (splitPlacesMulEquiv hw hc).symm (Pi.mulSingle i g) = g' from
    congrArg Subtype.val he
  apply (splitPlacesMulEquiv hw hc).injective
  rw [MulEquiv.apply_symm_apply]
  exact (proj_ofSplitPlace_family hw hc i g).symm

/-- The adelic embedding of a split-place tuple is integral exactly when all of the chosen
components lie in their local integral general linear groups. -/
theorem splitPlacesMulEquiv_symm_mem_integralAdelicUnitaryGroup_iff [Finite σ]
    (hw : Function.Injective w) (hc : ∀ i j, (w i).conjPlace ≠ w j)
    (g : ∀ i, GL ι ((w i).adicCompletion E)) :
    ((splitPlacesMulEquiv hw hc).symm g : finiteAdelicUnitaryGroup E ι) ∈
      integralAdelicUnitaryGroup E ι ↔
      ∀ i, g i ∈ (GeneralLinearGroup.map (n := ι)
        ((w i).adicCompletionIntegers E).subtype).range := by
  constructor
  · intro hg i
    rw [← proj_splitPlacesMulEquiv_symm hw hc g i]
    exact mem_integralAdelicUnitaryGroup_iff_forall_place.mp hg (w i)
  · intro hg
    choose k hk using hg
    obtain ⟨y, hy, hproj⟩ :=
      integralAdelicUnitaryGroup.exists_mem_supportedOn_integralProj_eq hw hc k
    have he : splitPlacesMulEquiv hw hc ⟨y, hy⟩ = g := by
      funext i
      rw [splitPlacesMulEquiv_apply]
      exact (integralAdelicUnitaryGroup.integralProj_eq_iff.mp (hproj i)).trans (hk i)
    rw [← he, MulEquiv.symm_apply_apply]
    exact y.property

end TauCeti.finiteAdelicUnitaryGroup
