/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Additivity
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Null sets of a projection-valued measure

A projection-valued measure `P` has a diagonal scalar measure `P.diag ξ` for each vector `ξ`.
The filter `P.ae` records sets that are conull for *every* diagonal measure. A measurable set
is null for this filter precisely when its spectral projection vanishes. Likewise, a vector is fixed
by the spectral projection of a measurable set exactly when its diagonal measure does not charge
the complement, and a subspace `U` contains a vector charged on `B` exactly when `P(B)` does not
vanish on `U`.
Consequently, vectors with mutually singular diagonal measures are spectrally orthogonal, and
their diagonal measures add.

The null measurable sets are closed under taking measurable subsets and countable unions.
This is the shared almost-everywhere interface needed for the bounded Borel spectral integral.

## Provenance

The finite diagonal scalar measures and projection identities are from the maintained
AIQ-Kitware DKPS formalization (Kitware, Inc.; Apache-2.0):
https://github.com/AIQ-Kitware/aiq-dkps-formalization
(`ForTauCeti/Analysis/InnerProductSpace/ProjValMeasure/Basic.lean`).
The filter packages those existing results with Mathlib's native almost-everywhere API.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace TauCeti
namespace ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The complement projection of a measurable PVM-null set is the identity. -/
theorem proj_compl_eq_id_of_proj_eq_zero (P : ProjValMeasure X H)
    {B : Set X} (hB : MeasurableSet B) (hzero : P.proj B hB = 0) :
    P.proj Bᶜ hB.compl = ContinuousLinearMap.id ℂ H := by
  rw [P.proj_compl B hB, hzero, sub_zero]

/-- The spectral projection of the whole space vanishes exactly when the Hilbert space is
trivial, because that projection is the identity. -/
theorem proj_univ_eq_zero_iff (P : ProjValMeasure X H) :
    P.proj Set.univ MeasurableSet.univ = 0 ↔ Subsingleton H := by
  constructor
  · intro hzero
    have hid : (ContinuousLinearMap.id ℂ H) = 0 := by
      simpa only [P.proj_univ] using hzero
    have hall : ∀ x : H, x = 0 := fun x => by
      simpa using congrArg (fun C : H →L[ℂ] H => C x) hid
    exact ⟨fun a b => by rw [hall a, hall b]⟩
  · intro _
    ext x
    exact Subsingleton.elim _ _

/-- The filter of sets conull for every diagonal measure of the PVM. -/
noncomputable def ae (P : ProjValMeasure X H) : Filter X :=
  ⨆ ξ : H, MeasureTheory.ae (P.diag ξ)

/-- PVM-almost-everywhere predicates hold for every diagonal scalar measure. -/
theorem eventually_ae_iff (P : ProjValMeasure X H) (R : X → Prop) :
    (∀ᶠ x in P.ae, R x) ↔ ∀ ξ : H, ∀ᵐ x ∂(P.diag ξ), R x := by
  simp only [Filter.Eventually, ae, Filter.mem_iSup]

/-- The almost-everywhere filter of each diagonal measure lies below the PVM filter. -/
theorem ae_diag_le_ae (P : ProjValMeasure X H) (ξ : H) :
    MeasureTheory.ae (P.diag ξ) ≤ P.ae := by
  simpa only [ae] using (le_iSup (fun η : H => MeasureTheory.ae (P.diag η)) ξ)

/-- A PVM-almost-everywhere statement holds for an individual diagonal measure. -/
theorem ae_diag_of_ae (P : ProjValMeasure X H) (ξ : H) {R : X → Prop}
    (hR : ∀ᶠ x in P.ae, R x) : ∀ᵐ x ∂(P.diag ξ), R x := by
  exact (P.ae_diag_le_ae ξ) hR

/-- Membership in the PVM's almost-everywhere filter is simultaneous conullity
for all its diagonal scalar measures. -/
@[simp]
theorem mem_ae_iff (P : ProjValMeasure X H) (s : Set X) :
    s ∈ P.ae ↔ ∀ ξ : H, (P.diag ξ) sᶜ = 0 := by
  simp only [ae, Filter.mem_iSup, MeasureTheory.mem_ae_iff]

/-- A set is null for the PVM iff each diagonal measure vanishes on it. -/
theorem compl_mem_ae_iff (P : ProjValMeasure X H) (s : Set X) :
    sᶜ ∈ P.ae ↔ ∀ ξ : H, (P.diag ξ) s = 0 := by
  simpa only [compl_compl] using P.mem_ae_iff sᶜ

/-- A measurable spectral projection is zero exactly when every diagonal measure
assigns its set zero mass. -/
theorem proj_eq_zero_iff_forall_diag_apply_eq_zero (P : ProjValMeasure X H)
    (s : Set X) (hs : MeasurableSet s) :
    P.proj s hs = 0 ↔ ∀ ξ : H, (P.diag ξ) s = 0 := by
  constructor
  · intro h ξ
    rw [← P.enorm_sq_proj_apply s hs ξ, h]
    simp
  · intro h
    apply ContinuousLinearMap.eq_of_diagonal
    intro ξ
    rw [P.inner_proj s hs ξ, h ξ]
    simp

/-- A measurable set is PVM-null iff its orthogonal projection vanishes. -/
theorem proj_eq_zero_iff_compl_mem_ae (P : ProjValMeasure X H)
    (s : Set X) (hs : MeasurableSet s) :
    P.proj s hs = 0 ↔ sᶜ ∈ P.ae := by
  rw [P.proj_eq_zero_iff_forall_diag_apply_eq_zero s hs, P.compl_mem_ae_iff]

/-- Two measurable sets with the same spectral projection differ only on a PVM-null set:
everything in the first and not the second is PVM-null. -/
private theorem compl_diff_mem_ae_of_proj_eq (P : ProjValMeasure X H) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (h : P.proj A hA = P.proj B hB) :
    (A \ B)ᶜ ∈ P.ae := by
  refine (P.proj_eq_zero_iff_compl_mem_ae _ (hA.diff hB)).mp ?_
  rw [P.proj_congr (Set.sdiff_eq A B) (hA.diff hB) (hA.inter hB.compl),
    ← P.proj_inter A Bᶜ hA hB.compl, h,
    P.proj_mul_eq_zero_of_disjoint hB hB.compl disjoint_compl_right]

/-- Splitting a measurable set along another one adds its projections. -/
private theorem proj_eq_proj_inter_add_proj_sdiff (P : ProjValMeasure X H) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.proj A hA = P.proj (A ∩ B) (hA.inter hB) + P.proj (A \ B) (hA.diff hB) := by
  rw [← P.proj_union (hA.inter hB) (hA.diff hB) (Set.disjoint_sdiff_right.mono_left
    Set.inter_subset_right)]
  exact P.proj_congr (Set.inter_union_sdiff A B).symm hA _

/-- Removing a PVM-null set does not change the spectral projection: if `A ⊆ B` and the projection
of `B \ A` vanishes, then `A` and `B` have the same projection. -/
theorem proj_eq_of_proj_sdiff_eq_zero (P : ProjValMeasure X H) {A B : Set X} (hAB : A ⊆ B)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (h : P.proj (B \ A) (hB.diff hA) = 0) :
    P.proj B hB = P.proj A hA := by
  rw [P.proj_eq_proj_inter_add_proj_sdiff hB hA, h, add_zero]
  exact P.proj_congr (Set.inter_eq_right.2 hAB) _ _

/-- **Two measurable sets have the same spectral projection exactly when they agree
PVM-almost everywhere.** -/
theorem proj_eq_proj_iff_ae_eq (P : ProjValMeasure X H) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.proj A hA = P.proj B hB ↔ A =ᶠ[P.ae] B := by
  constructor
  · intro h
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [P.compl_diff_mem_ae_of_proj_eq hA hB h,
      P.compl_diff_mem_ae_of_proj_eq hB hA h.symm] with x hx hx'
    simp only [Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not] at hx hx'
    exact ⟨hx, hx'⟩
  · intro h
    have hnull : ∀ {C D : Set X} (hC : MeasurableSet C) (hD : MeasurableSet D),
        C =ᶠ[P.ae] D → P.proj (C \ D) (hC.diff hD) = 0 := by
      intro C D hC hD hCD
      refine (P.proj_eq_zero_iff_compl_mem_ae _ (hC.diff hD)).mpr ?_
      rw [Filter.eventuallyEqSet_iff] at hCD
      filter_upwards [hCD] with x hx
      simp only [Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not]
      exact hx.mp
    rw [P.proj_eq_proj_inter_add_proj_sdiff hA hB, P.proj_eq_proj_inter_add_proj_sdiff hB hA,
      hnull hA hB h, hnull hB hA h.symm, add_zero, add_zero]
    exact P.proj_congr (Set.inter_comm A B) _ _

/-- PVM-null measurable sets are downward closed. -/
theorem proj_eq_zero_of_subset (P : ProjValMeasure X H)
    {s t : Set X} (hst : s ⊆ t) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (h : P.proj t ht = 0) :
    P.proj s hs = 0 := by
  apply (P.proj_eq_zero_iff_forall_diag_apply_eq_zero s hs).2
  intro ξ
  exact measure_mono_null hst ((P.proj_eq_zero_iff_forall_diag_apply_eq_zero t ht).1 h ξ)

/-- The diagonal measure of `ξ` vanishes on a measurable set `B` iff the spectral projection of
`B` kills `ξ`. -/
theorem diag_apply_eq_zero_iff (P : ProjValMeasure X H) {B : Set X} (hB : MeasurableSet B)
    (ξ : H) : P.diag ξ B = 0 ↔ P.proj B hB ξ = 0 := by
  rw [← P.enorm_sq_proj_apply _ hB, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero]

/-- Some vector of a subspace `U` is charged on `B` by its diagonal measure exactly when
`P(B) Q ≠ 0` for the orthogonal projection `Q` onto `U`. -/
theorem exists_mem_diag_pos_iff (P : ProjValMeasure X H) {U : Submodule ℂ H}
    [U.HasOrthogonalProjection] {B : Set X} (hB : MeasurableSet B) :
    (∃ f ∈ U, 0 < P.diag f B) ↔ P.proj B hB * U.starProjection ≠ 0 := by
  simp [Submodule.mul_starProjection_eq_zero_iff, pos_iff_ne_zero, P.diag_apply_eq_zero_iff hB]

/-- The diagonal measure of a vector in a family's closed linear span is dominated by
its sum of diagonal measures, without countability or ambient totality assumptions. -/
theorem absolutelyContinuous_diag_sum_of_mem_topologicalClosure_span {J : Type*}
    (P : ProjValMeasure X H) (u : J → H) (x : H)
    (hx : x ∈ (Submodule.span ℂ (Set.range u)).topologicalClosure) :
    P.diag x ≪ Measure.sum (fun j => P.diag (u j)) := by
  refine Measure.AbsolutelyContinuous.mk fun B hB hzero => ?_
  have hfamily := (Measure.sum_apply_eq_zero' hB).1 hzero
  have hmaps : Set.EqOn (P.proj B hB) (0 : H →L[ℂ] H) (Set.range u) := by
    rintro _ ⟨j, rfl⟩
    simpa only [zero_apply] using
      (P.diag_apply_eq_zero_iff hB (u j)).1 (hfamily j)
  have hx' : x ∈ closure (Submodule.span ℂ (Set.range u) : Set H) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hx
  apply (P.diag_apply_eq_zero_iff hB x).2
  simpa only [zero_apply] using
    ContinuousLinearMap.eqOn_closure_span hmaps hx'

/-- Every diagonal measure is dominated by the sum of a densely spanning family's
measures, even when the family is uncountable. -/
theorem absolutelyContinuous_diag_sum_of_dense_span {J : Type*}
    (P : ProjValMeasure X H) (u : J → H)
    (htotal : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤) (x : H) :
    P.diag x ≪ Measure.sum (fun j => P.diag (u j)) := by
  apply P.absolutelyContinuous_diag_sum_of_mem_topologicalClosure_span u x
  rw [htotal]
  exact Submodule.mem_top

/-- A family with dense linear span detects every zero measurable spectral projection. -/
theorem proj_eq_zero_iff_forall_diag_apply_eq_zero_of_dense_span {J : Type*}
    (P : ProjValMeasure X H) (u : J → H)
    (htotal : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    {B : Set X} (hB : MeasurableSet B) :
    P.proj B hB = 0 ↔ ∀ j, P.diag (u j) B = 0 := by
  refine ⟨fun h j => (P.proj_eq_zero_iff_forall_diag_apply_eq_zero B hB).1 h (u j),
    fun h => ?_⟩
  apply (P.proj_eq_zero_iff_forall_diag_apply_eq_zero B hB).2
  intro x
  exact P.absolutelyContinuous_diag_sum_of_dense_span u htotal x
    ((Measure.sum_apply_eq_zero' hB).2 h)

/-- The sum of a countable densely spanning family's diagonal measures has exactly
the PVM's almost-everywhere filter, including nonmeasurable failure sets. -/
theorem ae_diag_sum_eq_ae_of_dense_span {J : Type*} [Countable J]
    (P : ProjValMeasure X H) (u : J → H)
    (htotal : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤) :
    MeasureTheory.ae (Measure.sum (fun j => P.diag (u j))) = P.ae := by
  apply le_antisymm
  · rw [Measure.ae_sum_eq]
    exact iSup_le fun j => P.ae_diag_le_ae (u j)
  · exact iSup_le fun x =>
      (P.absolutelyContinuous_diag_sum_of_dense_span u htotal x).ae_le

/-- A vector is fixed by the spectral projection of `B` iff its diagonal measure does not charge
the complement of `B`. -/
theorem proj_apply_eq_self_iff (P : ProjValMeasure X H) {B : Set X} (hB : MeasurableSet B)
    (ξ : H) : P.proj B hB ξ = ξ ↔ P.diag ξ Bᶜ = 0 := by
  rw [P.diag_apply_eq_zero_iff hB.compl, P.proj_compl, sub_apply, ContinuousLinearMap.id_apply,
    sub_eq_zero, eq_comm]

/-- A vector lies in the range of the spectral projection of `B` exactly when its diagonal measure
does not charge the complement of `B`. -/
theorem mem_range_proj_iff (P : ProjValMeasure X H) {B : Set X} (hB : MeasurableSet B) (ξ : H) :
    ξ ∈ (P.proj B hB).range ↔ P.diag ξ Bᶜ = 0 := by
  rw [← P.proj_apply_eq_self_iff hB]
  exact ⟨fun ⟨η, hη⟩ ↦ by rw [← hη]; exact P.proj_apply_proj B hB η, fun h ↦ ⟨ξ, h⟩⟩

/-- If the spectral projection of a measurable set `B` is nonzero, then `B` is charged by the
diagonal measure of a vector carried by `B`. -/
theorem exists_diag_compl_eq_zero_and_ne_zero (P : ProjValMeasure X H) {B : Set X}
    (hB : MeasurableSet B) (h : P.proj B hB ≠ 0) :
    ∃ ξ : H, P.diag ξ Bᶜ = 0 ∧ P.diag ξ B ≠ 0 := by
  obtain ⟨η, hη⟩ : ∃ η : H, P.diag η B ≠ 0 := by
    simpa using (P.proj_eq_zero_iff_forall_diag_apply_eq_zero B hB).not.1 h
  refine ⟨P.proj B hB η, ?_, ?_⟩
  · rw [diag_proj, Measure.restrict_apply' hB, Set.compl_inter_self, measure_empty]
  · rwa [diag_proj, Measure.restrict_apply' hB, Set.inter_self]

/-- If the diagonal measures of `ξ` and `η` are mutually singular, then `ξ` is orthogonal to
`P(B) η` for every measurable `B`. -/
theorem inner_proj_eq_zero_of_mutuallySingular (P : ProjValMeasure X H) {ξ η : H}
    (h : P.diag ξ ⟂ₘ P.diag η) (B : Set X) (hB : MeasurableSet B) :
    ⟪ξ, P.proj B hB η⟫_ℂ = 0 := by
  have hS := h.measurableSet_nullSet
  -- `ξ` lives on the complement of the null set of `μ_ξ`, and `η` on that null set.
  have hξ : P.proj _ hS.compl ξ = ξ := by
    rw [P.proj_apply_eq_self_iff, compl_compl]
    exact h.measure_nullSet
  have hη : P.proj _ hS η = η := (P.proj_apply_eq_self_iff hS η).2 h.measure_compl_nullSet
  calc ⟪ξ, P.proj B hB η⟫_ℂ
      = ⟪P.proj _ hS.compl ξ, P.proj B hB (P.proj _ hS η)⟫_ℂ := by rw [hξ, hη]
    _ = ⟪ξ, (P.proj _ hS.compl * (P.proj B hB * P.proj _ hS)) η⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp]
      exact (P.isSelfAdjoint_proj _ hS.compl).isSymmetric _ _
    _ = 0 := by
      rw [P.proj_inter _ _ hB hS, P.proj_mul_eq_zero_of_disjoint _ _
        (disjoint_compl_left.mono_right Set.inter_subset_right :
          Disjoint h.nullSetᶜ (B ∩ h.nullSet)),
        zero_apply, inner_zero_right]

/-- Vectors with mutually singular diagonal measures are orthogonal. -/
theorem inner_eq_zero_of_mutuallySingular (P : ProjValMeasure X H) {ξ η : H}
    (h : P.diag ξ ⟂ₘ P.diag η) : ⟪ξ, η⟫_ℂ = 0 := by
  simpa using P.inner_proj_eq_zero_of_mutuallySingular h Set.univ .univ

/-- **Spectral orthogonality of mutually singular vectors.** If the diagonal measures of `ξ` and
`η` are mutually singular, the diagonal measure of `ξ + η` is their sum. -/
theorem diag_add_of_mutuallySingular (P : ProjValMeasure X H) {ξ η : H}
    (h : P.diag ξ ⟂ₘ P.diag η) : P.diag (ξ + η) = P.diag ξ + P.diag η :=
  P.diag_add_of_forall_inner_proj_eq_zero (P.inner_proj_eq_zero_of_mutuallySingular h)

/-- PVM-null measurable sets are closed under countable unions. -/
theorem proj_iUnion_eq_zero (P : ProjValMeasure X H) {ι : Type*} [Countable ι]
    (s : ι → Set X) (hs : ∀ i, MeasurableSet (s i))
    (h : ∀ i, P.proj (s i) (hs i) = 0) :
    P.proj (⋃ i, s i) (MeasurableSet.iUnion hs) = 0 := by
  apply (P.proj_eq_zero_iff_forall_diag_apply_eq_zero _ _).2
  intro ξ
  exact measure_iUnion_null fun i =>
    (P.proj_eq_zero_iff_forall_diag_apply_eq_zero (s i) (hs i)).1 (h i) ξ

end ProjValMeasure
end TauCeti
