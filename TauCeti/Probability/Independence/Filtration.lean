/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Probability.Process.Filtration.RightCont
import Mathlib.Topology.Order.IsLUB
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Probability.Independence.Limit
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.Probability.Process.Filtration.Natural

/-!
# Increments independent of the past

A process `X` adapted to a filtration `ℱ` has *increments independent of the past* if every
increment `X t - X s`, `s ≤ t`, is independent of `ℱ s`. This is how Brownian motion relative to a
filtration is defined, and it is the form in which a change of measure delivers independence. This
file derives the consequences that do not depend on the law of the increments.

In discrete time the same idea applies to the values themselves: if each `X (i + 1)` is
independent of the preceding level `ℱ i`, then events of `X` at distinct later times are
independent of one another and of the past. This is the independence of future trials used in
optimal stopping, where the filtration may carry more information than the process.

## Main declarations

* `MeasureTheory.Adapted.indep_comap_sub_of_indep_comap_sub`: increments independent of the past
  on `[s, u]` and on `[u, t]` give an increment independent of the past on `[s, t]`.
* `MeasureTheory.Adapted.indepFun_sub_sub`: an increment independent of `ℱ u` is independent of
  any earlier increment ending by time `u`.
* `MeasureTheory.Adapted.hasIndepIncrements`: increments independent of the past are independent
  increments in the sense of `ProbabilityTheory.HasIndepIncrements`.
* `MeasureTheory.Adapted.indep_comap_sub_sup` and
  `MeasureTheory.Adapted.indep_comap_add_sub_add_sup`: enlarging the filtration by an independent
  one keeps increments independent of the past, and sums of two processes adapted to independent
  filtrations inherit that property relative to the join of the filtrations.
* `MeasureTheory.Adapted.indep_comap_sub_Ici` and
  `MeasureTheory.Adapted.indep_comap_shift_sub`: increments independent of the past make the whole
  future increment process `(X t - X s)_{t ≥ s}`, and on a canonically ordered additive index type
  the shifted process `t ↦ X (s + t) - X s`, independent of `ℱ s`.
* `MeasureTheory.Adapted.indep_comap_sub_rightCont`: almost-sure convergence along a single
  sequence `u n > s` tending to `s` passes increment independence from `ℱ` to `ℱ.rightCont s`,
  without pathwise right-continuity.
* `MeasureTheory.Adapted.indep_comap_sub_Ioi_rightCont`,
  `MeasureTheory.Adapted.indep_comap_sub_Ici_rightCont`, and
  `MeasureTheory.Adapted.indep_comap_shift_sub_rightCont`: almost-sure right continuity at a single
  time `s` passes future-increment independence from `ℱ` to the right-continuous slice
  `ℱ.rightCont s`.
* `MeasureTheory.Adapted.measure_inter_biInter_preimage_eq_mul_prod` and
  `MeasureTheory.Adapted.measure_biInter_preimage_eq_prod`: in discrete time, if each value
  `X (i + 1)` is independent of `ℱ i`, an event of `ℱ m` and events of `X` at distinct times after
  `m` multiply, and so do events of `X` at distinct times.
* `ProbabilityTheory.iIndepFun.indep_iSup_comap_natural`: for independent `f 0, …, f (n - 1)`, the
  values after time `i` are jointly independent of the natural filtration at time `i`.
* `ProbabilityTheory.iIndepFun.indep_comap_natural_of_lt_of_lt`: for independent
  `f 0, …, f (n - 1)`, each `f j`, `j < n`, is independent of the natural filtration at every
  earlier time, which supplies the hypothesis of
  `MeasureTheory.Adapted.measure_inter_biInter_preimage_eq_mul_prod` and
  `MeasureTheory.Adapted.measure_biInter_preimage_eq_prod` for the natural filtration.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace MeasureTheory.Adapted

open ProbabilityTheory

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
  {ℱ : Filtration ι mΩ} [MeasurableSpace E] {X : ι → Ω → E}

/-- If the increment of an adapted process over `[s, u]` is independent of `ℱ s` and its
increment over `[u, t]` is independent of `ℱ u`, then its increment over `[s, t]` is independent
of `ℱ s`. -/
theorem indep_comap_sub_of_indep_comap_sub [AddGroup E] [MeasurableSub₂ E]
    [IsZeroOrProbabilityMeasure μ] (hX : Adapted ℱ X) {s u t : ι} (hsu : s ≤ u)
    (h₁ : Indep (.comap (X u - X s) inferInstance) (ℱ s) μ)
    (h₂ : Indep (.comap (X t - X u) inferInstance) (ℱ u) μ) :
    Indep (.comap (X t - X s) inferInstance) (ℱ s) μ := by
  have : MeasurableAdd₂ E := TauCeti.measurableAdd₂_of_measurableSub₂
  have hm₁ : MeasurableSpace.comap (X u - X s) inferInstance ≤ ℱ u :=
    ((hX u).sub (hX.measurable_le hsu)).comap_le
  have hsup := h₁.sup_left (indep_of_indep_of_le_right h₂ (sup_le hm₁ (ℱ.mono hsu)))
    (hm₁.trans (ℱ.le u)) (hX.measurable.sub hX.measurable).comap_le (ℱ.le s)
  refine indep_of_indep_of_le_left hsup ?_
  rw [← sub_add_sub_cancel (X t) (X u) (X s)]
  exact (MeasurableSpace.comap_add_le_sup _ _).trans_eq (sup_comm _ _)

/-- Every increment of an adapted process is measurable with respect to the join of the
filtration over all times. -/
theorem comap_sub_le_iSup [Sub E] [MeasurableSub₂ E] (hX : Adapted ℱ X) (s t : ι) :
    .comap (X t - X s) inferInstance ≤ ⨆ i, ℱ i :=
  (((hX t).mono (le_iSup ℱ t) le_rfl).sub ((hX s).mono (le_iSup ℱ s) le_rfl)).comap_le

/-- An increment of an adapted process that is independent of the past `ℱ s` stays independent of
the past when the filtration `ℱ` is enlarged by a filtration `𝒢` independent of it. -/
theorem indep_comap_sub_sup [Sub E] [MeasurableSub₂ E] [IsZeroOrProbabilityMeasure μ]
    {𝒢 : Filtration ι mΩ} (hX : Adapted ℱ X) (hind : Indep (⨆ i, ℱ i) (⨆ i, 𝒢 i) μ) {s t : ι}
    (h : Indep (.comap (X t - X s) inferInstance) (ℱ s) μ) :
    Indep (.comap (X t - X s) inferInstance) ((ℱ ⊔ 𝒢) s) μ := by
  have hblock := h.sup_sup (indep_bot_left (𝒢 s))
    (indep_of_indep_of_le hind (sup_le (hX.comap_sub_le_iSup s t) (le_iSup ℱ s))
      (sup_le bot_le (le_iSup 𝒢 s)))
    (hX.measurable.sub hX.measurable).comap_le bot_le (ℱ.le s) (𝒢.le s)
  rwa [sup_bot_eq] at hblock

/-- If `X` is adapted to `ℱ` and `Y` to `𝒢`, the two filtrations are independent, and the
increments of `X` and `Y` over `[s, t]` are independent of `ℱ s` and of `𝒢 s`, then the increment
of `X + Y` over `[s, t]` is independent of `(ℱ ⊔ 𝒢) s`. -/
theorem indep_comap_add_sub_add_sup [AddCommGroup E] [MeasurableSub₂ E]
    [IsZeroOrProbabilityMeasure μ] {𝒢 : Filtration ι mΩ} {Y : ι → Ω → E} (hX : Adapted ℱ X)
    (hY : Adapted 𝒢 Y) (hind : Indep (⨆ i, ℱ i) (⨆ i, 𝒢 i) μ) {s t : ι}
    (h₁ : Indep (.comap (X t - X s) inferInstance) (ℱ s) μ)
    (h₂ : Indep (.comap (Y t - Y s) inferInstance) (𝒢 s) μ) :
    Indep (.comap ((X + Y) t - (X + Y) s) inferInstance) ((ℱ ⊔ 𝒢) s) μ := by
  have : MeasurableAdd₂ E := TauCeti.measurableAdd₂_of_measurableSub₂
  have hblock := h₁.sup_sup h₂
    (indep_of_indep_of_le hind (sup_le (hX.comap_sub_le_iSup s t) (le_iSup ℱ s))
      (sup_le (hY.comap_sub_le_iSup s t) (le_iSup 𝒢 s)))
    (hX.measurable.sub hX.measurable).comap_le (hY.measurable.sub hY.measurable).comap_le
    (ℱ.le s) (𝒢.le s)
  refine indep_of_indep_of_le_left hblock ?_
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact MeasurableSpace.comap_add_le_sup _ _

/-- Increments of an adapted process over `(s, t]` and `(u, v]` are independent whenever
`s ≤ u`, `t ≤ u`, and `X v - X u` is independent of `ℱ u`. -/
theorem indepFun_sub_sub [Sub E] [MeasurableSub₂ E] (hX : Adapted ℱ X) {s t u v : ι}
    (hsu : s ≤ u) (htu : t ≤ u)
    (hindep : Indep (.comap (X v - X u) inferInstance) (ℱ u) μ) :
    IndepFun (X t - X s) (X v - X u) μ :=
  (IndepFun_iff_Indep _ _ _).mpr <| indep_of_indep_of_le_left hindep.symm
    ((hX.measurable_le htu).sub (hX.measurable_le hsu)).comap_le

/-- A process adapted to `ℱ` whose increments `X t - X s`, `s ≤ t`, are independent of `ℱ s` has
independent increments. -/
theorem hasIndepIncrements [Sub E] [MeasurableSub₂ E] [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hindep : ∀ ⦃s t : ι⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) μ) :
    HasIndepIncrements X μ := by
  classical
  intro n t ht
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S B hB
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S haS ih =>
    -- The increments with index below `a` are known at the start of the `a`-th increment.
    have hpast : MeasurableSet[ℱ (t a.castSucc)]
        (⋂ i ∈ S, (fun ω ↦ X (t i.succ) ω - X (t i.castSucc) ω) ⁻¹' B i) :=
      Finset.measurableSet_biInter S fun i hi ↦
        (((hX _).sub (hX.measurable_le (ht i.castSucc_le_succ))).mono
          (ℱ.mono (ht (Fin.succ_le_castSucc_iff.2 (haS i hi)))) le_rfl)
          (hB i (Finset.mem_insert_of_mem hi))
    rw [Finset.set_biInter_insert, Finset.prod_insert fun h ↦ lt_irrefl a (haS a h),
      ← ih fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)]
    exact (Indep_iff _ _ _).1 (hindep (ht a.castSucc_le_succ)) _ _
      ⟨B a, hB a (Finset.mem_insert_self a S), rfl⟩ hpast

end MeasureTheory.Adapted

namespace MeasureTheory.Adapted

open ProbabilityTheory

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  {ℱ : Filtration ι mΩ} [MeasurableSpace E] [AddGroup E] [MeasurableSub₂ E]
  [IsZeroOrProbabilityMeasure μ] {X : ι → Ω → E}

/-- If the increments of an adapted process are independent of the past, then for every finite
set `J` of times after `s`, the increments `X t - X s`, `t ∈ J`, jointly generate a sigma-algebra
independent of `ℱ s`. -/
theorem indep_biSup_comap_sub (hX : Adapted ℱ X)
    (hindep : ∀ ⦃s t : ι⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) μ)
    (J : Finset ι) {s : ι} (hJ : ∀ t ∈ J, s ≤ t) :
    Indep (⨆ t ∈ J, .comap (X t - X s) inferInstance) (ℱ s) μ := by
  classical
  have : MeasurableAdd₂ E := TauCeti.measurableAdd₂_of_measurableSub₂
  induction J using Finset.induction_on_min generalizing s with
  | empty => simpa using indep_bot_left (ℱ s)
  | insert a S hlt ih =>
    have hsa : s ≤ a := hJ a (Finset.mem_insert_self a S)
    -- Increments after `a` are measured from `a`; they are independent of `ℱ a`.
    have hm₁ : MeasurableSpace.comap (X a - X s) inferInstance ≤ ℱ a :=
      ((hX a).sub (hX.measurable_le hsa)).comap_le
    have hm₂ : (⨆ t ∈ S, MeasurableSpace.comap (X t - X a) inferInstance) ≤ mΩ :=
      iSup₂_le fun _ _ ↦ (hX.measurable.sub hX.measurable).comap_le
    have h₂ := indep_of_indep_of_le_right (ih (fun t ht ↦ (hlt t ht).le))
      (sup_le hm₁ (ℱ.mono hsa))
    have hsup := (hindep hsa).sup_left h₂ (hm₁.trans (ℱ.le a)) hm₂ (ℱ.le s)
    refine indep_of_indep_of_le_left hsup ?_
    rw [Finset.iSup_insert]
    refine sup_le le_sup_left (iSup₂_le fun t ht ↦ ?_)
    rw [← sub_add_sub_cancel (X t) (X a) (X s)]
    have hle := le_iSup₂
      (f := fun t (_ : t ∈ S) ↦ MeasurableSpace.comap (X t - X a) inferInstance) t ht
    exact (MeasurableSpace.comap_add_le_sup _ _).trans (sup_le (hle.trans le_sup_right) le_sup_left)

/-- If the increments of an adapted process are independent of the past, then the whole future
increment process `(X t - X s)_{t ≥ s}` is independent of `ℱ s`. -/
theorem indep_comap_sub_Ici (hX : Adapted ℱ X)
    (hindep : ∀ ⦃s t : ι⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) μ) (s : ι) :
    Indep (.comap (fun ω (t : Set.Ici s) ↦ X t ω - X s ω) inferInstance) (ℱ s) μ := by
  classical
  rw [MeasurableSpace.comap_process_pi, iSup_eq_iSup_finset]
  refine indep_iSup_of_monotone (fun J ↦ ?_) (fun J ↦ ?_) (ℱ.le s)
    (fun _ _ h ↦ iSup_le_iSup_of_subset h)
  · refine indep_of_indep_of_le_left
      (hX.indep_biSup_comap_sub hindep (J.map (Function.Embedding.subtype _))
        (s := s) (by simp +contextual)) ?_
    exact iSup₂_le fun t ht ↦
      le_iSup₂_of_le (t : ι) (Finset.mem_map_of_mem _ ht) le_rfl
  · exact iSup₂_le fun _ _ ↦ (hX.measurable.sub hX.measurable).comap_le

/-- On a canonically ordered additive index type, if the increments of an adapted process are
independent of the past, then the shifted increment process `t ↦ X (s + t) - X s` is
independent of `ℱ s`. -/
theorem indep_comap_shift_sub [Add ι] [CanonicallyOrderedAdd ι] (hX : Adapted ℱ X)
    (hindep : ∀ ⦃s t : ι⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) μ) (s : ι) :
    Indep (.comap (fun ω t ↦ X (s + t) ω - X s ω) inferInstance) (ℱ s) μ := by
  refine indep_of_indep_of_le_left (hX.indep_comap_sub_Ici hindep s) ?_
  have hcomp : (fun ω t ↦ X (s + t) ω - X s ω) =
      (fun (f : Set.Ici s → E) t ↦ f ⟨s + t, le_self_add⟩) ∘
        fun ω (u : Set.Ici s) ↦ X u ω - X s ω := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.of_eval fun t ↦ measurable_pi_apply _).comap_le

/-- If the increments of an adapted process are independent of `ℱ` and at time `s` there exists a
sequence `u n > s` converging to `s` along which `X (u n)` converges to `X s` almost surely, then
the increment `X t - X s` (`s ≤ t`) is independent of the right-continuous past `ℱ.rightCont s`.
No pathwise right-continuity hypothesis is needed. -/
theorem indep_comap_sub_rightCont [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E]
    [ContinuousSub E] [BorelSpace E] [HasOuterApproxClosed E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hindep : ∀ ⦃s t : ι⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) μ)
    {s t : ι} (hst : s ≤ t)
    (hlim : ∃ u : ℕ → ι, (∀ n, s < u n) ∧ Tendsto u atTop (𝓝 s) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (X s ω))) :
    Indep (.comap (X t - X s) inferInstance) (ℱ.rightCont s) μ := by
  rcases hst.eq_or_lt with rfl | hst
  · have hzero : X s - X s = fun _ ↦ (0 : E) := funext fun _ ↦ sub_self _
    rw [hzero, MeasurableSpace.comap_const]
    exact indep_bot_left (ℱ.rightCont s)
  · obtain ⟨u, hsu, hutend, hae⟩ := hlim
    let v : ℕ → ι := fun n ↦ min t (u n)
    have hind (n : ℕ) : Indep (ℱ.rightCont s) (.comap (X t - X (v n)) inferInstance) μ :=
      indep_of_indep_of_le_left (hindep (min_le_left t (u n))).symm
        (ℱ.rightCont_le_of_lt (lt_min hst (hsu n)))
    have hev : ∀ᶠ n in atTop, v n = u n :=
      (hutend.eventually (gt_mem_nhds hst)).mono fun _ hn ↦ min_eq_right hn.le
    refine (indep_comap_of_ae_tendsto (ℱ.rightCont.le s)
      (fun n ↦ (hX.measurable.sub hX.measurable).aemeasurable)
      (hX.measurable.sub hX.measurable).aemeasurable hind ?_).symm
    filter_upwards [hae] with ω hω
    exact tendsto_const_nhds.sub (hω.congr' (hev.mono fun _ hn ↦ by rw [← hn]))

section RightCont

open Filter Set
open scoped Topology

private lemma indep_rightCont_pi_sub_of_lt (hX : Adapted ℱ X)
    (hindep : ∀ ⦃s t : ι⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) μ)
    {s u : ι} (hsu : s < u) (I : Finset (Ioi s)) (hu : ∀ t ∈ I, u ≤ (t : ι)) :
    Indep (.comap (fun ω (t : I) ↦ X (t : ι) ω - X u ω) inferInstance) (ℱ.rightCont s) μ := by
  classical
  have hJ := hX.indep_biSup_comap_sub hindep (I.image Subtype.val) (s := u)
    (by simpa using fun t ht ↦ hu t ht)
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hJ ?_)
    (ℱ.rightCont_le_of_lt hsu)
  rw [MeasurableSpace.comap_process_pi]
  exact iSup_le fun t ↦
    le_iSup₂_of_le (t : ι) (Finset.mem_image_of_mem Subtype.val t.property) le_rfl

variable [TopologicalSpace ι] [OrderTopology ι] [DenselyOrdered ι] [FirstCountableTopology ι]
  [TopologicalSpace E] [BorelSpace E] [HasOuterApproxClosed E] [ContinuousSub E]

/-- If an adapted process on a densely ordered first-countable time index into a Borel additive
group with outer closed approximation and continuous subtraction has increments independent of the
past and is almost surely right-continuous at `s`, then the strict future increment process
`(X t - X s)_{t > s}` is independent of `ℱ.rightCont s`. -/
theorem indep_comap_sub_Ioi_rightCont (hX : Adapted ℱ X)
    (hindep : ∀ ⦃s t : ι⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) μ) {s : ι}
    (hcont : ∀ᵐ ω ∂μ, ContinuousWithinAt (X · ω) (Ioi s) s) :
    Indep (.comap (fun ω (t : Ioi s) ↦ X t ω - X s ω) inferInstance) (ℱ.rightCont s) μ := by
  classical
  rw [MeasurableSpace.comap_process_pi, iSup_eq_iSup_finset]
  refine indep_iSup_of_monotone (fun I ↦ ?_) (fun _ ↦ ?_) (ℱ.rightCont.le s)
    (fun _ _ h ↦ iSup_le_iSup_of_subset h)
  · rcases I.eq_empty_or_nonempty with rfl | hne
    · simpa using indep_bot_left (ℱ.rightCont s)
    · obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto' (I.min' hne).property
      have hu' : Tendsto u atTop (𝓝[>] s) :=
        tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n ↦ (hu n).1⟩
      have hfin := (indep_comap_process_of_ae_tendsto
        (X := fun n (t : I) ω ↦ X (t : ι) ω - X (u n) ω)
        (Y := fun (t : I) ω ↦ X (t : ι) ω - X s ω) (ℱ.rightCont.le s)
        (fun _ ↦ .of_forall fun _ ↦ (hX.measurable.sub hX.measurable).aemeasurable)
        (fun _ ↦ (hX.measurable.sub hX.measurable).aemeasurable)
        (.of_forall fun n ↦ (indep_rightCont_pi_sub_of_lt hX hindep (hu n).1 I fun t ht ↦
          (hu n).2.le.trans (I.min'_le t ht)).symm)
        (fun _ ↦ hcont.mono fun ω hω ↦ tendsto_const_nhds.sub (hω.tendsto.comp hu'))).symm
      simpa only [MeasurableSpace.comap_process_pi, iSup_subtype'] using hfin
  · exact iSup₂_le fun _ _ ↦ (hX.measurable.sub hX.measurable).comap_le

/-- If an adapted process on a densely ordered first-countable time index into a Borel additive
group with outer closed approximation and continuous subtraction has increments independent of the
past and is almost surely right-continuous at `s`, then the future increment process
`(X t - X s)_{t ≥ s}` is independent of `ℱ.rightCont s`. -/
theorem indep_comap_sub_Ici_rightCont (hX : Adapted ℱ X)
    (hindep : ∀ ⦃s t : ι⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) μ) {s : ι}
    (hcont : ∀ᵐ ω ∂μ, ContinuousWithinAt (X · ω) (Ioi s) s) :
    Indep (.comap (fun ω (t : Ici s) ↦ X t ω - X s ω) inferInstance) (ℱ.rightCont s) μ := by
  classical
  refine indep_of_indep_of_le_left (hX.indep_comap_sub_Ioi_rightCont hindep hcont) ?_
  have hcomp : (fun ω (t : Ici s) ↦ X t ω - X s ω) =
      (fun (f : Ioi s → E) (t : Ici s) ↦
        if ht : s < (t : ι) then f ⟨t, ht⟩ else 0) ∘
        fun ω (u : Ioi s) ↦ X u ω - X s ω := by
    ext ω ⟨t, ht⟩
    dsimp only [Function.comp_apply]
    split_ifs with hlt
    · rfl
    · simp [le_antisymm (not_lt.1 hlt) ht]
  rw [hcomp, ← MeasurableSpace.comap_comp]
  refine MeasurableSpace.comap_mono (Measurable.of_eval fun t ↦ ?_).comap_le
  by_cases ht : s < (t : ι)
  · simpa [ht] using measurable_pi_apply (⟨t, ht⟩ : Ioi s)
  · simp [ht]

/-- On a densely ordered first-countable canonically ordered additive index type, if an adapted
process into a Borel additive group with outer closed approximation and continuous subtraction has
increments independent of the past and is almost surely right-continuous at `s`, then the shifted
increment process `t ↦ X (s + t) - X s` is independent of `ℱ.rightCont s`. -/
theorem indep_comap_shift_sub_rightCont [Add ι] [CanonicallyOrderedAdd ι] (hX : Adapted ℱ X)
    (hindep : ∀ ⦃s t : ι⦄, s ≤ t → Indep (.comap (X t - X s) inferInstance) (ℱ s) μ) {s : ι}
    (hcont : ∀ᵐ ω ∂μ, ContinuousWithinAt (X · ω) (Ioi s) s) :
    Indep (.comap (fun ω t ↦ X (s + t) ω - X s ω) inferInstance) (ℱ.rightCont s) μ := by
  refine indep_of_indep_of_le_left (hX.indep_comap_sub_Ici_rightCont hindep hcont) ?_
  have hcomp : (fun ω t ↦ X (s + t) ω - X s ω) =
      (fun (f : Ici s → E) t ↦ f ⟨s + t, le_self_add⟩) ∘
        fun ω (u : Ici s) ↦ X u ω - X s ω := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.of_eval fun t ↦ measurable_pi_apply _).comap_le

end RightCont

end MeasureTheory.Adapted

/-! ### Values independent of the preceding level in discrete time -/

namespace MeasureTheory.Adapted

open ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  [MeasurableSpace E] {X : ℕ → Ω → E} {n : ℕ}

/-- Let `X` be adapted to a filtration `ℱ` indexed by `ℕ`, with each value `X (i + 1)`,
`i + 1 < n`, independent of the preceding level `ℱ i`. Then an event `A` of `ℱ m` and events
`X j ∈ B j` at distinct times `m < j < n` are independent: the measure of their intersection is the
product of their measures. -/
theorem measure_inter_biInter_preimage_eq_mul_prod (hX : Adapted ℱ X)
    (hindep : ∀ i, i + 1 < n → Indep (MeasurableSpace.comap (X (i + 1)) inferInstance) (ℱ i) μ)
    {m : ℕ} {A : Set Ω} (hA : MeasurableSet[ℱ m] A) {t : Finset ℕ} (ht : ∀ j ∈ t, m < j ∧ j < n)
    {B : ℕ → Set E} (hB : ∀ j ∈ t, MeasurableSet (B j)) :
    μ (A ∩ ⋂ j ∈ t, X j ⁻¹' B j) = μ A * ∏ j ∈ t, μ (X j ⁻¹' B j) := by
  classical
  induction t using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    -- The latest time `a = b + 1` is independent of everything before it, which lies in `ℱ b`.
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by have := ht a (s.mem_insert_self a); omega⟩
    have hmeas : MeasurableSet[ℱ b] (A ∩ ⋂ j ∈ s, X j ⁻¹' B j) := by
      refine (ℱ.mono (by have := ht _ (s.mem_insert_self _); omega) _ hA).inter
        (Finset.measurableSet_biInter _ fun j hj ↦ ?_)
      exact ℱ.mono (Nat.lt_succ_iff.1 (hlt j hj)) _ (hX j (hB j (Finset.mem_insert_of_mem hj)))
    rw [Finset.set_biInter_insert, Set.inter_left_comm,
      (Indep_iff _ _ μ).1 (hindep b (ht _ (s.mem_insert_self _)).2) _ _
        (comap_measurable (X (b + 1)) (hB _ (s.mem_insert_self _))) hmeas,
      ih (fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hB j (Finset.mem_insert_of_mem hj)),
      Finset.prod_insert fun h ↦ (hlt _ h).false]
    ring

/-- Let `X` be adapted to a filtration `ℱ` indexed by `ℕ`, with each value `X (i + 1)`,
`i + 1 < n`, independent of the preceding level `ℱ i`. Then for a probability measure the events
`X j ∈ B j` at distinct times `j < n` are independent: the measure of their intersection is the
product of their measures. -/
theorem measure_biInter_preimage_eq_prod [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hindep : ∀ i, i + 1 < n → Indep (MeasurableSpace.comap (X (i + 1)) inferInstance) (ℱ i) μ)
    {t : Finset ℕ} (ht : ∀ j ∈ t, j < n) {B : ℕ → Set E} (hB : ∀ j ∈ t, MeasurableSet (B j)) :
    μ (⋂ j ∈ t, X j ⁻¹' B j) = ∏ j ∈ t, μ (X j ⁻¹' B j) := by
  classical
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simp
  -- Split off the earliest time, an event of `ℱ` at that time.
  have hmin := t.min'_mem hne
  rw [← Finset.insert_erase hmin, Finset.set_biInter_insert,
    Finset.prod_insert (Finset.notMem_erase _ _)]
  exact hX.measure_inter_biInter_preimage_eq_mul_prod hindep (hX _ (hB _ hmin))
    (fun j hj ↦ ⟨t.min'_lt_of_mem_erase_min' hne hj, ht j (Finset.mem_of_mem_erase hj)⟩)
    fun j hj ↦ hB j (Finset.mem_of_mem_erase hj)

end MeasureTheory.Adapted

namespace ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [TopologicalSpace E]
  [TopologicalSpace.MetrizableSpace E] [MeasurableSpace E] [BorelSpace E] {f : ℕ → Ω → E}
  {n i j : ℕ}

/-- If `f 0, …, f (n - 1)` are independent, then for every time `i` the values `f k`, `i < k < n`,
are jointly independent of the natural filtration of `f` at time `i`. -/
theorem iIndepFun.indep_iSup_comap_natural (hf : ∀ k, StronglyMeasurable (f k))
    (hfi : iIndepFun (fun k : Fin n ↦ f k) μ) (i : ℕ) :
    Indep (⨆ (k : Fin n) (_ : i < k), MeasurableSpace.comap (f k) inferInstance)
      (Filtration.natural f hf i) μ := by
  have := hfi.isProbabilityMeasure
  rcases le_or_gt n i with hni | hin
  · -- There is no value after time `i`.
    have hbot : ⨆ (k : Fin n) (_ : i < k), MeasurableSpace.comap (f k) inferInstance = ⊥ :=
      iSup₂_eq_bot.2 fun k hk ↦ by omega
    rw [hbot]
    exact indep_bot_left _
  -- Before time `n`, restrict the filtration to the times in `Fin n`.
  have h := TauCeti.indep_iSup_comap_of_iIndepFun
    (F := (Filtration.natural f hf).comp Fin.val_strictMono.monotone)
    (fun k ↦ (hf k).measurable) hfi (fun k ↦ ?_) Set.univ ⟨i, hin⟩
  · simpa only [Set.mem_univ, iSup_pos, Fin.lt_def, Filtration.comp_apply] using h
  · rw [Filtration.comp_apply]
    exact iSup₂_le fun j hj ↦ le_iSup₂_of_le (⟨j, hj.trans_lt k.isLt⟩ : Fin n) hj le_rfl

/-- If `f 0, …, f (n - 1)` are independent, then each `f j`, `j < n`, is independent of the
natural filtration of `f` at every earlier time `i`. This is
`ProbabilityTheory.iIndepFun.indep_comap_natural_of_lt` for a family that is only known to be
independent up to time `n`, which supplies the hypothesis of
`MeasureTheory.Adapted.measure_inter_biInter_preimage_eq_mul_prod` for the natural filtration. -/
theorem iIndepFun.indep_comap_natural_of_lt_of_lt (hf : ∀ k, StronglyMeasurable (f k))
    (hfi : iIndepFun (fun k : Fin n ↦ f k) μ) (hij : i < j) (hj : j < n) :
    Indep (MeasurableSpace.comap (f j) inferInstance) (Filtration.natural f hf i) μ :=
  indep_of_indep_of_le_left (hfi.indep_iSup_comap_natural hf i)
    (le_iSup₂_of_le (⟨j, hj⟩ : Fin n) hij le_rfl)

end ProbabilityTheory
