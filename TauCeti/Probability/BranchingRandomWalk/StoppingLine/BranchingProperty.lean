/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BranchingRandomWalk.StoppingLine.Basic
import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure

/-!
# The branching property along a stopping line

Let `B` be a first-entry rule. The observation at its stopping line hides the family at every
address having a line member as a prefix, the members included. This file shows that, given the
observation, the fields rooted at the members of the line are independent copies of the field.

For a set `D` of addresses, consider the event that all of `D` lies on the line. On this event
the observation and the event itself only read the families at the addresses with no prefix in
`D`, since the subtrees rooted at `D` are masked. Under the field law these families are
independent of the subtrees rooted at `D`, which are independent copies of the field when no
member of `D` is a prefix of another; otherwise the event is empty, a line being an antichain.
Hence, for `A` in the observed σ-algebra, the image of the field law restricted to
`A ∩ {D ⊆ line}` under the subtree fields at `D` is `P(A ∩ {D ⊆ line})` times the product of
copies of the field law. The set `D` may be infinite.

The line is a random and possibly infinite set, so the property is mostly used through sums and
products over its members. For nonnegative functions `g u` of the observation and of a field, the
subtree field at each member may be replaced by an independent copy in

* the expected sum `∑ u ∈ line, g u ω (subtree ω u)`, and
* the expected product `∏ u ∈ line, g u ω (subtree ω u)`, when the factors are at most one.

Here `g u` may depend on the whole observation, in particular on the ancestral path of `u`, hence
on the time and position at which the branch is stopped. The product over an infinite line is the
infimum of its finite partial products. At a fixed generation, sums are treated in
`TauCeti.Probability.BranchingRandomWalk.BranchingProperty`, for functions of the ancestral path
and events that read only the families below that generation; the observation at the line contains
more, as it also shows the families below absent addresses.

## Main statements

* `TauCeti.BranchingRandomWalk.fieldLaw_restrict_map_subtree_stoppingLine`: the joint law of the
  subtree fields at a set of addresses on the event that they all lie on the line.
* `TauCeti.BranchingRandomWalk.fieldLaw_restrict_map_prodMk_subtree_stoppingLine`: the same,
  jointly with an observable of the stopped field.
* `TauCeti.BranchingRandomWalk.setLIntegral_subset_stoppingLine_subtree`: the corresponding rule
  for integrals.
* `TauCeti.BranchingRandomWalk.setLIntegral_tsum_stoppingLine_subtree`,
  `TauCeti.BranchingRandomWalk.setLIntegral_tprod_stoppingLine_subtree`: the branching property
  for sums and for products over the line.

## References

* J. D. Biggins and A. E. Kyprianou, *Measure change in multitype branching*,
  Adv. in Appl. Probab. 36 (2004), §6 (very simple lines).
* B. Chauvin, *Product martingales and stopping lines for branching Brownian motion*,
  Ann. Probab. 19 (1991), 1195–1205 (the branching property along a stopping line).
-/

public section

open MeasureTheory Set Function Filter Topology
open scoped ENNReal

namespace TauCeti.BranchingRandomWalk

variable (B : FirstEntryRule ℝ) {ω ω' : Environment} {D : Set Address}

/-! ### Events on which prescribed addresses are on the line -/

/-- The event that all of `D` lies on the line is known from the observation. -/
theorem measurableSet_subset_stoppingLine_stoppedMeasurableSpace (D : Set Address) :
    MeasurableSet[stoppedMeasurableSpace B] {ω | D ⊆ stoppingLine B ω} := by
  simp only [subset_def, ofPred_forall]
  exact MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_mem_stoppingLine_stoppedMeasurableSpace B u

/-- Changing the families only at addresses having a prefix in `D` leaves `D` on the line. -/
theorem subset_stoppingLine_of_forall_not_prefix (hD : D ⊆ stoppingLine B ω)
    (h : ∀ v, (∀ u ∈ D, ¬ u <+: v) → ω v = ω' v) : D ⊆ stoppingLine B ω' := by
  refine fun u hu ↦ (mem_stoppingLine_congr B fun k hk ↦ h _ fun w hw hwk ↦ ?_).1 (hD hu)
  exact ((mem_stoppingLine_iff_stoppedObservation B).1 (hD hu)).2 k hk
    ((stoppedObservation_eq_none_iff B).2 ⟨w, hD hw, hwk⟩)

/-- When `D` is on the line, the observation does not read the families at the addresses having
a prefix in `D`. -/
theorem stoppedObservation_eq_of_forall_not_prefix (hD : D ⊆ stoppingLine B ω)
    (h : ∀ v, (∀ u ∈ D, ¬ u <+: v) → ω v = ω' v) :
    stoppedObservation B ω = stoppedObservation B ω' := by
  have hD' := subset_stoppingLine_of_forall_not_prefix B hD h
  funext v
  by_cases hv : ∃ u ∈ D, u <+: v
  · obtain ⟨u, hu, huv⟩ := hv
    rw [(stoppedObservation_eq_none_iff B).2 ⟨u, hD hu, huv⟩,
      (stoppedObservation_eq_none_iff B).2 ⟨u, hD' hu, huv⟩]
  · exact stoppedObservation_congr B fun k _ ↦
      h _ fun u hu huk ↦ hv ⟨u, hu, huk.trans (List.take_prefix k v)⟩

/-- An observed event on which all of `D` lies on the line only reads the families at the
addresses with no prefix in `D`. -/
theorem measurableSet_inter_subset_stoppingLine_cylinderEvents {A : Set Environment}
    (hA : MeasurableSet[stoppedMeasurableSpace B] A) (D : Set Address) :
    MeasurableSet[cylinderEvents {v : Address | ∀ u ∈ D, ¬ u <+: v}]
      (A ∩ {ω | D ⊆ stoppingLine B ω}) := by
  refine TauCeti.MeasureTheory.measurableSet_cylinderEvents_iff_dependsOn.2
    ⟨stoppedMeasurableSpace_le B _
      (hA.inter (measurableSet_subset_stoppingLine_stoppedMeasurableSpace B D)), ?_⟩
  rw [stoppedMeasurableSpace_def] at hA
  obtain ⟨S, -, rfl⟩ := hA
  have key {ω ω' : Environment} (h : ∀ v, (∀ u ∈ D, ¬ u <+: v) → ω v = ω' v)
      (hω : ω ∈ stoppedObservation B ⁻¹' S ∩ {ω | D ⊆ stoppingLine B ω}) :
      ω' ∈ stoppedObservation B ⁻¹' S ∩ {ω | D ⊆ stoppingLine B ω} := by
    refine ⟨?_, subset_stoppingLine_of_forall_not_prefix B hω.2 h⟩
    rw [mem_preimage, ← stoppedObservation_eq_of_forall_not_prefix B hω.2 h]
    exact hω.1
  exact fun ω ω' h ↦ propext ⟨key h, key fun v hv ↦ (h v hv).symm⟩

/-! ### The joint law of the subtree fields -/

variable (L : Measure Family)

/-- **The branching property along a stopping line.** Let `A` be an event of the observation at
the line and `D` a set of addresses. The image of the field law, restricted to the part of `A`
where all of `D` lies on the line, under the subtree fields at `D` is the mass of this event times
the product of copies of the field law. If some member of `D` is a strict prefix of another, both
sides are zero. -/
theorem fieldLaw_restrict_map_subtree_stoppingLine {A : Set Environment}
    (hA : MeasurableSet[stoppedMeasurableSpace B] A) (D : Set Address) :
    ((fieldLaw L).restrict (A ∩ {ω | D ⊆ stoppingLine B ω})).map
        (fun ω (u : D) ↦ subtree ω u) =
      fieldLaw L (A ∩ {ω | D ⊆ stoppingLine B ω}) •
        Measure.infinitePi fun _ : D ↦ fieldLaw L := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  by_cases hD : IsAntichain (· <+: ·) D
  swap
  · have hempty : {ω | D ⊆ stoppingLine B ω} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω ↦ hD ((isAntichain_stoppingLine B ω).subset hω)
    simp [hempty]
  set T : Set Address := {v | ∀ u ∈ D, ¬ u <+: v}
  have hS : Measurable fun (ω : Environment) (u : D) ↦ subtree ω u :=
    measurable_pi_iff.2 fun u ↦ measurable_subtree u.val
  -- The families outside the subtrees rooted at `D` are independent of these subtrees, which are
  -- independent copies of the field.
  have hjoint : (fieldLaw L).map (fun ω ↦ (T.domRestrict ω, fun u : D ↦ subtree ω u)) =
      ((fieldLaw L).map T.domRestrict).prod (Measure.infinitePi fun _ : D ↦ fieldLaw L) := by
    have h := TauCeti.Probability.infinitePi_map_pair_append (fun _ ↦ L)
      (e := fun a : T ↦ a.val) (g := fun u : D ↦ u.val)
      (fun u u' h ↦ Subtype.ext (hD.eq u.property u'.property h))
      fun a u h ↦ a.property u u.property h
    simp only [← fieldLaw_def, ← subtree_apply] at h
    exact h
  have hE := measurableSet_inter_subset_stoppingLine_cylinderEvents B hA D
  rw [TauCeti.MeasureTheory.cylinderEvents_eq_comap_domRestrict] at hE
  obtain ⟨C, hC, hCE⟩ := hE
  have hT : Measurable (T.domRestrict : Environment → T → Family) := by fun_prop
  rw [← hCE]
  ext V hV
  rw [Measure.map_apply hS hV, Measure.restrict_apply (hS hV), smul_apply, smul_eq_mul,
    ← Measure.map_apply hT hC, ← Measure.prod_prod, ← hjoint,
    Measure.map_apply (hT.prodMk hS) (hC.prod hV), mk_preimage_prod, inter_comm]

/-- On the event that all of `D` lies on the line, an observable of the stopped field and the
subtree fields at `D` are independent, and the subtree fields are independent copies of the
field. -/
theorem fieldLaw_restrict_map_prodMk_subtree_stoppingLine {β : Type*} [MeasurableSpace β]
    {A : Set Environment} (hA : MeasurableSet[stoppedMeasurableSpace B] A) (D : Set Address)
    {Z : Environment → β} (hZ : Measurable[stoppedMeasurableSpace B] Z) :
    ((fieldLaw L).restrict (A ∩ {ω | D ⊆ stoppingLine B ω})).map
        (fun ω ↦ (Z ω, fun u : D ↦ subtree ω u)) =
      (((fieldLaw L).restrict (A ∩ {ω | D ⊆ stoppingLine B ω})).map Z).prod
        (Measure.infinitePi fun _ : D ↦ fieldLaw L) := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  have hZ' : Measurable Z := hZ.mono (stoppedMeasurableSpace_le B) le_rfl
  have hS : Measurable fun (ω : Environment) (u : D) ↦ subtree ω u :=
    measurable_pi_iff.2 fun u ↦ measurable_subtree u.val
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have h := congrArg (· t) (fieldLaw_restrict_map_subtree_stoppingLine B L ((hZ hs).inter hA) D)
  simp only [smul_apply, smul_eq_mul] at h
  rw [Measure.map_apply hS ht, Measure.restrict_apply (hS ht), inter_assoc] at h
  rw [Measure.map_apply (hZ'.prodMk hS) (hs.prod ht), Measure.map_apply hZ' hs,
    Measure.restrict_apply (hZ' hs), ← h, mk_preimage_prod,
    Measure.restrict_apply ((hZ' hs).inter (hS ht))]
  congr 1
  ac_rfl

/-! ### Integrals over the line -/

/-- Integration of an observable of the stopped field and of the subtree fields at `D`, on an
observed event where all of `D` lies on the line: the subtree fields may be replaced by independent
copies of the field. -/
theorem setLIntegral_subset_stoppingLine_subtree {A : Set Environment}
    (hA : MeasurableSet[stoppedMeasurableSpace B] A) (D : Set Address)
    {G : Environment → (D → Environment) → ℝ≥0∞}
    (hG : Measurable[(stoppedMeasurableSpace B).prod inferInstance] (uncurry G)) :
    ∫⁻ ω in A ∩ {ω | D ⊆ stoppingLine B ω}, G ω (fun u ↦ subtree ω u) ∂fieldLaw L =
      ∫⁻ ω in A ∩ {ω | D ⊆ stoppingLine B ω},
        ∫⁻ η, G ω η ∂Measure.infinitePi (fun _ : D ↦ fieldLaw L) ∂fieldLaw L := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  have hS : Measurable fun (ω : Environment) (u : D) ↦ subtree ω u :=
    measurable_pi_iff.2 fun u ↦ measurable_subtree u.val
  -- The statement for an observable `Z` of the stopped field in an arbitrary measurable space. It
  -- is applied to the identity into the field carrying the observed σ-algebra.
  have key {β : Type} [MeasurableSpace β] {Z : Environment → β}
      (hZ : Measurable[stoppedMeasurableSpace B] Z) {G : β → (D → Environment) → ℝ≥0∞}
      (hG : Measurable (uncurry G)) :
      ∫⁻ ω in A ∩ {ω | D ⊆ stoppingLine B ω}, G (Z ω) (fun u ↦ subtree ω u) ∂fieldLaw L =
        ∫⁻ ω in A ∩ {ω | D ⊆ stoppingLine B ω},
          ∫⁻ η, G (Z ω) η ∂Measure.infinitePi (fun _ : D ↦ fieldLaw L) ∂fieldLaw L := by
    have hZ' : Measurable Z := hZ.mono (stoppedMeasurableSpace_le B) le_rfl
    have h := lintegral_map (μ := (fieldLaw L).restrict (A ∩ {ω | D ⊆ stoppingLine B ω})) hG
      (hZ'.prodMk hS)
    rw [fieldLaw_restrict_map_prodMk_subtree_stoppingLine B L hA D hZ,
      lintegral_prod _ hG.aemeasurable, lintegral_map hG.lintegral_prod_right' hZ'] at h
    exact h.symm
  exact @key Environment (stoppedMeasurableSpace B) id measurable_id G hG

/-- Integration of an observable of the stopped field and of the field rooted at `u`, on an observed
event where `u` lies on the line: the subtree field may be replaced by an independent copy of the
field. -/
theorem setLIntegral_mem_stoppingLine_subtree {A : Set Environment}
    (hA : MeasurableSet[stoppedMeasurableSpace B] A) (u : Address)
    {g : Environment → Environment → ℝ≥0∞}
    (hg : Measurable[(stoppedMeasurableSpace B).prod inferInstance] (uncurry g)) :
    ∫⁻ ω in A ∩ {ω | u ∈ stoppingLine B ω}, g ω (subtree ω u) ∂fieldLaw L =
      ∫⁻ ω in A ∩ {ω | u ∈ stoppingLine B ω}, ∫⁻ η, g ω η ∂fieldLaw L ∂fieldLaw L := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  have hev : Measurable fun η : ({u} : Set Address) → Environment ↦ η ⟨u, rfl⟩ :=
    measurable_pi_apply _
  have h := setLIntegral_subset_stoppingLine_subtree B L hA {u} (G := fun ω η ↦ g ω (η ⟨u, rfl⟩))
    (hg.comp ((@measurable_fst _ _ (stoppedMeasurableSpace B) _).prodMk
      (hev.comp (@measurable_snd _ _ (stoppedMeasurableSpace B) _))))
  simp only [singleton_subset_iff] at h
  rw [h]
  refine lintegral_congr fun ω ↦ ?_
  exact (measurePreserving_eval_infinitePi (fun _ : ({u} : Set Address) ↦ fieldLaw L)
    ⟨u, rfl⟩).lintegral_comp (hg.comp (@measurable_prodMk_left _ _ (stoppedMeasurableSpace B) _ ω))

section Line

variable {A : Set Environment} {g : Address → Environment → Environment → ℝ≥0∞}

/-- A function of the stopped field and of a fresh field is a measurable function of the field when
the subtree field at `u` is substituted for the fresh one. -/
private theorem measurable_comp_subtree {u : Address}
    (hg : Measurable[(stoppedMeasurableSpace B).prod inferInstance] (uncurry (g u))) :
    Measurable fun ω ↦ g u ω (subtree ω u) :=
  hg.comp ((measurable_id'' (stoppedMeasurableSpace_le B)).prodMk (measurable_subtree u))

/-- Averaging over the fresh field gives an observable of the stopped field. -/
private theorem measurable_lintegral_fieldLaw {u : Address}
    (hg : Measurable[(stoppedMeasurableSpace B).prod inferInstance] (uncurry (g u))) :
    Measurable fun ω ↦ ∫⁻ η, g u ω η ∂fieldLaw L := by
  by_cases hL : IsProbabilityMeasure L
  · exact (@Measurable.lintegral_prod_right' _ _ (stoppedMeasurableSpace B) _ _ _ _ hg).mono
      (stoppedMeasurableSpace_le B) le_rfl
  · simp [fieldLaw_eq_zero hL]

/-- **Summing over a stopping line.** On an event of the observation at the line, the expected sum
over the members `u` of the line of a nonnegative observable of the stopped field and of the field
rooted at `u` is unchanged when each of these subtree fields is replaced by an independent copy of
the field. The line may be infinite. -/
theorem setLIntegral_tsum_stoppingLine_subtree
    (hA : MeasurableSet[stoppedMeasurableSpace B] A)
    (hg : ∀ u, Measurable[(stoppedMeasurableSpace B).prod inferInstance] (uncurry (g u))) :
    ∫⁻ ω in A, ∑' u : Address,
        (stoppingLine B ω).indicator (fun u ↦ g u ω (subtree ω u)) u ∂fieldLaw L =
      ∫⁻ ω in A, ∑' u : Address,
        (stoppingLine B ω).indicator (fun u ↦ ∫⁻ η, g u ω η ∂fieldLaw L) u ∂fieldLaw L := by
  -- The summand at `u` is an indicator of the event that `u` is on the line.
  have hterm (F : Address → Environment → ℝ≥0∞) (hF : ∀ u, Measurable (F u)) :
      ∫⁻ ω in A, ∑' u : Address, (stoppingLine B ω).indicator (fun u ↦ F u ω) u ∂fieldLaw L =
        ∑' u : Address, ∫⁻ ω in A ∩ {ω | u ∈ stoppingLine B ω}, F u ω ∂fieldLaw L := by
    have he (u : Address) : (fun ω ↦ (stoppingLine B ω).indicator (fun u ↦ F u ω) u) =
        {ω | u ∈ stoppingLine B ω}.indicator (F u) := by
      classical
      ext ω
      simp only [indicator_apply, mem_ofPred_eq]
    rw [lintegral_tsum fun u ↦ by
      rw [he u]
      exact ((hF u).indicator (measurableSet_mem_stoppingLine B u)).aemeasurable]
    refine tsum_congr fun u ↦ ?_
    rw [he u, setLIntegral_indicator (measurableSet_mem_stoppingLine B u), inter_comm]
  rw [hterm _ fun u ↦ measurable_comp_subtree B (hg u),
    hterm _ fun u ↦ measurable_lintegral_fieldLaw B L (hg u)]
  exact tsum_congr fun u ↦ setLIntegral_mem_stoppingLine_subtree B L hA u (hg u)

/-- Split the integral of a product over the members of the line in a finite set of candidates
according to whether one candidate `u` is on the line. -/
private theorem setLIntegral_prod_mul_prod_insert [DecidableEq Address]
    (hA : MeasurableSet[stoppedMeasurableSpace B] A) {D t : Finset Address} {u : Address}
    (hu : u ∉ t) (huD : u ∉ D) (F : Address → Environment → ℝ≥0∞) :
    ∫⁻ ω in A ∩ {ω | ↑D ⊆ stoppingLine B ω}, (∏ v ∈ D, F v ω) *
        ∏ v ∈ insert u t, (stoppingLine B ω).mulIndicator (fun v ↦ F v ω) v ∂fieldLaw L =
      ∫⁻ ω in A ∩ {ω | ↑(insert u D) ⊆ stoppingLine B ω}, (∏ v ∈ insert u D, F v ω) *
          ∏ v ∈ t, (stoppingLine B ω).mulIndicator (fun v ↦ F v ω) v ∂fieldLaw L +
        ∫⁻ ω in (A \ {ω | u ∈ stoppingLine B ω}) ∩ {ω | ↑D ⊆ stoppingLine B ω},
          (∏ v ∈ D, F v ω) *
            ∏ v ∈ t, (stoppingLine B ω).mulIndicator (fun v ↦ F v ω) v ∂fieldLaw L := by
  have hin : A ∩ {ω | ↑(insert u D) ⊆ stoppingLine B ω} =
      (A ∩ {ω | ↑D ⊆ stoppingLine B ω}) ∩ {ω | u ∈ stoppingLine B ω} := by
    ext ω
    simp only [Finset.coe_insert, insert_subset_iff, mem_inter_iff, mem_ofPred_eq]
    tauto
  have hout : (A \ {ω | u ∈ stoppingLine B ω}) ∩ {ω | ↑D ⊆ stoppingLine B ω} =
      (A ∩ {ω | ↑D ⊆ stoppingLine B ω}) \ {ω | u ∈ stoppingLine B ω} := by
    ext ω
    simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
    tauto
  have hE := stoppedMeasurableSpace_le B _
    (hA.inter (measurableSet_subset_stoppingLine_stoppedMeasurableSpace B D))
  have hM := measurableSet_mem_stoppingLine B u
  rw [hin, hout, ← lintegral_inter_add_sdiff _ _ hM]
  congr 1
  · refine setLIntegral_congr_fun (hE.inter hM) fun ω hω ↦ ?_
    simp only [Finset.prod_insert hu, Finset.prod_insert huD,
      mulIndicator_of_mem (show u ∈ stoppingLine B ω from hω.2)]
    ring
  · refine setLIntegral_congr_fun (hE.diff hM) fun ω hω ↦ ?_
    simp only [Finset.prod_insert hu,
      mulIndicator_of_notMem (show u ∉ stoppingLine B ω from hω.2), one_mul]

/-- The branching property for the product over the members of the line in a finite set `t` of
candidates, on an observed event where all of `D` lies on the line, with the factors at `D`
included. The candidates in `t` are moved to `D`, or found off the line, one at a time. -/
private theorem setLIntegral_prod_mul_prod_stoppingLine_subtree
    (hg : ∀ u, Measurable[(stoppedMeasurableSpace B).prod inferInstance] (uncurry (g u)))
    (t : Finset Address) : ∀ (D : Finset Address) {A : Set Environment},
      Disjoint D t → MeasurableSet[stoppedMeasurableSpace B] A →
      ∫⁻ ω in A ∩ {ω | ↑D ⊆ stoppingLine B ω}, (∏ u ∈ D, g u ω (subtree ω u)) *
          ∏ u ∈ t, (stoppingLine B ω).mulIndicator (fun u ↦ g u ω (subtree ω u)) u ∂fieldLaw L =
        ∫⁻ ω in A ∩ {ω | ↑D ⊆ stoppingLine B ω}, (∏ u ∈ D, ∫⁻ η, g u ω η ∂fieldLaw L) *
          ∏ u ∈ t, (stoppingLine B ω).mulIndicator (fun u ↦ ∫⁻ η, g u ω η ∂fieldLaw L) u
            ∂fieldLaw L := by
  classical
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  induction t using Finset.induction_on with
  | empty =>
    intro D A _ hA
    have hG : Measurable[(stoppedMeasurableSpace B).prod inferInstance]
        (uncurry fun ω (η : ↥(D : Set Address) → Environment) ↦ ∏ u : (D : Set Address),
          g u ω (η u)) := by
      refine Finset.measurable_fun_prod _ fun u _ ↦ ?_
      exact (hg u).comp ((@measurable_fst _ _ (stoppedMeasurableSpace B) _).prodMk
        ((measurable_pi_apply (X := fun _ : ↥(D : Set Address) ↦ Environment) u).comp
          (@measurable_snd _ _ (stoppedMeasurableSpace B) _)))
    have h := setLIntegral_subset_stoppingLine_subtree B L hA D hG
    simp only [Finset.prod_empty, mul_one]
    convert h using 1
    · refine lintegral_congr fun ω ↦ ?_
      exact (Finset.prod_finset_coe (fun u ↦ g u ω (subtree ω u)) D).symm
    · refine lintegral_congr fun ω ↦ ?_
      rw [Measure.infinitePi_eq_pi, TauCeti.lintegral_fintype_prod_eq_prod
        (f := fun (u : ↥(D : Set Address)) η ↦ g u ω η) _ fun u ↦
          (hg u).comp (@measurable_prodMk_left _ _ (stoppedMeasurableSpace B) _ ω)]
      exact (Finset.prod_finset_coe (fun u ↦ ∫⁻ η, g u ω η ∂fieldLaw L) D).symm
  | insert u t hu ih =>
    intro D A hD hA
    obtain ⟨huD, hDt⟩ := Finset.disjoint_insert_right.1 hD
    rw [setLIntegral_prod_mul_prod_insert B L hA hu huD,
      setLIntegral_prod_mul_prod_insert B L hA hu huD,
      ih _ (Finset.disjoint_insert_left.2 ⟨hu, hDt⟩) hA,
      ih _ hDt (hA.diff (measurableSet_mem_stoppingLine_stoppedMeasurableSpace B u))]

/-- **The branching property over a stopping line, for products.** On an event of the observation at
the line, the expected product over the members `u` of the line of an observable with values in
`[0, 1]` of the stopped field and of the field rooted at `u` is unchanged when each of these
subtree fields is replaced by an independent copy of the field. The line may be infinite, and the
product is then the infimum of its finite partial products. -/
theorem setLIntegral_tprod_stoppingLine_subtree
    (hA : MeasurableSet[stoppedMeasurableSpace B] A)
    (hg : ∀ u, Measurable[(stoppedMeasurableSpace B).prod inferInstance] (uncurry (g u)))
    (hg1 : ∀ u ω η, g u ω η ≤ 1) :
    ∫⁻ ω in A, ∏' u : Address,
        (stoppingLine B ω).mulIndicator (fun u ↦ g u ω (subtree ω u)) u ∂fieldLaw L =
      ∫⁻ ω in A, ∏' u : Address,
        (stoppingLine B ω).mulIndicator (fun u ↦ ∫⁻ η, g u ω η ∂fieldLaw L) u ∂fieldLaw L := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  -- The finite partial products decrease to the infinite product and are bounded by one.
  have hlim (F : Address → Environment → ℝ≥0∞) (hF : ∀ u, Measurable (F u))
      (hF1 : ∀ u ω, F u ω ≤ 1) :
      Tendsto (fun t : Finset Address ↦ ∫⁻ ω in A, ∏ u ∈ t,
          (stoppingLine B ω).mulIndicator (fun u ↦ F u ω) u ∂fieldLaw L) atTop
        (𝓝 (∫⁻ ω in A, ∏' u : Address,
          (stoppingLine B ω).mulIndicator (fun u ↦ F u ω) u ∂fieldLaw L)) := by
    have hle (ω : Environment) (u : Address) :
        (stoppingLine B ω).mulIndicator (fun u ↦ F u ω) u ≤ 1 :=
      mulIndicator_le_one (fun u _ ↦ hF1 u ω) u
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ 1)
      (.of_forall fun t ↦ Finset.measurable_fun_prod _ fun u _ ↦ ?_)
      (.of_forall fun t ↦ ae_of_all _ fun ω ↦ Finset.prod_le_one fun u _ ↦ hle ω u)
      (by simp) (ae_of_all _ fun ω ↦ ?_)
    · classical
      simp only [mulIndicator_apply]
      exact (hF u).ite (measurableSet_mem_stoppingLine B u) measurable_const
    · rw [ENNReal.tprod_eq_iInf_prod (hle ω)]
      exact tendsto_atTop_iInf (Finset.prod_anti_set_of_le_one (hle ω))
  refine tendsto_nhds_unique (hlim _ (fun u ↦ measurable_comp_subtree B (hg u))
    fun u ω ↦ hg1 u ω _) ((hlim _ (fun u ↦ measurable_lintegral_fieldLaw B L (hg u))
      fun u ω ↦ (lintegral_mono (hg1 u ω)).trans (by simp)).congr fun t ↦ ?_)
  simpa using (setLIntegral_prod_mul_prod_stoppingLine_subtree B L hg t ∅
    (Finset.disjoint_empty_left t) hA).symm

/-! ### Observables of the stopped paths -/

variable {F : (n : ℕ) → (Fin (n + 1) → ℝ) → Environment → ℝ≥0∞}

/-- An observable of the ancestral path of `u`, extended by zero off the line, and of a fresh field
is an observable of the stopped field and of the fresh field. -/
private theorem measurable_uncurry_indicator_path (hF : ∀ n, Measurable (uncurry (F n)))
    (u : Address) : Measurable[(stoppedMeasurableSpace B).prod inferInstance] (uncurry fun ω η ↦
      F u.length ({ω | u ∈ stoppingLine B ω}.indicator (fun ω ↦ path u.length ω u) ω) η) :=
  (hF _).comp (((measurable_indicator_path_stoppedMeasurableSpace B u).comp
    (@measurable_fst _ _ (stoppedMeasurableSpace B) _)).prodMk
      (@measurable_snd _ _ (stoppedMeasurableSpace B) _))

/-- Summing over a stopping line an observable of the time and the path at which each member `u` is
stopped and of the field rooted at `u`: each subtree field may be replaced by an independent copy
of the field. -/
theorem setLIntegral_tsum_stoppingLine_path_subtree
    (hA : MeasurableSet[stoppedMeasurableSpace B] A) (hF : ∀ n, Measurable (uncurry (F n))) :
    ∫⁻ ω in A, ∑' u : Address, (stoppingLine B ω).indicator
        (fun u ↦ F u.length (path u.length ω u) (subtree ω u)) u ∂fieldLaw L =
      ∫⁻ ω in A, ∑' u : Address, (stoppingLine B ω).indicator
        (fun u ↦ ∫⁻ η, F u.length (path u.length ω u) η ∂fieldLaw L) u ∂fieldLaw L := by
  -- On the line, the path extended by zero is the path itself.
  have hpath (G : (u : Address) → (Fin (u.length + 1) → ℝ) → ℝ≥0∞) (ω : Environment) :
      (stoppingLine B ω).indicator (fun u ↦ G u (path u.length ω u)) =
        (stoppingLine B ω).indicator fun u ↦
          G u ({ω | u ∈ stoppingLine B ω}.indicator (fun ω ↦ path u.length ω u) ω) :=
    indicator_congr fun u hu ↦ by
      rw [indicator_of_mem (show ω ∈ {ω | u ∈ stoppingLine B ω} from hu)]
  have h := setLIntegral_tsum_stoppingLine_subtree B L hA
    (measurable_uncurry_indicator_path B hF)
  refine (lintegral_congr fun ω ↦ tsum_congr fun u ↦ ?_).trans
    (h.trans (lintegral_congr fun ω ↦ tsum_congr fun u ↦ ?_))
  · exact congrFun (hpath (fun u x ↦ F u.length x (subtree ω u)) ω) u
  · exact (congrFun (hpath (fun u x ↦ ∫⁻ η, F u.length x η ∂fieldLaw L) ω) u).symm

/-- The product over a stopping line of an observable with values in `[0, 1]` of the time and the
path at which each member `u` is stopped and of the field rooted at `u`: each subtree field may be
replaced by an independent copy of the field. -/
theorem setLIntegral_tprod_stoppingLine_path_subtree
    (hA : MeasurableSet[stoppedMeasurableSpace B] A) (hF : ∀ n, Measurable (uncurry (F n)))
    (hF1 : ∀ n x η, F n x η ≤ 1) :
    ∫⁻ ω in A, ∏' u : Address, (stoppingLine B ω).mulIndicator
        (fun u ↦ F u.length (path u.length ω u) (subtree ω u)) u ∂fieldLaw L =
      ∫⁻ ω in A, ∏' u : Address, (stoppingLine B ω).mulIndicator
        (fun u ↦ ∫⁻ η, F u.length (path u.length ω u) η ∂fieldLaw L) u ∂fieldLaw L := by
  -- On the line, the path extended by zero is the path itself.
  have hpath (G : (u : Address) → (Fin (u.length + 1) → ℝ) → ℝ≥0∞) (ω : Environment) :
      (stoppingLine B ω).mulIndicator (fun u ↦ G u (path u.length ω u)) =
        (stoppingLine B ω).mulIndicator fun u ↦
          G u ({ω | u ∈ stoppingLine B ω}.indicator (fun ω ↦ path u.length ω u) ω) :=
    mulIndicator_congr fun u hu ↦ by
      rw [indicator_of_mem (show ω ∈ {ω | u ∈ stoppingLine B ω} from hu)]
  have h := setLIntegral_tprod_stoppingLine_subtree B L hA
    (measurable_uncurry_indicator_path B hF) (fun _ _ _ ↦ hF1 _ _ _)
  refine (lintegral_congr fun ω ↦ tprod_congr fun u ↦ ?_).trans
    (h.trans (lintegral_congr fun ω ↦ tprod_congr fun u ↦ ?_))
  · exact congrFun (hpath (fun u x ↦ F u.length x (subtree ω u)) ω) u
  · exact (congrFun (hpath (fun u x ↦ ∫⁻ η, F u.length x η ∂fieldLaw L) ω) u).symm

end Line

end TauCeti.BranchingRandomWalk
