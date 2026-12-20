/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Normalizes
import TauCeti.Dynamics.Ergodic.Action.DenseSubgroup
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Set.Countable
import Mathlib.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding

/-!
# Exact covariance on a conull set

Average the original measure over the normalizer, with a finite measure
equivalent to Haar. Its component map recovers almost every translate of
almost every original component. Right translation preserves the Haar
measure class. Hence one conull set works for all normalizing elements,
even when the normalizer does not preserve the original probability.
-/

public section

open MeasureTheory Set Filter TauCeti ProbabilityTheory

open scoped Pointwise

namespace TauCeti.NormalizesAction

private theorem exists_countable_dense_subgroup (G : Type*) [Group G] [TopologicalSpace G]
    [TopologicalSpace.SeparableSpace G] : ∃ H : Subgroup G, Countable H ∧ Dense (H : Set G) := by
  obtain ⟨D, hc, hd⟩ := TopologicalSpace.exists_countable_dense G
  refine ⟨Subgroup.closure D, ?_, hd.mono Subgroup.subset_closure⟩
  have h : (D ∪ D⁻¹).Countable := hc.union (by
    simpa using hc.image (fun g ↦ g⁻¹))
  have : Countable (↥(D ∪ D⁻¹)) := h.to_subtype
  suffices hc : ((Subgroup.closure D).toSubmonoid : Set G).Countable from hc.to_subtype
  rw [Subgroup.closure_toSubmonoid, Submonoid.closure_eq_image_prod, ← Set.range_list_map_coe]
  exact (countable_range _).image _

variable {U K X : Type*} [Group U] [Group K] [MulAction U X] [MulAction K X]
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace K] [MeasurableSMul₂ K X]
  {μ : Measure X} [IsFiniteMeasure μ]

private theorem ae_ae_map_swap (m : Measure K) [SFinite m]
    {F : X → Measure X} (hF : Measurable F)
    (he : ∀ᵐ k ∂m, ∀ᵐ x ∂μ, F (k • x) = (actionComponentKernel U μ x).map (k • ·)) :
    ∀ᵐ x ∂μ, ∀ᵐ k ∂m, F (k • x) = (actionComponentKernel U μ x).map (k • ·) := by
  let κ : Kernel (K × X) X :=
    (actionComponentKernel U μ).comap Prod.snd (measurable_snd.mono le_rfl aeSMulInvariants_le)
  have he' (A : MeasureTheory.ProbabilityMeasureCodeIndex X) :
      ∀ᵐ x ∂μ, ∀ᵐ k ∂m, F (k • x) A.val =
        (actionComponentKernel U μ x) ((k • ·) ⁻¹' A.val) := by
    have hm := MeasureTheory.measurableSet_probabilityMeasureCodeIndex A
    apply (Measure.ae_ae_comm _).mp
    · filter_upwards [he] with k hk
      filter_upwards [hk] with x hx
      rw [hx, (measurableEmbedding_const_smul k).map_apply]
    have hf : Measurable (fun p : K × X ↦ p.1 • p.2) := measurable_smul
    have hs : MeasurableSet {p : (K × X) × X | p.1.1 • p.2 ∈ A.val} :=
      hm.preimage (measurable_fst.fst.smul measurable_snd)
    exact measurableSet_eq_fun ((Measure.measurable_coe hm).comp (hF.comp hf))
      (Kernel.measurable_kernel_prodMk_left (κ := κ) hs)
  filter_upwards [ae_all_iff.mpr he'] with x hx
  filter_upwards [ae_all_iff.mpr hx] with k hk
  have : IsProbabilityMeasure ((actionComponentKernel U μ x).map (k • ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul k).aemeasurable).mpr inferInstance
  symm
  apply Measure.ext_of_probabilityMeasureCodeIndex
  intro A
  rw [(measurableEmbedding_const_smul k).map_apply]
  exact (hk A).symm

variable [TopologicalSpace X] [BorelSpace X] [HasOuterApproxClosed X] [T2Space X]
  [SecondCountableTopology X] [LocallyCompactSpace X]
  [TopologicalSpace U] [FirstCountableTopology U] [TopologicalSpace.SeparableSpace U]
  [ContinuousSMul U X] [SMulInvariantMeasure U X μ]
  (h : NormalizesAction U K X)

include h

/-- A single selector recovers the translates of almost every component
for almost all elements of the normalizing group. -/
theorem exists_selector (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure U X μ]
    (m : Measure K) [SFinite m] :
    ∃ F : X → Measure X, ∀ᵐ x ∂μ, ∀ᵐ k ∂m,
      F (k • x) = (actionComponentKernel U μ x).map (k • ·) := by
  obtain ⟨m', hm', hm, -⟩ := exists_isFiniteMeasure_absolutelyContinuous m
  let η := (m'.prod μ).map (fun p : K × X ↦ p.1 • p.2)
  have : SMulInvariantMeasure U X η := h.invariant_mixture m'
  obtain ⟨D, hD, hd⟩ := exists_countable_dense_subgroup U
  obtain ⟨S, hs, hsel⟩ := exists_conull_forall_ergodicSMul_ae_actionComponentKernel_eq D η
  let F := actionComponentKernel D η
  refine ⟨F, ae_ae_map_swap m (F := F) (F.measurable.mono aeSMulInvariants_le le_rfl)
    ?_⟩
  have hf : Measurable (fun p : K × X ↦ p.1 • p.2) := measurable_smul
  have hgood := Measure.ae_ae_of_ae_prod (ae_of_ae_map hf.aemeasurable hs)
  filter_upwards [hm.ae_le hgood] with k hk
  apply ae_eq_map_actionComponentKernel U
    (ae_ergodicSMul_actionComponentKernel_of_continuousSMul (G := U) (μ := μ))
    (F.measurable.mono aeSMulInvariants_le le_rfl)
    (measurable_const_smul k) hk
  intro ν hν her hsν
  have : IsProbabilityMeasure (ν.map (k • ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul k).aemeasurable).mpr hν
  have := h.ergodic_map (μ := ν) k
  exact ae_of_ae_map (measurable_const_smul k).aemeasurable (hsel _ inferInstance
    (D.ergodicSMul_of_dense hd) ((measurableEmbedding_const_smul k).ae_map_iff.mpr hsν))

/-- The component map is covariant whenever both points lie in a single
conull set. The exceptional set is independent of the group element. -/
theorem exists_conull_covariant (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure U X μ]
    [MeasurableMul₂ K] [MeasurableInv K] (m : Measure K) [SFinite m] [NeZero m]
    [m.IsMulLeftInvariant] :
    ∃ Q : Set X, (∀ᵐ x ∂μ, x ∈ Q) ∧ ∀ x ∈ Q, ∀ k : K, k • x ∈ Q →
      (actionComponentKernel U μ x).map (k • ·) = actionComponentKernel U μ (k • x) := by
  obtain ⟨F, hF⟩ := h.exists_selector μ m
  refine ⟨{x | ∀ᵐ b ∂m, F (b • x) = (actionComponentKernel U μ x).map (b • ·)},
    hF, fun x hx k hk ↦ ?_⟩
  simp only [mem_ofPred_eq] at hx hk
  obtain ⟨b, hb, hbk⟩ := (hk.and ((quasiMeasurePreserving_mul_right m k).ae hx)).exists
  rw [← mul_smul] at hb
  have hmap := congrArg (fun ν : Measure X ↦ ν.map (b⁻¹ • ·)) (hbk.symm.trans hb)
  simp only [Measure.map_map (measurable_const_smul _) (measurable_const_smul _)] at hmap
  simpa [Function.comp_def, mul_smul] using hmap

end TauCeti.NormalizesAction
