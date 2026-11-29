/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Factor
public import TauCeti.Dynamics.Ergodic.NaturalExtension.SequenceLaw
public import TauCeti.Dynamics.Ergodic.NaturalExtension.Space

/-!
# The probability law of the natural extension

The projective sequence law is concentrated on compatible histories. Its pullback
to the history subtype makes the forward and backward shifts measure preserving
and makes the present-coordinate projection a factor map. Backward invariance
and the present-coordinate marginal uniquely determine the history law.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (2023), Definition 1.17 and Lemma 1.2.
-/

public section

open Filter Function MeasureTheory Set

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem naturalExtensionCoordinate_eq_eval (n : ℕ) (x : NaturalExtensionSpace T) :
    naturalExtensionCoordinate n x = x.val n := by
  obtain ⟨y, hy⟩ := x
  exact naturalExtensionCoordinate_mk n y hy

/-- The canonical probability on the subtype of compatible backward histories. -/
noncomputable def naturalExtensionHistoryLaw (hT : MeasurePreserving T μ μ) :
    Measure (NaturalExtensionSpace T) :=
  (naturalExtensionSequenceLaw hT).comap Subtype.val

/-- Inclusion of the history subtype pushes the history law to the projective sequence law. -/
theorem measurePreserving_subtypeVal_naturalExtensionHistoryLaw
    (hT : MeasurePreserving T μ μ) :
    MeasurePreserving (Subtype.val : NaturalExtensionSpace T → ℕ → X)
      (naturalExtensionHistoryLaw hT) (naturalExtensionSequenceLaw hT) := by
  refine ⟨measurable_subtypeVal, ?_⟩
  rw [naturalExtensionHistoryLaw, MeasurableEmbedding.map_comap
    (MeasurableEmbedding.subtypeVal (measurableSet_naturalExtensionHistories hT.measurable)),
    Subtype.range_val]
  exact Measure.restrict_eq_self_of_ae_mem
    ((ae_naturalExtensionCompatibility hT).mono fun _ h ↦ mem_naturalExtensionHistories.2 h)

/-- The law of compatible histories is a probability measure. -/
instance isProbabilityMeasure_naturalExtensionHistoryLaw (hT : MeasurePreserving T μ μ) :
    IsProbabilityMeasure (naturalExtensionHistoryLaw hT) := by
  let h := measurePreserving_subtypeVal_naturalExtensionHistoryLaw hT
  apply (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).1
  rw [h.map_eq]
  exact isProbabilityMeasure_naturalExtensionSequenceLaw hT

/-- Every coordinate of a compatible history has the base distribution. -/
theorem measurePreserving_naturalExtensionCoordinate (hT : MeasurePreserving T μ μ) (n : ℕ) :
    MeasurePreserving (naturalExtensionCoordinate (T := T) n)
      (naturalExtensionHistoryLaw hT) μ := by
  have he : naturalExtensionCoordinate (T := T) n = fun x ↦ x.val n :=
    funext (naturalExtensionCoordinate_eq_eval n)
  rw [he]
  exact (measurePreserving_eval_naturalExtensionSequenceLaw hT n).comp
    (measurePreserving_subtypeVal_naturalExtensionHistoryLaw hT)

/-- The projection to time zero is measure preserving. -/
theorem measurePreserving_naturalExtensionProjection (hT : MeasurePreserving T μ μ) :
    MeasurePreserving (naturalExtensionProjection (T := T)) (naturalExtensionHistoryLaw hT) μ := by
  have he : naturalExtensionProjection (T := T) = naturalExtensionCoordinate 0 :=
    funext naturalExtensionProjection_eq_coordinate_zero
  rw [he]
  exact measurePreserving_naturalExtensionCoordinate hT 0

/-- The backward shift of compatible histories is measure preserving. -/
theorem measurePreserving_naturalExtensionBackward (hT : MeasurePreserving T μ μ) :
    MeasurePreserving (naturalExtensionBackward (T := T)) (naturalExtensionHistoryLaw hT)
      (naturalExtensionHistoryLaw hT) := by
  let h := measurePreserving_subtypeVal_naturalExtensionHistoryLaw hT
  refine ⟨measurable_naturalExtensionBackward, ?_⟩
  have hi := MeasurableEmbedding.subtypeVal (measurableSet_naturalExtensionHistories hT.measurable)
  apply hi.map_injective
  rw [Measure.map_map h.measurable measurable_naturalExtensionBackward, h.map_eq]
  have he : (Subtype.val : NaturalExtensionSpace T → ℕ → X) ∘ naturalExtensionBackward =
      (fun (x : ℕ → X) n ↦ x (n + 1)) ∘ Subtype.val := by
    funext x n
    simpa only [Function.comp_apply, naturalExtensionCoordinate_eq_eval] using
      naturalExtensionCoordinate_backward x n
  rw [he]
  exact ((measurePreserving_drop_naturalExtensionSequenceLaw hT).comp h).map_eq

/-- The forward shift is a measure-preserving measurable equivalence of the history law. -/
theorem measurePreserving_naturalExtensionEquiv (hT : MeasurePreserving T μ μ) :
    MeasurePreserving (naturalExtensionEquiv hT.measurable) (naturalExtensionHistoryLaw hT)
      (naturalExtensionHistoryLaw hT) := by
  let e := naturalExtensionEquiv hT.measurable
  let ρ := naturalExtensionHistoryLaw hT
  have hb : MeasurePreserving e.symm ρ ρ := by
    rw [show ⇑e.symm = naturalExtensionBackward from funext (naturalExtensionEquiv_symm_apply _)]
    exact measurePreserving_naturalExtensionBackward hT
  exact MeasurePreserving.symm e.symm hb

/-- The forward shift preserves the law of compatible histories. -/
theorem measurePreserving_naturalExtensionForward (hT : MeasurePreserving T μ μ) :
    MeasurePreserving (naturalExtensionForward (T := T)) (naturalExtensionHistoryLaw hT)
      (naturalExtensionHistoryLaw hT) := by
  rw [← show ⇑(naturalExtensionEquiv hT.measurable) = naturalExtensionForward from
    funext (naturalExtensionEquiv_apply _)]
  exact measurePreserving_naturalExtensionEquiv hT

/-- Present-coordinate projection intertwines the forward shift with the base map. -/
theorem isFactorMap_naturalExtensionProjection (hT : MeasurePreserving T μ μ) :
    IsFactorMap (naturalExtensionProjection (T := T)) (naturalExtensionEquiv hT.measurable)
      T (naturalExtensionHistoryLaw hT) μ :=
  ⟨measurePreserving_naturalExtensionProjection hT,
    .of_forall fun x ↦ by
      simpa only [Function.comp_apply, naturalExtensionEquiv_apply] using
        naturalExtensionProjection_forward x⟩

/-- A law on the history subtype is determined by backward invariance and the present marginal. -/
theorem eq_naturalExtensionHistoryLaw_of_backward (hT : MeasurePreserving T μ μ)
    {ρ : Measure (NaturalExtensionSpace T)}
    (hB : MeasurePreserving (naturalExtensionBackward (T := T)) ρ ρ)
    (h₀ : MeasurePreserving (naturalExtensionProjection (T := T)) ρ μ) :
    ρ = naturalExtensionHistoryLaw hT := by
  let i : NaturalExtensionSpace T → ℕ → X := Subtype.val
  have hi : MeasurableEmbedding i :=
    MeasurableEmbedding.subtypeVal (measurableSet_naturalExtensionHistories hT.measurable)
  apply hi.map_injective
  rw [(measurePreserving_subtypeVal_naturalExtensionHistoryLaw hT).map_eq]
  apply eq_naturalExtensionSequenceLaw_of_ae hT
  · have hm : ∀ᵐ x ∂(ρ.map i), x ∈ naturalExtensionHistories T :=
      (ae_map_iff hi.measurable.aemeasurable
        (measurableSet_naturalExtensionHistories hT.measurable)).2
        (.of_forall fun x ↦ x.property)
    exact hm.mono fun _ hx ↦ mem_naturalExtensionHistories.1 hx
  · intro n
    refine ⟨measurable_pi_apply n, ?_⟩
    rw [Measure.map_map (measurable_pi_apply n) hi.measurable]
    have hc : MeasurePreserving (naturalExtensionCoordinate (T := T) n) ρ μ := by
      induction n with
      | zero =>
        rw [← show naturalExtensionProjection = naturalExtensionCoordinate 0 from
          funext naturalExtensionProjection_eq_coordinate_zero]
        exact h₀
      | succ n ih =>
        rw [← show naturalExtensionCoordinate n ∘ naturalExtensionBackward =
          naturalExtensionCoordinate (n + 1) from funext fun x ↦
            naturalExtensionCoordinate_backward x n]
        exact ih.comp hB
    rw [show (fun f ↦ f n) ∘ i = naturalExtensionCoordinate n from
      (funext (naturalExtensionCoordinate_eq_eval n)).symm]
    exact hc.map_eq

/-- The history law is the unique probability with invariant forward shift and the base marginal. -/
theorem existsUnique_naturalExtensionHistoryLaw (hT : MeasurePreserving T μ μ) :
    ∃! ρ : Measure (NaturalExtensionSpace T),
      MeasurePreserving (naturalExtensionEquiv hT.measurable) ρ ρ ∧
      MeasurePreserving (naturalExtensionProjection (T := T)) ρ μ := by
  refine ⟨naturalExtensionHistoryLaw hT, ⟨measurePreserving_naturalExtensionEquiv hT,
    measurePreserving_naturalExtensionProjection hT⟩, ?_⟩
  rintro ρ ⟨hF, h₀⟩
  refine eq_naturalExtensionHistoryLaw_of_backward hT ?_ h₀
  rw [← show ⇑(naturalExtensionEquiv hT.measurable).symm = naturalExtensionBackward from
    funext (naturalExtensionEquiv_symm_apply _)]
  exact MeasurePreserving.symm (naturalExtensionEquiv hT.measurable) hF

end TauCeti
