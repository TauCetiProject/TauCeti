/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Order.SuccPred.Basic
public import TauCeti.Probability.LineEnsemble.AvoidingBridge
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving

/-!
# The Brownian Gibbs property

A line ensemble has the Brownian Gibbs property of rate `θ` if, for every block of consecutive
curves `k, …, l` and every time interval `[a, b]`, the following resampling is invisible: forget
the curves of the block on the open interval `(a, b)`, and replace them by independent Brownian
bridges of rate `θ` between the forgotten end values, conditioned to stay strictly ordered and
strictly between the two neighbouring curves. In other words, given everything outside the block,
the block has the law `TauCeti.avoidingBridgeMeasure` with the end values of the block and with the
neighbouring curves as barriers. A neighbour that does not exist is replaced by a barrier at `⊤` or
`⊥`.

The curves are indexed by a locally finite linear order `ι` with predecessors and successors, such
as `ℕ`, `ℤ` or a set of consecutive integers, and decrease in the index: the upper neighbour of the
block `k, …, l` is the curve `Order.pred k`, the lower one is `Order.succ l`. Times range over a
subset `Λ` of `ℝ`; an ensemble on the whole line is one with `Λ = Set.univ`. The property only
depends on the law of the ensemble, so it is stated for a measure on the space `C(ι × Λ, ℝ)` of
line configurations. `TauCeti.isBrownianGibbs_map_iff` spells it out for a random configuration.

## Main definitions

* `TauCeti.restrictLines`: the restriction of a configuration to some curves and times.
* `TauCeti.restrictTime`: the restriction of a configuration to some times.
* `TauCeti.upperBarrier`, `TauCeti.lowerBarrier`: the neighbouring curves of a block.
* `TauCeti.exteriorSigma`: the σ-algebra of the information outside a block.
* `TauCeti.resampledMeasure`: the avoiding law with the data that a configuration gives to a block.
* `TauCeti.IsBrownianGibbs`: the Brownian Gibbs property.

## Main results

* `TauCeti.isProbabilityMeasure_resampledMeasure`: for a strictly ordered configuration the
  resampled law is a probability measure.
* `TauCeti.measurable_resampledMeasure`: it depends measurably on the information outside the block.
* `TauCeti.isBrownianGibbs_map_iff`: the property for the law of a random configuration.
* `TauCeti.resampledMeasure_of_subsingleton`: for a single curve the resampled law is the law of a
  Brownian bridge.
* `TauCeti.IsBrownianGibbs.map_restrictTime`: the property passes to a smaller
  σ-compact set of times.

## References

* I. Corwin, A. Hammond, *Brownian Gibbs property for Airy line ensembles*, Invent. Math. 195
  (2014), Definition 2.2.
* A. Aggarwal, J. Huang, *Strong characterization for the Airy line ensemble*, Invent. Math. 243
  (2026), Definition 2.2.
-/

public section

open MeasureTheory ProbabilityTheory Set Order

namespace TauCeti

section Restriction

variable {ι : Type*} [TopologicalSpace ι] {Λ Λ' : Set ℝ}

/-- The restriction of a line configuration to the curves in `K` and the times in `Λ'`. -/
def restrictLines (K : Set ι) (h : Λ' ⊆ Λ) (L : C(ι × Λ, ℝ)) : C(K × Λ', ℝ) :=
  L.comp (.prodMap ⟨Subtype.val, continuous_subtypeVal⟩ (.inclusion h))

/-- The restricted configuration has the same values. -/
@[simp]
theorem restrictLines_apply (K : Set ι) (h : Λ' ⊆ Λ) (L : C(ι × Λ, ℝ)) (p : K × Λ') :
    restrictLines K h L p = L (p.1, inclusion h p.2) := (rfl)

/-- Restriction to some curves and times is continuous. -/
@[fun_prop]
theorem continuous_restrictLines (K : Set ι) (h : Λ' ⊆ Λ) :
    Continuous (restrictLines (ι := ι) K h) :=
  ContinuousMap.continuous_precomp _

/-- The restriction of a line configuration to the times in `Λ'`, with all its curves. -/
def restrictTime (h : Λ' ⊆ Λ) (L : C(ι × Λ, ℝ)) : C(ι × Λ', ℝ) :=
  L.comp (.prodMap (.id ι) (.inclusion h))

/-- The restricted configuration has the same values. -/
@[simp]
theorem restrictTime_apply (h : Λ' ⊆ Λ) (L : C(ι × Λ, ℝ)) (p : ι × Λ') :
    restrictTime h L p = L (p.1, inclusion h p.2) := (rfl)

/-- Restriction in time is continuous. -/
@[fun_prop]
theorem continuous_restrictTime (h : Λ' ⊆ Λ) : Continuous (restrictTime (ι := ι) h) :=
  ContinuousMap.continuous_precomp _

/-- Restriction in time preserves strict ordering. -/
theorem _root_.ContinuousMap.IsStrictlyOrdered.restrictTime [Preorder ι] {L : C(ι × Λ, ℝ)}
    (hL : L.IsStrictlyOrdered) (h : Λ' ⊆ Λ) : (restrictTime h L).IsStrictlyOrdered :=
  .of_strictAnti fun t ↦ by simpa using hL.strictAnti (inclusion h t)

/-- Restricting in time first and then to some curves and times is a single restriction. -/
@[simp]
theorem restrictLines_restrictTime {Λ'' : Set ℝ} (K : Set ι) (h : Λ'' ⊆ Λ') (h' : Λ' ⊆ Λ)
    (L : C(ι × Λ, ℝ)) :
    restrictLines K h (restrictTime h' L) = restrictLines K (h.trans h') L := by
  ext p
  simp

end Restriction

section Exterior

variable {ι : Type*} [TopologicalSpace ι] [Preorder ι] {Λ : Set ℝ} {k l : ι} {a b : ℝ}

/-- The σ-algebra on line configurations generated by the values `L (i, t)` outside the block
`{k, …, l} × (a, b)`. It contains the values at the end times `a` and `b`. -/
@[instance_reducible]
def exteriorSigma (k l : ι) (a b : ℝ) : MeasurableSpace C(ι × Λ, ℝ) :=
  (cylinderEvents (X := fun _ ↦ ℝ)
    {p : ι × Λ | p.1 ∈ Icc k l → (p.2 : ℝ) ∉ Ioo a b}).comap DFunLike.coe

/-- A map into configurations is measurable for the information outside a block if and only if the
values outside the block are measurable. -/
theorem measurable_exteriorSigma_iff {α : Type*} [MeasurableSpace α] {X : α → C(ι × Λ, ℝ)} :
    Measurable[_, exteriorSigma k l a b] X ↔
      ∀ p : ι × Λ, (p.1 ∈ Icc k l → (p.2 : ℝ) ∉ Ioo a b) → Measurable fun z ↦ X z p := by
  simp only [measurable_comap_iff, measurable_cylinderEvents_iff, mem_ofPred_eq,
    Function.comp_apply]

/-- The values outside a block are measurable for the information outside the block. -/
theorem measurable_eval_exteriorSigma {p : ι × Λ} (hp : p.1 ∈ Icc k l → (p.2 : ℝ) ∉ Ioo a b) :
    Measurable[exteriorSigma k l a b] fun L : C(ι × Λ, ℝ) ↦ L p :=
  (measurable_cylinderEvent_apply (X := fun _ : ι × Λ ↦ ℝ) hp).comp (comap_measurable _)

/-- The information outside a block is part of the Borel σ-algebra. -/
theorem exteriorSigma_le :
    exteriorSigma k l a b ≤ (inferInstance : MeasurableSpace C(ι × Λ, ℝ)) :=
  measurable_iff_comap_le.1 <|
    measurable_cylinderEvents_iff.2 fun p _ ↦ ContinuousMap.measurable_eval p

end Exterior

section Barriers

variable {ι : Type*} [TopologicalSpace ι] {Λ : Set ℝ} {a b : ℝ}

open Classical in
/-- The upper barrier on `[a, b]` of a block of curves with top curve `k`: the curve just above
`k`, or `⊤` if `k` is the first curve. -/
noncomputable def upperBarrier [Preorder ι] [PredOrder ι] (k : ι) (h : Icc a b ⊆ Λ)
    (L : C(ι × Λ, ℝ)) : C(Icc a b, EReal) :=
  if IsMin k then .const _ ⊤ else ⟨fun t ↦ L (pred k, inclusion h t),
    continuous_coe_real_ereal.comp (by fun_prop)⟩

open Classical in
/-- The lower barrier on `[a, b]` of a block of curves with bottom curve `l`: the curve just below
`l`, or `⊥` if `l` is the last curve. -/
noncomputable def lowerBarrier [Preorder ι] [SuccOrder ι] (l : ι) (h : Icc a b ⊆ Λ)
    (L : C(ι × Λ, ℝ)) : C(Icc a b, EReal) :=
  if IsMax l then .const _ ⊥ else ⟨fun t ↦ L (succ l, inclusion h t),
    continuous_coe_real_ereal.comp (by fun_prop)⟩

/-- There is no barrier above the first curve. -/
@[simp]
theorem upperBarrier_of_isMin [Preorder ι] [PredOrder ι] {k : ι} (hk : IsMin k)
    (h : Icc a b ⊆ Λ) (L : C(ι × Λ, ℝ)) : upperBarrier k h L = .const _ ⊤ := by
  simp [upperBarrier, hk]

/-- The upper barrier is the curve just above the block. -/
theorem upperBarrier_apply [Preorder ι] [PredOrder ι] {k : ι} (hk : ¬IsMin k)
    (h : Icc a b ⊆ Λ) (L : C(ι × Λ, ℝ)) (t : Icc a b) :
    upperBarrier k h L t = L (pred k, inclusion h t) := by
  simp [upperBarrier, hk]

/-- There is no barrier below the last curve. -/
@[simp]
theorem lowerBarrier_of_isMax [Preorder ι] [SuccOrder ι] {l : ι} (hl : IsMax l)
    (h : Icc a b ⊆ Λ) (L : C(ι × Λ, ℝ)) : lowerBarrier l h L = .const _ ⊥ := by
  simp [lowerBarrier, hl]

/-- The lower barrier is the curve just below the block. -/
theorem lowerBarrier_apply [Preorder ι] [SuccOrder ι] {l : ι} (hl : ¬IsMax l)
    (h : Icc a b ⊆ Λ) (L : C(ι × Λ, ℝ)) (t : Icc a b) :
    lowerBarrier l h L t = L (succ l, inclusion h t) := by
  simp [lowerBarrier, hl]

/-- The upper barrier on `[a, b]` does not change if the configuration is first restricted in
time. -/
@[simp]
theorem upperBarrier_restrictTime [Preorder ι] [PredOrder ι] {Λ' : Set ℝ} (k : ι)
    (h : Icc a b ⊆ Λ') (h' : Λ' ⊆ Λ) (L : C(ι × Λ, ℝ)) :
    upperBarrier k h (restrictTime h' L) = upperBarrier k (h.trans h') L := by
  ext t
  by_cases hk : IsMin k
  · simp [hk]
  · simp [upperBarrier_apply hk]

/-- The lower barrier on `[a, b]` does not change if the configuration is first restricted in
time. -/
@[simp]
theorem lowerBarrier_restrictTime [Preorder ι] [SuccOrder ι] {Λ' : Set ℝ} (l : ι)
    (h : Icc a b ⊆ Λ') (h' : Λ' ⊆ Λ) (L : C(ι × Λ, ℝ)) :
    lowerBarrier l h (restrictTime h' L) = lowerBarrier l (h.trans h') L := by
  ext t
  by_cases hl : IsMax l
  · simp [hl]
  · simp [lowerBarrier_apply hl]

/-- In a strictly ordered configuration the curves from `k` on lie below the upper barrier. -/
theorem _root_.ContinuousMap.IsStrictlyOrdered.lt_upperBarrier [Preorder ι] [PredOrder ι]
    {L : C(ι × Λ, ℝ)} (hL : L.IsStrictlyOrdered) {k i : ι} (hki : k ≤ i) (h : Icc a b ⊆ Λ)
    (t : Icc a b) : (L (i, inclusion h t) : EReal) < upperBarrier k h L t := by
  by_cases hk : IsMin k
  · simp [hk, EReal.coe_lt_top]
  · rw [upperBarrier_apply hk, EReal.coe_lt_coe_iff]
    exact hL.strictAnti _ ((pred_lt_of_not_isMin hk).trans_le hki)

/-- In a strictly ordered configuration the curves up to `l` lie above the lower barrier. -/
theorem _root_.ContinuousMap.IsStrictlyOrdered.lowerBarrier_lt [Preorder ι] [SuccOrder ι]
    {L : C(ι × Λ, ℝ)} (hL : L.IsStrictlyOrdered) {i l : ι} (hil : i ≤ l) (h : Icc a b ⊆ Λ)
    (t : Icc a b) : lowerBarrier l h L t < (L (i, inclusion h t) : EReal) := by
  by_cases hl : IsMax l
  · simp [hl, EReal.bot_lt_coe]
  · rw [lowerBarrier_apply hl, EReal.coe_lt_coe_iff]
    exact hL.strictAnti _ (hil.trans_lt (lt_succ_of_not_isMax hl))

end Barriers

variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι] [LinearOrder ι]
  [LocallyFiniteOrder ι] [PredOrder ι] [SuccOrder ι] {Λ Λ' : Set ℝ} {θ : ℝ} {k l : ι} {a b : ℝ}

/-- The law that resamples the curves `k, …, l` of the configuration `L` on `[a, b]`: independent
Brownian bridges of rate `θ` between the values of `L` at the times `a` and `b`, conditioned to stay
strictly ordered and strictly between the neighbouring curves of the block. -/
noncomputable def resampledMeasure (θ : ℝ) (k l : ι) (hab : a ≤ b) (h : Icc a b ⊆ Λ)
    (L : C(ι × Λ, ℝ)) : Measure C(Icc k l × Icc a b, ℝ) :=
  avoidingBridgeMeasure a b θ (fun i : Icc k l ↦ L (i, ⟨a, h (left_mem_Icc.2 hab)⟩))
    (fun i : Icc k l ↦ L (i, ⟨b, h (right_mem_Icc.2 hab)⟩))
    (upperBarrier k h L) (lowerBarrier l h L)

/-- The resampled law is the avoiding law whose data are read off the configuration. -/
theorem resampledMeasure_def (θ : ℝ) (k l : ι) (hab : a ≤ b) (h : Icc a b ⊆ Λ)
    (L : C(ι × Λ, ℝ)) :
    resampledMeasure θ k l hab h L =
      avoidingBridgeMeasure a b θ (fun i : Icc k l ↦ L (i, ⟨a, h (left_mem_Icc.2 hab)⟩))
        (fun i : Icc k l ↦ L (i, ⟨b, h (right_mem_Icc.2 hab)⟩))
        (upperBarrier k h L) (lowerBarrier l h L) :=
  (rfl)

/-- The resampled law is a probability measure or zero. -/
instance (θ : ℝ) (k l : ι) (hab : a ≤ b) (h : Icc a b ⊆ Λ) (L : C(ι × Λ, ℝ)) :
    IsZeroOrProbabilityMeasure (resampledMeasure θ k l hab h L) := by
  rw [resampledMeasure_def]
  infer_instance

/-- Restricting a configuration in time first does not change its resampled laws. -/
@[simp]
theorem resampledMeasure_restrictTime (θ : ℝ) (k l : ι) (hab : a ≤ b) (h : Icc a b ⊆ Λ')
    (h' : Λ' ⊆ Λ) (L : C(ι × Λ, ℝ)) :
    resampledMeasure θ k l hab h (restrictTime h' L) =
      resampledMeasure θ k l hab (h.trans h') L := by
  simp [resampledMeasure_def]

/-- For a strictly ordered configuration the resampled law is a probability measure. -/
theorem isProbabilityMeasure_resampledMeasure (hθ : 0 < θ) (k l : ι) (hab : a ≤ b)
    (h : Icc a b ⊆ Λ) {L : C(ι × Λ, ℝ)} (hL : L.IsStrictlyOrdered) :
    IsProbabilityMeasure (resampledMeasure θ k l hab h L) := by
  by_cases hkl : k ≤ l
  · exact isProbabilityMeasure_avoidingBridgeMeasure hab hθ
      ((hL.strictAnti _).comp_strictMono (Subtype.val_strictMono _))
      ((hL.strictAnti _).comp_strictMono (Subtype.val_strictMono _))
      (ContinuousMap.continuous _) (ContinuousMap.continuous _)
      (fun t ↦ (hL.lowerBarrier_lt le_rfl h t).trans (hL.lt_upperBarrier hkl h t))
      (fun i ↦ ⟨hL.lowerBarrier_lt i.property.2 h ⟨a, left_mem_Icc.2 hab⟩,
        hL.lt_upperBarrier i.property.1 h ⟨a, left_mem_Icc.2 hab⟩⟩)
      (fun i ↦ ⟨hL.lowerBarrier_lt i.property.2 h ⟨b, right_mem_Icc.2 hab⟩,
        hL.lt_upperBarrier i.property.1 h ⟨b, right_mem_Icc.2 hab⟩⟩)
  · -- An empty block has only one configuration, which avoids the barriers.
    have : IsEmpty (Icc k l) := isEmpty_coe_sort.2 (Icc_eq_empty hkl)
    have huniv (f g : Icc a b → EReal) : avoidingEvent (ι := Icc k l) f g = univ :=
      eq_univ_of_forall fun L ↦
        mem_avoidingEvent.2
          ⟨.of_strictAnti fun _ ↦ Subsingleton.strictAnti _, fun i ↦ isEmptyElim i⟩
    rw [resampledMeasure_def, avoidingBridgeMeasure_def, huniv, cond_univ]
    infer_instance

/-- For a single curve the resampled law is the law of a Brownian bridge. -/
theorem resampledMeasure_of_subsingleton [Subsingleton ι] (θ : ℝ) (k l : ι) (hab : a ≤ b)
    (h : Icc a b ⊆ Λ) (L : C(ι × Λ, ℝ)) :
    resampledMeasure θ k l hab h L =
      brownianBridgeEnsembleMeasure a b θ (fun i : Icc k l ↦ L (i, ⟨a, h (left_mem_Icc.2 hab)⟩))
        (fun i : Icc k l ↦ L (i, ⟨b, h (right_mem_Icc.2 hab)⟩)) := by
  rw [resampledMeasure_def, upperBarrier_of_isMin (Subsingleton.isMin k),
    lowerBarrier_of_isMax (Subsingleton.isMax l)]
  exact avoidingBridgeMeasure_top_bot ..

/-- The resampled law depends measurably on the information outside the block. -/
theorem measurable_resampledMeasure (θ : ℝ) (k l : ι) (hab : a ≤ b) (h : Icc a b ⊆ Λ) :
    Measurable[exteriorSigma k l a b] (resampledMeasure (Λ := Λ) θ k l hab h) := by
  let _ : MeasurableSpace C(ι × Λ, ℝ) := exteriorSigma k l a b
  refine measurable_avoidingBridgeMeasure a b θ
    (Measurable.of_eval fun i ↦ measurable_eval_exteriorSigma fun _ ht ↦ ht.1.false)
    (Measurable.of_eval fun i ↦ measurable_eval_exteriorSigma fun _ ht ↦ ht.2.false)
    (ContinuousMap.measurable_iff_eval.2 fun t ↦ ?_)
    (ContinuousMap.measurable_iff_eval.2 fun t ↦ ?_)
  · by_cases hk : IsMin k
    · simp [hk]
    · simp only [upperBarrier_apply hk]
      exact (measurable_eval_exteriorSigma fun hi ↦
        absurd hi.1 (pred_lt_of_not_isMin hk).not_ge).coe_real_ereal
  · by_cases hl : IsMax l
    · simp [hl]
    · simp only [lowerBarrier_apply hl]
      exact (measurable_eval_exteriorSigma fun hi ↦
        absurd hi.2 (lt_succ_of_not_isMax hl).not_ge).coe_real_ereal

/-- The expectation of a functional under the resampled law is a measurable function of the
information outside the block. -/
theorem stronglyMeasurable_integral_resampledMeasure (θ : ℝ) (k l : ι) (hab : a ≤ b)
    (h : Icc a b ⊆ Λ) {F : C(Icc k l × Icc a b, ℝ) → ℝ} (hF : Measurable F) :
    StronglyMeasurable[exteriorSigma k l a b] fun L : C(ι × Λ, ℝ) ↦
      ∫ z, F z ∂resampledMeasure θ k l hab h L := by
  let _ : MeasurableSpace C(ι × Λ, ℝ) := exteriorSigma k l a b
  let κ : Kernel C(ι × Λ, ℝ) C(Icc k l × Icc a b, ℝ) :=
    ⟨resampledMeasure θ k l hab h, measurable_resampledMeasure θ k l hab h⟩
  have : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun L ↦
    prob_le_one (μ := resampledMeasure θ k l hab h L)⟩
  exact hF.stronglyMeasurable.integral_kernel (κ := κ)

/-- The law `μ` of a line ensemble has the **Brownian Gibbs property** of rate `θ` if its curves are
almost surely strictly ordered and, for every block of curves `k, …, l` and every time interval
`[a, b]`, the conditional law of the block given the values outside `{k, …, l} × (a, b)` is that of
independent Brownian bridges of rate `θ` between the end values of the block, conditioned to stay
strictly ordered and strictly between the neighbouring curves. -/
structure IsBrownianGibbs (θ : ℝ) (μ : Measure C(ι × Λ, ℝ)) : Prop where
  /-- Almost surely the curves are strictly ordered. -/
  ae_isStrictlyOrdered : ∀ᵐ L ∂μ, L.IsStrictlyOrdered
  /-- Given the values outside a block, the block has the resampled law. -/
  condExp_ae_eq ⦃k l : ι⦄ (hkl : k ≤ l) ⦃a b : ℝ⦄ (hab : a < b) (h : Icc a b ⊆ Λ)
    ⦃F : C(Icc k l × Icc a b, ℝ) → ℝ⦄ (hF : Measurable F) (hFb : ∃ C, ∀ z, |F z| ≤ C) :
    μ[fun L ↦ F (restrictLines (Icc k l) h L) | exteriorSigma k l a b] =ᵐ[μ]
      fun L ↦ ∫ z, F z ∂resampledMeasure θ k l hab.le h L

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For the law of a random configuration `X`, the resampling identity of one block can be checked
on the probability space where `X` is defined. -/
theorem condExp_map_ae_eq_integral_resampledMeasure_iff {X : Ω → C(ι × Λ, ℝ)} (hX : Measurable X)
    (hab : a ≤ b) (h : Icc a b ⊆ Λ) {F : C(Icc k l × Icc a b, ℝ) → ℝ} (hF : Measurable F) :
    (P.map X)[fun L ↦ F (restrictLines (Icc k l) h L) | exteriorSigma k l a b] =ᵐ[P.map X]
        (fun L ↦ ∫ z, F z ∂resampledMeasure θ k l hab h L) ↔
      P[fun ω ↦ F (restrictLines (Icc k l) h (X ω)) | (exteriorSigma k l a b).comap X] =ᵐ[P]
        fun ω ↦ ∫ z, F z ∂resampledMeasure θ k l hab h (X ω) := by
  have hFr : Measurable fun L : C(ι × Λ, ℝ) ↦ F (restrictLines (Icc k l) h L) :=
    hF.comp (continuous_restrictLines _ h).measurable
  have hpull := (hX.measurePreserving P).condExp_comap
    (exteriorSigma_le (k := k) (l := l) (a := a) (b := b)) hFr.aestronglyMeasurable
  exact (ae_map_iff hX.aemeasurable (measurableSet_eq_fun
    (stronglyMeasurable_condExp.mono exteriorSigma_le).measurable
    ((stronglyMeasurable_integral_resampledMeasure θ k l hab h hF).mono
      exteriorSigma_le).measurable)).trans ⟨hpull.trans, hpull.symm.trans⟩

/-- The Brownian Gibbs property of the law of a random configuration `X`, in terms of conditional
expectations on the probability space where `X` is defined. The set of times is assumed to be
σ-compact, as every interval is, so that being strictly ordered is an event. -/
theorem isBrownianGibbs_map_iff [SigmaCompactSpace Λ] {X : Ω → C(ι × Λ, ℝ)} (hX : Measurable X) :
    IsBrownianGibbs θ (P.map X) ↔
      (∀ᵐ ω ∂P, (X ω).IsStrictlyOrdered) ∧
        ∀ ⦃k l : ι⦄, k ≤ l → ∀ ⦃a b : ℝ⦄ (hab : a < b) (h : Icc a b ⊆ Λ)
          ⦃F : C(Icc k l × Icc a b, ℝ) → ℝ⦄, Measurable F → (∃ C, ∀ z, |F z| ≤ C) →
          P[fun ω ↦ F (restrictLines (Icc k l) h (X ω)) | (exteriorSigma k l a b).comap X] =ᵐ[P]
            fun ω ↦ ∫ z, F z ∂resampledMeasure θ k l hab.le h (X ω) := by
  have hord : (∀ᵐ L ∂P.map X, L.IsStrictlyOrdered) ↔ ∀ᵐ ω ∂P, (X ω).IsStrictlyOrdered :=
    ae_map_iff hX.aemeasurable ContinuousMap.measurableSet_isStrictlyOrdered
  refine ⟨fun hμ ↦ ⟨hord.1 hμ.ae_isStrictlyOrdered, fun k l hkl a b hab h F hF hFb ↦ ?_⟩,
    fun hP ↦ ⟨hord.2 hP.1, fun k l hkl a b hab h F hF hFb ↦ ?_⟩⟩
  · exact (condExp_map_ae_eq_integral_resampledMeasure_iff hX hab.le h hF).1
      (hμ.condExp_ae_eq hkl hab h hF hFb)
  · exact (condExp_map_ae_eq_integral_resampledMeasure_iff hX hab.le h hF).2
      (hP.2 hkl hab h hF hFb)

/-- **Restriction in time.** If the law of a line ensemble on `Λ` has the Brownian Gibbs property,
then so does the law of its restriction to a smaller σ-compact set of times `Λ'`, for instance to
an interval. -/
theorem IsBrownianGibbs.map_restrictTime {μ : Measure C(ι × Λ, ℝ)} [IsFiniteMeasure μ]
    [SigmaCompactSpace Λ'] (hμ : IsBrownianGibbs θ μ) (h' : Λ' ⊆ Λ) :
    IsBrownianGibbs θ (μ.map (restrictTime h')) := by
  refine (isBrownianGibbs_map_iff (continuous_restrictTime h').measurable).2
    ⟨hμ.ae_isStrictlyOrdered.mono fun L hL ↦ hL.restrictTime h',
      fun k l hkl a b hab h F hF hFb ↦ ?_⟩
  set m := (exteriorSigma k l a b).comap (restrictTime (ι := ι) h')
  have hm : m ≤ exteriorSigma k l a b := by
    let _ : MeasurableSpace C(ι × Λ, ℝ) := exteriorSigma k l a b
    refine measurable_iff_comap_le.1 (measurable_exteriorSigma_iff.2 fun p hp ↦ ?_)
    simp only [restrictTime_apply]
    exact measurable_eval_exteriorSigma (p := (p.1, inclusion h' p.2)) hp
  simp only [resampledMeasure_restrictTime, restrictLines_restrictTime]
  have hmeas : StronglyMeasurable[m] fun L : C(ι × Λ, ℝ) ↦
      ∫ z, F z ∂resampledMeasure θ k l hab.le (h.trans h') L := by
    simp only [← resampledMeasure_restrictTime θ k l hab.le h h']
    exact (stronglyMeasurable_integral_resampledMeasure θ k l hab.le h hF).comp_measurable
      (comap_measurable _)
  -- The resampled law only sees the restricted configuration, so the tower property applies.
  have hres := hμ.condExp_ae_eq hkl hab (h.trans h') hF hFb
  refine ((condExp_condExp_of_le hm exteriorSigma_le).symm.trans (condExp_congr_ae hres)).trans ?_
  rw [condExp_of_stronglyMeasurable (hm.trans exteriorSigma_le) hmeas
    (integrable_condExp.congr hres)]

end TauCeti
