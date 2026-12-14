/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.TranslationStabilizer
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding
import TauCeti.Probability.Kernel.ConditionalExpectation
import TauCeti.RepresentationTheory.Continuous.LpKoopman
import TauCeti.RepresentationTheory.Continuous.Unitary.OrbitConvexHull

/-!
# Ergodic decomposition for group actions

The kernel `actionComponentKernel G μ` conditions a finite invariant measure on the
invariant σ-algebra. We prove that almost every component is ergodic for a countable
group or for a continuous action of a separable first-countable group.

The main step is `ae_ergodicSMul_actionComponentKernel_of_ae_smulInvariantMeasure`.
It suffices to prove that almost every component is invariant. Convex combinations of
translates of indicators in `L²` give tests on one conull set. A countable family of
these tests identifies a component with its conditional law on any invariant event
of positive measure. This proves ergodicity without a Følner sequence.

For a continuous action we first obtain invariance on a countable dense set.
The stabilizer of the component measure is closed, so invariance extends to the group.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §7.
* `TauCeti.Probability.Ergodic.Decomposition` uses the conditional law and a countable
  family of tests for a single endomorphism.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A bounded representative of an average of translates of an indicator.
Every invariant probability gives this average the same integral as the indicator. -/
private def RepresentsAverage (G : Type*) [SMul G X] (A : Set X)
    (v : Lp ℝ 2 μ) (f : X → ℝ) : Prop :=
  v =ᵐ[μ] f ∧ Measurable f ∧ (∀ y, ‖f y‖ ≤ 1) ∧
    ∀ ν : Measure X, IsProbabilityMeasure ν → SMulInvariantMeasure G X ν →
      (∫ y, f y ∂ν) = ν.real A

private theorem convex_representable (G : Type*) [SMul G X] (A : Set X) :
    Convex ℝ {v : Lp ℝ 2 μ | ∃ f, RepresentsAverage G A v f} := by
  rintro u ⟨f, huf, hf, hfb, hfi⟩ v ⟨g, hvg, hg, hgb, hgi⟩ a b ha hb hab
  refine ⟨fun y ↦ a * f y + b * g y, ?_, by fun_prop, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v,
      huf, hvg] with y h₁ h₂ h₃ hy hy'
    simp only [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, hy, hy', smul_eq_mul]
  · intro y
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact (add_le_add (mul_le_of_le_one_right ha (hfb y))
      (mul_le_of_le_one_right hb (hgb y))).trans hab.le
  · intro ν hν hG
    have hf' : Integrable f ν := .of_bound hf.aestronglyMeasurable 1 (.of_forall hfb)
    have hg' : Integrable g ν := .of_bound hg.aestronglyMeasurable 1 (.of_forall hgb)
    rw [integral_add (hf'.const_mul a) (hg'.const_mul b), integral_const_mul,
      integral_const_mul, hfi ν hν hG, hgi ν hν hG, ← add_mul, hab, one_mul]

variable {G : Type*} [Group G] [MulAction G X] [MeasurableConstSMul G X]
  [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]

private theorem representsAverage_translate {A : Set X} (hA : MeasurableSet A) (g : G) :
    ∃ f, RepresentsAverage G A
      (lpKoopman ℝ ℝ 2 μ (fun k : G ↦ measurePreserving_smul k μ) g
        (indicatorConstLp 2 hA (measure_ne_top μ A) 1)) f := by
  let s := (g⁻¹ • ·) ⁻¹' A
  have hs : MeasurableSet s := hA.preimage (measurable_const_smul g⁻¹)
  refine ⟨s.indicator 1, ?_, measurable_const.indicator hs, ?_, ?_⟩
  · rw [lpKoopman_apply, Lp.indicatorConstLp_compMeasurePreserving]
    exact indicatorConstLp_coeFn
  · intro y
    simp only [Set.indicator]
    split <;> simp
  · intro ν _ _
    rw [integral_indicator_one hs, measureReal_def, measureReal_def]
    exact congrArg _ ((measurePreserving_smul g⁻¹ ν).measure_preimage hA.nullMeasurableSet)

/-- Convex averages of translates converge almost everywhere to an invariant function. -/
private theorem exists_tendsto_average_indicator {A : Set X} (hA : MeasurableSet A) :
    ∃ (z : X → ℝ) (v : ℕ → Lp ℝ 2 μ) (f : ℕ → X → ℝ),
      Measurable[aeSMulInvariants G μ] z ∧ (∀ n, RepresentsAverage G A (v n) (f n)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (z x)) := by
  let hμ := fun g : G ↦ measurePreserving_smul g μ
  let u := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)
  -- The fixed vector is measurable for the invariant σ-algebra.
  have hπ := isUnitary_lpKoopman (𝕜 := ℝ) (E := ℝ) (hμ := hμ)
  obtain ⟨w, hw, hfix⟩ := hπ.exists_mem_closedConvexHull_mem_invariants u
  have hm := (aestronglyMeasurable_aeSMulInvariants_iff (Lp.aestronglyMeasurable w)
    (fun g : G ↦ (hμ g).quasiMeasurePreserving)).2 (mem_invariants_lpKoopman_iff.mp hfix)
  rw [closedConvexHull_eq_closure_convexHull] at hw
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp hw
  obtain ⟨k, -, hk⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hav (n : ℕ) : ∃ f, RepresentsAverage G A (v (k n)) f := by
    refine convexHull_min ?_ (convex_representable G A) (hv (k n))
    rintro _ ⟨g, rfl⟩
    exact representsAverage_translate hA g
  choose f hf using hav
  refine ⟨hm.mk w, v ∘ k, f, hm.stronglyMeasurable_mk.measurable, hf, ?_⟩
  filter_upwards [hk, hm.ae_eq_mk, ae_all_iff.2 (fun n ↦ (hf n).1)] with x hx he h
  rw [← he]
  exact hx.congr h

/-- A single conull set identifies the value of an invariant test for every
invariant probability carried by that set on which the test is constant.
This also applies to probabilities singular with respect to the original one. -/
theorem exists_conull_indicator_test {A : Set X} (hA : MeasurableSet A) :
    ∃ (z : X → ℝ) (Q : Set X), Measurable[aeSMulInvariants G μ] z ∧ (∀ᵐ x ∂μ, x ∈ Q) ∧
      ∀ ν : Measure X, IsProbabilityMeasure ν → SMulInvariantMeasure G X ν →
        (∀ᵐ x ∂ν, x ∈ Q) → ∀ a, (∀ᵐ x ∂ν, z x = a) → ν.real A = a := by
  obtain ⟨z, v, f, hz, hf, ht⟩ := exists_tendsto_average_indicator (μ := μ) (G := G) hA
  refine ⟨z, {x | Tendsto (fun n ↦ f n x) atTop (𝓝 (z x))}, hz, ht, ?_⟩
  intro ν _ _ hν a ha
  have hlim : ∀ᵐ y ∂ν, Tendsto (fun n ↦ f n y) atTop (𝓝 a) := by
    filter_upwards [hν, ha] with y hy he
    rw [← he]
    exact hy
  have h := tendsto_integral_of_dominated_convergence (F := f) (f := fun _ ↦ a)
    (fun _ ↦ 1) (fun n ↦ (hf n).2.1.aestronglyMeasurable) (integrable_const _)
    (fun n ↦ .of_forall (hf n).2.2.1) hlim
  simp only [integral_const, probReal_univ, one_smul] at h
  exact tendsto_nhds_unique (h.congr (fun n ↦ (hf n).2.2.2 ν inferInstance inferInstance))
    tendsto_const_nhds |>.symm

variable [StandardBorelSpace X]

private theorem ae_component_eq_of_absolutelyContinuous
    {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, SMulInvariantMeasure G X (actionComponentKernel G μ x) →
      ∀ ν : Measure X, IsProbabilityMeasure ν → SMulInvariantMeasure G X ν →
      ν ≪ actionComponentKernel G μ x → ν.real A = (actionComponentKernel G μ x).real A := by
  obtain ⟨z, Q, hz, hQ, htest⟩ := exists_conull_indicator_test (μ := μ) (G := G) hA
  have hle := aeSMulInvariants_le (M := G) (μ := μ)
  filter_upwards [Probability.ae_ae_condExpKernel hle hQ,
    Probability.ae_ae_eq_condExpKernel_of_measurable (μ := μ) hle hz] with x hx he
  intro hi
  have aux (ν : Measure X) [IsProbabilityMeasure ν] [SMulInvariantMeasure G X ν]
      (hν : ν ≪ actionComponentKernel G μ x) : ν.real A = z x :=
    htest _ inferInstance inferInstance (hν.ae_le hx) _ (hν.ae_le he)
  intro ν _ _ hν
  exact (aux ν hν).trans (aux _ .rfl).symm

omit [SMulInvariantMeasure G X μ] in
/-- If almost every component is invariant under the group, almost every component is ergodic.
The countable generating algebra gives one conull set for all invariant events. -/
theorem ae_ergodicSMul_actionComponentKernel_of_ae_smulInvariantMeasure
    (hinv : ∀ᵐ x ∂μ, SMulInvariantMeasure G X (actionComponentKernel G μ x)) :
    ∀ᵐ x ∂μ, ErgodicSMul G X (actionComponentKernel G μ x) := by
  have : SMulInvariantMeasure G X μ := by
    refine ⟨fun g s hs ↦ ?_⟩
    rw [measure_eq_lintegral_actionComponentKernel (M := G) (measurable_const_smul g hs),
      measure_eq_lintegral_actionComponentKernel (M := G) hs]
    exact lintegral_congr_ae (hinv.mono fun _ hx ↦ hx.measure_preimage_smul g hs)
  have h (A : MeasureTheory.ProbabilityMeasureCodeIndex X) :=
    ae_component_eq_of_absolutelyContinuous (G := G) (μ := μ)
      (MeasureTheory.measurableSet_probabilityMeasureCodeIndex A)
  filter_upwards [ae_all_iff.2 h, hinv] with x hx hi
  let ν := actionComponentKernel G μ x
  apply (ergodicSMul_iff_aeSMulInvariants (M := G)).2
  intro s hs
  obtain ⟨hs, hsi⟩ := measurableSet_aeSMulInvariants.mp hs
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hzero : ν s = 0
  · exact Or.inr (ae_iff.2 (by simpa using hzero))
  have hprob := cond_isProbabilityMeasure hzero
  have hinv := SMulInvariantMeasure.cond hs hsi
  -- Conditioning on an invariant event of positive probability leaves the law unchanged.
  have heq : ν[|s] = ν := by
    have hcode : (⟨ν[|s], hprob⟩ : ProbabilityMeasure X) = ⟨ν, inferInstance⟩ := by
      apply MeasureTheory.probabilityMeasureCode_injective
      funext A
      refine (MeasureTheory.probabilityMeasureCode_apply _ A).trans
        (Eq.trans ?_ (MeasureTheory.probabilityMeasureCode_apply _ A).symm)
      exact (measureReal_eq_measureReal_iff (measure_ne_top ν[|s] A.val)
          (measure_ne_top ν A.val)).1
        (hx A hi _ hprob hinv cond_absolutelyContinuous)
    exact congrArg (fun P : ProbabilityMeasure X ↦ (P : Measure X)) hcode
  have hone := cond_apply_self hzero (measure_ne_top _ _)
  rw [heq] at hone
  exact Or.inl (ae_iff.2 ((prob_compl_eq_zero_iff hs).2 hone))

/-- Almost every component of a measure-preserving countable group action is ergodic. -/
theorem ae_ergodicSMul_actionComponentKernel [Countable G] :
    ∀ᵐ x ∂μ, ErgodicSMul G X (actionComponentKernel G μ x) :=
  ae_ergodicSMul_actionComponentKernel_of_ae_smulInvariantMeasure
    ae_smulInvariantMeasure_actionComponentKernel

section

variable {S : Type*} [SMul S X] [SMulInvariantMeasure S X μ]
  [TopologicalSpace S] [FirstCountableTopology S] [TopologicalSpace.SeparableSpace S]
  [TopologicalSpace X] [BorelSpace X] [HasOuterApproxClosed X] [ContinuousSMul S X]

/-- If every almost invariant event for `M` is almost invariant for `S`, almost every
component for `M` is invariant under all of `S`. A countable dense set suffices. -/
theorem ae_smulInvariantMeasure_actionComponentKernel_of_le {M : Type*} [SMul M X]
    (h : aeSMulInvariants M μ ≤ aeSMulInvariants S μ) :
    ∀ᵐ x ∂μ, SMulInvariantMeasure S X (actionComponentKernel M μ x) := by
  obtain ⟨D, hc, hd⟩ := TopologicalSpace.exists_countable_dense S
  have := hc.to_subtype
  have hdense (d : D) : ∀ᵐ x ∂μ,
      (actionComponentKernel M μ x).map (d.val • ·) = actionComponentKernel M μ x :=
    Probability.map_condExpKernel_ae_eq_of_invariant (measurePreserving_smul d.val μ)
      fun _ hs ↦ (measurableSet_aeSMulInvariants.1 (h _ hs)).2 d.val
  filter_upwards [ae_all_iff.2 hdense] with x hx
  let ν := actionComponentKernel M μ x
  have hsub : D ⊆ {g : S | ν.map (g • ·) = ν} := fun g hg ↦ hx ⟨g, hg⟩
  have hall := closure_minimal hsub (Measure.isClosed_setOf_map_smul_eq_self ν)
  rw [hd.closure_eq] at hall
  refine ⟨fun g s hs ↦ ?_⟩
  have hg : ν.map (g • ·) = ν := hall (mem_univ g)
  rw [← Measure.map_apply (measurable_const_smul g) hs, hg]

end

variable [TopologicalSpace G] [FirstCountableTopology G] [TopologicalSpace.SeparableSpace G]
  [TopologicalSpace X] [BorelSpace X] [HasOuterApproxClosed X] [ContinuousSMul G X]

omit [MeasurableConstSMul G X] in
/-- Almost every component of a continuous measure-preserving action of a separable
first-countable group is ergodic. -/
theorem ae_ergodicSMul_actionComponentKernel_of_continuousSMul :
    ∀ᵐ x ∂μ, ErgodicSMul G X (actionComponentKernel G μ x) :=
  ae_ergodicSMul_actionComponentKernel_of_ae_smulInvariantMeasure
    (ae_smulInvariantMeasure_actionComponentKernel_of_le le_rfl)

end TauCeti
