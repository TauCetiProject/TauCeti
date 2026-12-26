/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding
import TauCeti.Probability.Kernel.ConditionalExpectation
import TauCeti.RepresentationTheory.Continuous.LpKoopman.Pullback
import TauCeti.RepresentationTheory.Continuous.Unitary.OrbitConvexHull

/-!
# Ergodic decomposition for monoid actions

The kernel `actionComponentKernel G μ` conditions a finite invariant measure on the
invariant σ-algebra. We prove that almost every component is ergodic for a countable
monoid or for a continuous action of a separable first-countable monoid.

The theorem `ae_eq_map_actionComponentKernel` transfers a selector on ergodic
probabilities to the image of almost every component under a measurable map.

The main step is `ae_ergodicSMul_actionComponentKernel_of_ae_smulInvariantMeasure`.
It suffices to prove that almost every component is invariant. Convex combinations of
translates of indicators in `L²` give tests on one conull set. A countable family of
these tests identifies a component with its conditional law on any invariant event
of positive measure. This proves ergodicity without a Følner sequence.

For a continuous action we first obtain invariance on a countable dense set.
The parameters that preserve the component form a closed set. Thus all parameters preserve it.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §7.
* `TauCeti.Probability.Ergodic.Decomposition` uses the conditional law and a countable
  family of tests for a single endomorphism.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A bounded measurable representative whose integral against each invariant
probability equals the integral of the indicator of `A`. -/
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
    simpa only [smul_eq_mul] using mem_closedBall_zero_iff.mp
      (convex_closedBall (0 : ℝ) 1 (mem_closedBall_zero_iff.mpr (hfb y))
        (mem_closedBall_zero_iff.mpr (hgb y)) ha hb hab)
  · intro ν hν hG
    have hf' : Integrable f ν := .of_bound hf.aestronglyMeasurable 1 (.of_forall hfb)
    have hg' : Integrable g ν := .of_bound hg.aestronglyMeasurable 1 (.of_forall hgb)
    rw [integral_add (hf'.const_mul a) (hg'.const_mul b), integral_const_mul,
      integral_const_mul, hfi ν hν hG, hgi ν hν hG, ← add_mul, hab, one_mul]

variable {G : Type*} [Monoid G] [MulAction G X] [MeasurableConstSMul G X]
  [SMulInvariantMeasure G X μ]

private theorem representsAverage_translate {A : Set X} (hA : MeasurableSet A)
    (hμA : μ A ≠ ∞) (g : Gᵐᵒᵖ) :
    ∃ f, RepresentsAverage G A
      (lpPullback ℝ ℝ 2 μ (fun k : G ↦ measurePreserving_smul k μ) g
        (indicatorConstLp 2 hA.nullMeasurableSet hμA 1)) f := by
  let s := (g.unop • ·) ⁻¹' A
  have hs : MeasurableSet s := hA.preimage (measurable_const_smul g.unop)
  refine ⟨s.indicator 1, ?_, measurable_const.indicator hs, ?_, ?_⟩
  · rw [lpPullback_indicatorConstLp (hA := hA)]
    exact indicatorConstLp_coeFn
  · intro y
    simpa using norm_indicator_le_norm_self (s := s) (1 : X → ℝ) y
  · intro ν _ _
    rw [integral_indicator_one hs]
    exact (measurePreserving_smul g.unop ν).measureReal_preimage hA.nullMeasurableSet

/-- Some sequence of bounded representatives with the prescribed integrals converges
almost everywhere to a function measurable for the invariant σ-algebra. -/
private theorem exists_tendsto_average_indicator {A : Set X} (hA : MeasurableSet A)
    (hμA : μ A ≠ ∞) :
    ∃ (z : X → ℝ) (v : ℕ → Lp ℝ 2 μ) (f : ℕ → X → ℝ),
      Measurable[aeSMulInvariants G μ] z ∧ (∀ n, RepresentsAverage G A (v n) (f n)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (z x)) := by
  let hμ := fun g : G ↦ measurePreserving_smul g μ
  let u := indicatorConstLp 2 hA.nullMeasurableSet hμA (1 : ℝ)
  -- The fixed vector is measurable for the invariant σ-algebra.
  have hπ : (lpPullback ℝ ℝ 2 μ hμ).IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map _).2 norm_lpPullback_apply
  obtain ⟨w, hw, hfix⟩ := hπ.exists_mem_closedConvexHull_mem_invariants u
  have hm := (aestronglyMeasurable_aeSMulInvariants_iff (Lp.aestronglyMeasurable w)
    (fun g : G ↦ (hμ g).quasiMeasurePreserving)).2 (mem_invariants_lpPullback_iff.mp hfix)
  rw [closedConvexHull_eq_closure_convexHull] at hw
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp hw
  obtain ⟨k, -, hk⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hav (n : ℕ) : ∃ f, RepresentsAverage G A (v (k n)) f := by
    refine convexHull_min ?_ (convex_representable G A) (hv (k n))
    rintro _ ⟨g, rfl⟩
    exact representsAverage_translate hA hμA g
  choose f hf using hav
  refine ⟨hm.mk w, v ∘ k, f, hm.stronglyMeasurable_mk.measurable, hf, ?_⟩
  filter_upwards [hk, hm.ae_eq_mk, ae_all_iff.2 (fun n ↦ (hf n).1)] with x hx he h
  rw [← he]
  exact hx.congr h

/-- There are an `aeSMulInvariants G μ`-measurable function `z` and a set `Q` of full
`μ`-measure with the following property. If an invariant probability `ν` gives full measure
to `Q` and `z = a` almost everywhere for `ν`, then `ν.real A = a`. This holds even if `ν`
is singular with respect to `μ`. -/
theorem _root_.MeasurableSet.exists_measurable_aeSMulInvariants_measureReal_eq
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) :
    ∃ (z : X → ℝ) (Q : Set X), Measurable[aeSMulInvariants G μ] z ∧ (∀ᵐ x ∂μ, x ∈ Q) ∧
      ∀ ν : Measure X, IsProbabilityMeasure ν → SMulInvariantMeasure G X ν →
        (∀ᵐ x ∂ν, x ∈ Q) → ∀ a, (∀ᵐ x ∂ν, z x = a) → ν.real A = a := by
  obtain ⟨z, v, f, hz, hf, ht⟩ := exists_tendsto_average_indicator (G := G) hA hμA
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

variable [StandardBorelSpace X] [IsFiniteMeasure μ]

private theorem ae_component_eq_of_absolutelyContinuous
    {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, SMulInvariantMeasure G X (actionComponentKernel G μ x) →
      ∀ ν : Measure X, IsProbabilityMeasure ν → SMulInvariantMeasure G X ν →
      ν ≪ actionComponentKernel G μ x → ν.real A = (actionComponentKernel G μ x).real A := by
  obtain ⟨z, Q, hz, hQ, htest⟩ :=
    hA.exists_measurable_aeSMulInvariants_measureReal_eq (G := G) (measure_ne_top μ A)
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
/-- If almost every component is invariant under the monoid, almost every component is ergodic. -/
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
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp hzero)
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
  have hmem := ae_cond_mem (μ := ν) hs
  rw [heq] at hmem
  exact Or.inl hmem

/-- Almost every component of a measure-preserving countable monoid action is ergodic. -/
theorem ae_ergodicSMul_actionComponentKernel [Countable G] :
    ∀ᵐ x ∂μ, ErgodicSMul G X (actionComponentKernel G μ x) :=
  ae_ergodicSMul_actionComponentKernel_of_ae_smulInvariantMeasure
    ae_smulInvariantMeasure_actionComponentKernel

variable [TopologicalSpace G] [FirstCountableTopology G] [TopologicalSpace.SeparableSpace G]
  [TopologicalSpace X] [BorelSpace X] [HasOuterApproxClosed X] [ContinuousSMul G X]

omit [MeasurableConstSMul G X] in
/-- Almost every component of a continuous measure-preserving action of a separable
first-countable monoid is ergodic. -/
theorem ae_ergodicSMul_actionComponentKernel_of_continuousSMul :
    ∀ᵐ x ∂μ, ErgodicSMul G X (actionComponentKernel G μ x) :=
  ae_ergodicSMul_actionComponentKernel_of_ae_smulInvariantMeasure
    (ae_smulInvariantMeasure_actionComponentKernel_of_le le_rfl)

end TauCeti

namespace TauCeti

/-- Suppose almost every component of `μ` is ergodic and `f` maps `μ`-almost every point
into `S`. Suppose also that for each ergodic probability `η` carried by `f ⁻¹' S`,
`F (f x) = η.map f` for `η`-almost every `x`. Then for `μ`-almost every `x`, the value
`F (f x)` is the image under `f` of the component at `x`. -/
theorem ae_eq_map_actionComponentKernel (G : Type*) {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [SMul G X] {μ : Measure X} [IsFiniteMeasure μ]
    (hG : ∀ᵐ x ∂μ, ErgodicSMul G X (actionComponentKernel G μ x))
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {F : Y → Measure Y} (hF : Measurable F)
    {f : X → Y} (hf : Measurable f) {S : Set Y}
    (hs : ∀ᵐ x ∂μ, f x ∈ S)
    (hsel : ∀ η : Measure X, IsProbabilityMeasure η → ErgodicSMul G X η →
      (∀ᵐ x ∂η, f x ∈ S) → ∀ᵐ x ∂η, F (f x) = η.map f) :
    ∀ᵐ x ∂μ, F (f x) = (actionComponentKernel G μ x).map f := by
  have he : ∀ᵐ x ∂μ, ∀ᵐ y ∂actionComponentKernel G μ x,
      F (f y) = (actionComponentKernel G μ x).map f := by
    filter_upwards [Probability.ae_ae_condExpKernel (aeSMulInvariants_le (M := G)) hs, hG]
      with x hx hx'
    exact hsel _ inferInstance hx' hx
  have ht (A : MeasureTheory.ProbabilityMeasureCodeIndex Y) : ∀ᵐ x ∂μ,
      F (f x) A.val = (actionComponentKernel G μ x).map f A.val := by
    have hm := MeasureTheory.measurableSet_probabilityMeasureCodeIndex A
    have hm' := Kernel.measurable_coe (actionComponentKernel G μ) (hf hm)
    simp only [Measure.map_apply hf hm]
    apply hm'.ae_of_ae_condExpKernel (p := fun x v ↦ F (f x) A.val = v) aeSMulInvariants_le
      (measurableSet_eq_fun ((Measure.measurable_coe hm).comp (hF.comp hf))
        (hm'.mono aeSMulInvariants_le le_rfl))
    filter_upwards [he] with x hx
    filter_upwards [hx] with y hy
    rw [hy, Measure.map_apply hf hm]
  filter_upwards [ae_all_iff.mpr ht] with x hx
  have : IsProbabilityMeasure ((actionComponentKernel G μ x).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  exact (Measure.ext_of_probabilityMeasureCodeIndex fun i ↦ (hx i).symm).symm

end TauCeti
