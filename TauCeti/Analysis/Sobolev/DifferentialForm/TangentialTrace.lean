/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Tangent
public import TauCeti.Analysis.InnerProductSpace.Covector
import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Projection
import TauCeti.Analysis.Normed.Module.Alternating.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.SpecialFunctions.Projection
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Tangential trace of differential forms

On a Lipschitz boundary the tangential trace of a continuous form is its restriction to the
approximate tangent plane. We represent the restriction by an ambient covector, extending by
zero in the normal direction. This keeps the target fixed as the plane varies and allows
integration against surface measure. Only boundary values of the field matter.

* `Set.IsLipschitzDomain.ae_tangentialTrace` identifies this representative with restriction
  to the approximate tangent plane.
* `Set.tangentialTrace_eq_iff_wedgeCovector_eq` tests matching traces via exterior multiplication
  by the normal covector, the operation appearing in the weak derivative of a jump.
* `Set.IsLipschitzDomain.memLp_tangentialTrace` gives all surface integrability exponents
  for continuous data on a bounded frontier.
-/

public noncomputable section

open MeasureTheory Module TauCeti TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k l : ℕ} (Ω : Set V)

/-- Tangential trace, represented by pulling back along orthogonal projection onto the
hyperplane perpendicular to the measure-theoretic outer normal. This function on the ambient
space is intended for use almost everywhere on the frontier. -/
def tangentialTrace (u : V → Covector V k) (x : V) : Covector V k :=
  Covector.toCovector ((u x).ofCovector.compContinuousLinearMap
    (ℝ ∙ outerNormal volume ⊤ Ω x)ᗮ.starProjection)

theorem tangentialTrace_apply (u : V → Covector V k) (x : V) :
    Ω.tangentialTrace u x = Covector.toCovector ((u x).ofCovector.compContinuousLinearMap
      (ℝ ∙ outerNormal volume ⊤ Ω x)ᗮ.starProjection) :=
  (rfl)

@[simp]
theorem ofCovector_tangentialTrace (u : V → Covector V k) (x : V) :
    (Ω.tangentialTrace u x).ofCovector = (u x).ofCovector.compContinuousLinearMap
      (ℝ ∙ outerNormal volume ⊤ Ω x)ᗮ.starProjection := by
  rw [tangentialTrace_apply, Covector.ofCovector_toCovector]

@[simp]
theorem tangentialTrace_zero : Ω.tangentialTrace (0 : V → Covector V k) = 0 := by
  ext x v
  simp

@[simp]
theorem tangentialTrace_add (u v : V → Covector V k) :
    Ω.tangentialTrace (u + v) = Ω.tangentialTrace u + Ω.tangentialTrace v := by
  ext x w
  simp

@[simp]
theorem tangentialTrace_sub (u v : V → Covector V k) :
    Ω.tangentialTrace (u - v) = Ω.tangentialTrace u - Ω.tangentialTrace v := by
  ext x w
  simp

@[simp]
theorem tangentialTrace_smul (c : ℝ) (u : V → Covector V k) :
    Ω.tangentialTrace (c • u) = c • Ω.tangentialTrace u := by
  ext x w
  simp

/-- Scalar forms restrict by evaluation alone. -/
@[simp]
theorem tangentialTrace_degree_zero (u : V → Covector V 0) : Ω.tangentialTrace u = u := by
  ext x v
  rw [ofCovector_tangentialTrace, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg (u x).ofCovector (Subsingleton.elim _ v)

/-- The trace of a one-form is dual to the tangential component of its dual vector. -/
theorem tangentialTrace_ofVector (g : V → V) (x : V) :
    Ω.tangentialTrace (fun y ↦ Covector.ofVector V (g y)) x =
      Covector.ofVector V ((ℝ ∙ outerNormal volume ⊤ Ω x)ᗮ.starProjection (g x)) := by
  ext v
  simp [Submodule.inner_starProjection_left_eq_right, inner_sub_right]

/-- On a tuple of tangent vectors the trace evaluates to the original form. -/
theorem tangentialTrace_apply_of_mem (u : V → Covector V k) {x : V} {v : Fin k → V}
    (hv : ∀ i, v i ∈ (ℝ ∙ outerNormal volume ⊤ Ω x)ᗮ) :
    (Ω.tangentialTrace u x).ofCovector v = (u x).ofCovector v := by
  rw [ofCovector_tangentialTrace, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg (u x).ofCovector (funext fun i ↦ Submodule.starProjection_eq_self_iff.mpr (hv i))

/-- Two traces agree exactly when the forms agree on all tangent tuples. -/
theorem tangentialTrace_eq_iff {u v : V → Covector V k} {x : V} :
    Ω.tangentialTrace u x = Ω.tangentialTrace v x ↔
      ∀ w : Fin k → V, (∀ i, w i ∈ (ℝ ∙ outerNormal volume ⊤ Ω x)ᗮ) →
        (u x).ofCovector w = (v x).ofCovector w := by
  constructor
  · intro h w hw
    rw [← Ω.tangentialTrace_apply_of_mem u hw, ← Ω.tangentialTrace_apply_of_mem v hw, h]
  · intro h
    ext w
    simp only [ofCovector_tangentialTrace, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact h _ fun i ↦ Submodule.starProjection_apply_mem _ _

@[simp]
theorem tangentialTrace_tangentialTrace (u : V → Covector V k) :
    Ω.tangentialTrace (Ω.tangentialTrace u) = Ω.tangentialTrace u := by
  funext x
  exact Ω.tangentialTrace_eq_iff.mpr fun _ ↦ Ω.tangentialTrace_apply_of_mem u

/-- Restriction to the tangent plane commutes with exterior products. -/
theorem tangentialTrace_wedge (u : V → Covector V k) (v : V → Covector V l) (x : V) :
    Ω.tangentialTrace (fun y ↦ Covector.toCovector ((u y).ofCovector.wedge (v y).ofCovector)) x =
      Covector.toCovector ((Ω.tangentialTrace u x).ofCovector.wedge
        (Ω.tangentialTrace v x).ofCovector) := by
  apply Covector.ext
  simp [ContinuousAlternatingMap.wedge_compContinuousLinearMap]

/-- The normal wedge is unchanged by taking the trace. -/
theorem wedgeCovector_tangentialTrace (u : V → Covector V k) (x : V) :
    wedgeCovector (outerNormal volume ⊤ Ω x) k (Ω.tangentialTrace u x).ofCovector =
      wedgeCovector (outerNormal volume ⊤ Ω x) k (u x).ofCovector := by
  rw [ofCovector_tangentialTrace, wedgeCovector_compContinuousLinearMap_starProjection]

variable {Ω}

/-- At a point with nonzero normal, the normal wedge detects equality of tangential traces. -/
theorem tangentialTrace_eq_iff_wedgeCovector_eq {u v : V → Covector V k} {x : V}
    (hν : outerNormal volume ⊤ Ω x ≠ 0) :
    Ω.tangentialTrace u x = Ω.tangentialTrace v x ↔
      wedgeCovector (outerNormal volume ⊤ Ω x) k (u x).ofCovector =
        wedgeCovector (outerNormal volume ⊤ Ω x) k (v x).ofCovector := by
  constructor
  · intro h
    rw [← Ω.wedgeCovector_tangentialTrace u x, ← Ω.wedgeCovector_tangentialTrace v x, h]
  · intro h
    have he := congrArg (fun a ↦ ContinuousAlternatingMap.curryLeft a (outerNormal volume ⊤ Ω x)) h
    apply Covector.ext
    simp only [curryLeft_wedgeCovector_self] at he
    rw [ofCovector_tangentialTrace, ofCovector_tangentialTrace]
    exact (smul_right_inj (pow_ne_zero 2 (norm_ne_zero_iff.mpr hν))).mp he

/-- The discarded normal component is Gram-orthogonal to the trace. -/
theorem inner_sub_tangentialTrace (Ω : Set V) (u v : V → Covector V k) (x : V) :
    ⟪u x - Ω.tangentialTrace u x, Ω.tangentialTrace v x⟫ = 0 := by
  by_cases hn : outerNormal volume ⊤ Ω x = 0
  · have h : Ω.tangentialTrace u x = u x := by
      ext w
      simp [hn, Submodule.span_zero_singleton, Submodule.starProjection_top]
    simp [h]
  have hw := alternatingFormInner_wedgeCovector (outerNormal volume ⊤ Ω x)
    (u x - Ω.tangentialTrace u x).ofCovector (wedgeCovector (outerNormal volume ⊤ Ω x) k
      (v x).ofCovector)
  rw [curryLeft_wedgeCovector_self, ← ofCovector_tangentialTrace, map_smul, smul_eq_mul] at hw
  rw [Covector.ofCovector_sub, map_sub, wedgeCovector_tangentialTrace, sub_self,
    map_zero, LinearMap.zero_apply] at hw
  rw [Covector.inner_eq_alternatingFormInner, Covector.ofCovector_sub]
  exact (mul_eq_zero.mp hw.symm).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))

/-- Tangential restriction is contractive in the Gram norm. -/
theorem norm_tangentialTrace_le (Ω : Set V) (u : V → Covector V k) (x : V) :
    ‖Ω.tangentialTrace u x‖ ≤ ‖u x‖ := by
  have h := norm_sub_sq_real (u x) (Ω.tangentialTrace u x)
  rw [inner_eq_norm_sq_right_iff.mpr (Ω.inner_sub_tangentialTrace u u x)] at h
  nlinarith [sq_nonneg ‖u x - Ω.tangentialTrace u x‖, norm_nonneg (u x)]

/-- Tangential projection preserves strong measurability up to null sets under any measure. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.tangentialTrace {μ : Measure V}
    {u : V → Covector V k} (hu : AEStronglyMeasurable u μ) (Ω : Set V) :
    AEStronglyMeasurable (Ω.tangentialTrace u) μ := by
  borelize (V →L[ℝ] V)
  have hP : Measurable fun x ↦ (ℝ ∙ outerNormal volume ⊤ Ω x)ᗮ.starProjection := by
    simp only [Submodule.starProjection_orthogonal]
    refine measurable_const.sub (measurable_starProjection_span
      (v := fun _ : Unit ↦ outerNormal volume ⊤ Ω) (fun _ ↦ measurable_outerNormal) ?_)
    intro x
    simp
  have hc : Continuous fun p : (V [⋀^Fin k]→L[ℝ] ℝ) × (V →L[ℝ] V) ↦
      p.1.compContinuousLinearMap p.2 :=
    continuous_fst.compContinuousLinearMap continuous_snd
  refine ((Covector.ofCovectorL V k).symm.continuous.comp_aestronglyMeasurable
    (hc.comp_aestronglyMeasurable
      (((Covector.ofCovectorL V k).continuous.comp_aestronglyMeasurable hu).prodMk
        hP.aestronglyMeasurable))).congr (ae_of_all _ fun x ↦ ?_)
  simp only [Covector.ofCovectorL_apply, Covector.ofCovectorL_symm_apply,
    tangentialTrace_apply]

/-- Taking the tangential part preserves `Lᵖ` for any measure, in particular surface measure. -/
theorem _root_.MeasureTheory.MemLp.tangentialTrace {μ : Measure V}
    {u : V → Covector V k} {p : ℝ≥0∞} (hu : MemLp u p μ) (Ω : Set V) :
    MemLp (Ω.tangentialTrace u) p μ :=
  hu.of_le (hu.aestronglyMeasurable.tangentialTrace Ω)
    (ae_of_all _ (Ω.norm_tangentialTrace_le u))

namespace IsLipschitzDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Almost everywhere on the frontier, the trace is the restriction to the approximate
tangent hyperplane of surface measure, extended by orthogonal projection. The same
codimension-one plane works for every degree and every field. -/
theorem ae_tangentialTrace (hΩ : Ω.IsLipschitzDomain E) :
    ∀ᵐ x ∂(μHE[finrank ℝ V - 1] : Measure V).restrict (frontier Ω),
      ∃ T : Submodule ℝ V, finrank ℝ T + 1 = finrank ℝ V ∧
        ((μHE[finrank ℝ V - 1] : Measure V).restrict (frontier Ω)).HasApproxTangentSpace x T 1 ∧
        ∀ (k : ℕ) (u : V → Covector V k),
          (Ω.tangentialTrace u x).ofCovector =
            (u x).ofCovector.compContinuousLinearMap T.starProjection := by
  have hν : ∀ᵐ x ∂(μHE[finrank ℝ V - 1] : Measure V).restrict (frontier Ω),
      ‖outerNormal volume ⊤ Ω x‖ = 1 := by
    simpa using hΩ.ae_norm_outerNormal_eq_one (μ := volume) ⊤
  filter_upwards [hΩ.ae_hasApproxTangentSpace_frontier, hν] with x hx hn
  refine ⟨_, ?_, hx, fun _ u ↦ Ω.ofCovector_tangentialTrace u x⟩
  have hdim := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ outerNormal volume ⊤ Ω x)
  rwa [finrank_span_singleton (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)), add_comm] at hdim

/-- Top-degree and higher forms have zero tangential trace almost everywhere. -/
theorem tangentialTrace_ae_eq_zero (hΩ : Ω.IsLipschitzDomain E) (hk : finrank ℝ V ≤ k)
    (u : V → Covector V k) :
    Ω.tangentialTrace u =ᵐ[(μHE[finrank ℝ V - 1] : Measure V).restrict (frontier Ω)] 0 := by
  filter_upwards [hΩ.ae_tangentialTrace] with x hx
  obtain ⟨T, hdim, -, hT⟩ := hx
  apply Covector.ext
  rw [hT, Pi.zero_apply, Covector.ofCovector_zero]
  apply ContinuousAlternatingMap.compContinuousLinearMap_eq_zero_of_finrank_range_lt
  rw [Submodule.range_starProjection, Fintype.card_fin]
  omega

/-- A continuous form on a bounded Lipschitz frontier has tangential trace in every
surface `Lᵖ`, including `L∞`. Continuity on the closure suffices by restriction. -/
theorem memLp_tangentialTrace (hΩ : Ω.IsLipschitzDomain E)
    (hb : Bornology.IsBounded (frontier Ω)) {u : V → Covector V k}
    (hu : ContinuousOn u (frontier Ω)) (p : ℝ≥0∞) :
    MemLp (Ω.tangentialTrace u) p ((μHE[finrank ℝ V - 1] : Measure V).restrict (frontier Ω)) := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  have : IsFiniteMeasure ((μHE[finrank ℝ V - 1] : Measure V).restrict (frontier Ω)) :=
    isFiniteMeasure_restrict.mpr (hΩ.euclideanHausdorffMeasure_frontier_lt_top hb).ne
  apply MemLp.tangentialTrace
  exact (hu.memLp_top_restrict_of_subset_isCompact
    (Metric.isCompact_of_isClosed_isBounded isClosed_frontier hb) isClosed_frontier.measurableSet
    Subset.rfl).mono_exponent le_top

end IsLipschitzDomain

end Set
