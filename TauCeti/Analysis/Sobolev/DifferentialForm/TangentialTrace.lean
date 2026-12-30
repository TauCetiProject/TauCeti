/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Tangent
public import TauCeti.Analysis.InnerProductSpace.Covector
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Projection
import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane.Field
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Tangential trace of differential forms

`Set.tangentialTrace S d u` restricts a form to the approximate tangent planes of a
`d`-dimensional surface `S`. As for `TauCeti.tangentialFDeriv`, precomposition with the
orthogonal projection realizes the restriction in a fixed ambient space. On a countably rectifiable,
null-measurable set with locally finite surface measure this preserves almost everywhere
strong measurability. It lets us compare traces from different sides of an interface.

For a Lipschitz domain `Ω` use `S = frontier Ω` and `d = finrank ℝ V - 1`. The trace is
contractive pointwise for the Gram norm. For forms continuous up to a bounded boundary it
belongs to every surface Lᵖ space. Almost everywhere on the boundary equality of traces
is equivalent to equality after wedging with the outer normal covector.
-/

public noncomputable section

open MeasureTheory Module TauCeti
open scoped ENNReal RealInnerProductSpace

namespace Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k : ℕ}

/-- Restriction of a differential form to the approximate tangent `d`-plane of `S`,
represented by an ambient form annihilating normal vectors. Only the values on `S` are
used for the surface trace. Where there is no approximate plane we project to `⊥`. -/
def tangentialTrace (S : Set V) (d : ℕ) :
    (V → Covector V k) →ₗ[ℝ] (V → Covector V k) where
  toFun u x := Covector.toCovector
    ((u x).ofCovector.compContinuousLinearMap (approximateTangentProjection d S x))
  map_add' u v := by ext; simp
  map_smul' c u := by ext; simp

variable (S : Set V) (d : ℕ)

/-- The ambient alternating form representing the trace. -/
@[simp]
theorem ofCovector_tangentialTrace (u : V → Covector V k) (x : V) :
    (S.tangentialTrace d u x).ofCovector =
      (u x).ofCovector.compContinuousLinearMap (approximateTangentProjection d S x) := (rfl)

/-- On tangent vectors the trace evaluates to the original form. -/
theorem tangentialTrace_apply_of_mem (u : V → Covector V k) {x : V} {v : Fin k → V}
    (hv : ∀ i, v i ∈ approximateTangentPlane d S x) :
    (S.tangentialTrace d u x).ofCovector v = (u x).ofCovector v := by
  rw [ofCovector_tangentialTrace, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    approximateTangentProjection_eq]
  exact congrArg (u x).ofCovector (funext fun i ↦ Submodule.starProjection_eq_self_iff.mpr (hv i))

/-- Two traces agree at a point exactly when all their tangential evaluations agree. -/
theorem tangentialTrace_eq_iff {u v : V → Covector V k} {x : V} :
    S.tangentialTrace d u x = S.tangentialTrace d v x ↔
      ∀ w : Fin k → V, (∀ i, w i ∈ approximateTangentPlane d S x) →
        (u x).ofCovector w = (v x).ofCovector w := by
  constructor
  · intro h w hw
    rw [← S.tangentialTrace_apply_of_mem d u hw, ← S.tangentialTrace_apply_of_mem d v hw, h]
  · intro h
    ext w
    simp only [ofCovector_tangentialTrace, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      approximateTangentProjection_eq]
    exact h _ fun i ↦ Submodule.starProjection_apply_mem _ _

/-- Taking the trace a second time has no effect. -/
@[simp]
theorem tangentialTrace_tangentialTrace (u : V → Covector V k) :
    S.tangentialTrace d (S.tangentialTrace d u) = S.tangentialTrace d u := by
  funext x
  exact (S.tangentialTrace_eq_iff d).mpr fun _ hw ↦ S.tangentialTrace_apply_of_mem d u hw

/-- Tracing a scalar leaves its value unchanged. -/
@[simp]
theorem tangentialTrace_degree_zero (u : V → Covector V 0) : S.tangentialTrace d u = u := by
  ext x v
  exact S.tangentialTrace_apply_of_mem d u fun i ↦ Fin.elim0 i

/-- In degree one, tracing the metric dual of a vector field gives the metric dual of
its tangential projection. -/
theorem tangentialTrace_ofVector (u : V → V) (x : V) :
    S.tangentialTrace d (fun y ↦ Covector.ofVector V (u y)) x =
      Covector.ofVector V (approximateTangentProjection d S x (u x)) := by
  ext v
  simp only [ofCovector_tangentialTrace, Covector.ofVector_apply, Covector.ofCovector_toCovector,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, approximateTangentProjection_eq]
  simp [Submodule.inner_starProjection_left_eq_right]

/-- A degree higher than the surface dimension has zero tangential trace. -/
theorem tangentialTrace_eq_zero_of_lt {d : ℕ} (h : d < k) (u : V → Covector V k) :
    S.tangentialTrace d u = 0 := by
  funext x
  apply Covector.ext
  rw [ofCovector_tangentialTrace, Pi.zero_apply, Covector.ofCovector_zero,
    approximateTangentProjection_eq]
  apply ContinuousAlternatingMap.compContinuousLinearMap_eq_zero_of_finrank_range_lt
  rw [Fintype.card_fin, Submodule.range_starProjection]
  by_cases hp : ∃ P, IsApproximateTangentPlane d S x P
  · rwa [(isApproximateTangentPlane_approximateTangentPlane hp).finrank_eq]
  · rw [approximateTangentPlane_eq_bot_of_not_exists hp, finrank_bot]
    omega

/-- The pointwise projection defining the trace is self-adjoint in the Gram metric. -/
theorem inner_tangentialTrace_left (u v : V → Covector V k) (x : V) :
    ⟪S.tangentialTrace d u x, v x⟫ = ⟪u x, S.tangentialTrace d v x⟫ := by
  simp only [Covector.inner_eq_alternatingFormInner, ofCovector_tangentialTrace,
    approximateTangentProjection_eq, Submodule.alternatingFormInner_comp_starProjection]

/-- Restriction to the tangent plane is a contraction for the Gram norm. -/
theorem norm_tangentialTrace_le (u : V → Covector V k) (x : V) :
    ‖S.tangentialTrace d u x‖ ≤ ‖u x‖ := by
  rcases (norm_nonneg (S.tangentialTrace d u x)).eq_or_lt with h | h
  · exact h.symm.le.trans (norm_nonneg _)
  apply le_of_mul_le_mul_right _ h
  rw [← sq, ← real_inner_self_eq_norm_sq, inner_tangentialTrace_left,
    tangentialTrace_tangentialTrace]
  exact real_inner_le_norm _ _

end Set

namespace TauCeti.CountablyRectifiable

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k d : ℕ} {S T : Set V}
  [IsLocallyFiniteMeasure (μHE[d].restrict S)]

/-- Tangential projection preserves strong measurability up to a surface-null set. -/
theorem aestronglyMeasurable_tangentialTrace (hS : CountablyRectifiable d S)
    (hm : NullMeasurableSet S μHE[d]) {u : V → Covector V k}
    (hu : AEStronglyMeasurable u (μHE[d].restrict S)) :
    AEStronglyMeasurable (S.tangentialTrace d u) (μHE[d].restrict S) := by
  let e := Covector.ofCovectorL V k
  have hc : Continuous (fun p : (V →L[ℝ] V) × Covector V k ↦
      e.symm (ContinuousAlternatingMap.compContinuousLinearMapCLM p.1 (e p.2))) :=
    e.symm.continuous.comp
      ((ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp
        continuous_fst).clm_apply
        (e.continuous.comp continuous_snd))
  refine (hc.comp_aestronglyMeasurable
    ((hS.aemeasurable_approximateTangentProjection hm).aestronglyMeasurable.prodMk hu)).congr ?_
  filter_upwards with x
  apply Covector.ext
  simp [e]

/-- Tangential restriction preserves every surface Lᵖ class, including `p = ∞`. -/
theorem memLp_tangentialTrace (hS : CountablyRectifiable d S) (hm : NullMeasurableSet S μHE[d])
    {u : V → Covector V k} {p : ℝ≥0∞} (hu : MemLp u p (μHE[d].restrict S)) :
    MemLp (S.tangentialTrace d u) p (μHE[d].restrict S) :=
  hu.mono (hS.aestronglyMeasurable_tangentialTrace hm hu.aestronglyMeasurable)
    (.of_forall (S.norm_tangentialTrace_le d u))

/-- On the common part of two rectifiable surfaces the traces of a single ambient form
agree almost everywhere, independently of the choice of surface. -/
theorem tangentialTrace_ae_eq_on_inter [IsLocallyFiniteMeasure (μHE[d].restrict T)]
    (hS : CountablyRectifiable d S) (hT : CountablyRectifiable d T)
    (hSm : NullMeasurableSet S μHE[d]) (hTm : NullMeasurableSet T μHE[d])
    (u : V → Covector V k) :
    S.tangentialTrace d u =ᵐ[μHE[d].restrict (S ∩ T)] T.tangentialTrace d u := by
  have he := (isTangentPlaneField_approximateTangentPlane hS hSm).ae_eq_of_mem_inter
    (isTangentPlaneField_approximateTangentPlane hT hTm) hS hSm hTm
  rw [Filter.EventuallyEq, ae_restrict_iff'₀ (hSm.inter hTm)]
  filter_upwards [he] with x hx hxST
  apply Covector.ext
  simp only [Set.ofCovector_tangentialTrace, approximateTangentProjection_eq, hx hxST.1 hxST.2]

end TauCeti.CountablyRectifiable

namespace Set.IsLipschitzDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k : ℕ} {Ω : Set V}

/-- A form continuous on the bounded boundary of a Lipschitz domain has tangential
trace in every Lᵖ space for surface measure. -/
theorem memLp_tangentialTrace (hΩ : Ω.IsLipschitzDomain E) (hb : Bornology.IsBounded (frontier Ω))
    {u : V → Covector V k} (hu : ContinuousOn u (frontier Ω)) (p : ℝ≥0∞) :
    MemLp ((frontier Ω).tangentialTrace (finrank ℝ V - 1) u) p
      (μHE[finrank ℝ V - 1].restrict (frontier Ω)) := by
  have : IsFiniteMeasure (μHE[finrank ℝ V - 1].restrict (frontier Ω)) :=
    isFiniteMeasure_restrict.mpr (hΩ.euclideanHausdorffMeasure_frontier_lt_top hb).ne
  have hK := Metric.isCompact_of_isClosed_isBounded isClosed_frontier hb
  exact hΩ.countablyRectifiable_frontier.memLp_tangentialTrace
    isClosed_frontier.measurableSet.nullMeasurableSet
    ((hu.memLp_top_restrict_of_subset_isCompact hK isClosed_frontier.measurableSet
      Subset.rfl).mono_exponent le_top)

/-- The tangential trace is obtained by contracting the normal wedge with the outer normal,
almost everywhere for surface measure. -/
theorem ae_tangentialTrace_eq_curryLeft_wedgeCovector (hΩ : Ω.IsLipschitzDomain E)
    (u : V → Covector V k) :
    ∀ᵐ x ∂μHE[finrank ℝ V - 1].restrict (frontier Ω),
      ((frontier Ω).tangentialTrace (finrank ℝ V - 1) u x).ofCovector =
        (wedgeCovector (outerNormal volume ⊤ Ω x) k (u x).ofCovector).curryLeft
          (outerNormal volume ⊤ Ω x) := by
  filter_upwards [hΩ.ae_norm_outerNormal_eq_one_and_approximateTangentPlane_eq] with x hx
  rw [ofCovector_tangentialTrace, approximateTangentProjection_eq, hx.2,
    curryLeft_wedgeCovector_self, hx.1, one_pow, one_smul]

/-- The tangential traces of two forms coincide precisely when wedging their difference
with the outward conormal gives zero. The pointwise equivalence holds off a single
surface-null set, so it also applies on any boundary patch. -/
theorem ae_tangentialTrace_eq_iff_wedgeCovector_sub_eq_zero (hΩ : Ω.IsLipschitzDomain E)
    (u v : V → Covector V k) :
    ∀ᵐ x ∂μHE[finrank ℝ V - 1].restrict (frontier Ω),
      (frontier Ω).tangentialTrace (finrank ℝ V - 1) u x =
        (frontier Ω).tangentialTrace (finrank ℝ V - 1) v x ↔
      wedgeCovector (outerNormal volume ⊤ Ω x) k (u x - v x).ofCovector = 0 := by
  filter_upwards [hΩ.ae_norm_outerNormal_eq_one_and_approximateTangentPlane_eq] with x hx
  have hν := norm_ne_zero_iff.mp (hx.1.trans_ne one_ne_zero)
  rw [← (Covector.ofCovectorL V k).injective.eq_iff]
  simp only [Covector.ofCovectorL_apply, ofCovector_tangentialTrace,
    approximateTangentProjection_eq, hx.2,
    comp_starProjection_orthogonal_eq_iff_wedgeCovector_eq hν,
    Covector.ofCovector_sub, map_sub, sub_eq_zero]

end Set.IsLipschitzDomain
