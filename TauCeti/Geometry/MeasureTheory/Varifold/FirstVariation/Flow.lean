/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.OfLipschitz
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.MeasureTheory.Varifold.Pushforward
public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Dynamics.Flow.Variational
import TauCeti.Dynamics.Flow.VectorField
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Topology.Grassmannian.StarProjection.Jacobian.Deriv

/-!
# The first variation as the derivative of mass along a flow

Let `V` be a `k`-varifold on an open subset `W` of a Euclidean space, `X` a `C¹` vector field with
compact support in `W` and `φ` its flow. If `X` is supported in a compact set `K ⊆ W`, the mass
`‖(φ_t)_# V‖(K)` of the varifold moved by the flow is differentiable at every time `t`, with
derivative `δ((φ_t)_# V)(X)`; at `t = 0` the derivative is `δV(X)`. In particular `V` is stationary
exactly when all these derivatives vanish at `t = 0`.

The flow enters through its defining property: `φ` is any `Flow ℝ E` whose orbits are integral
curves of `X`. By uniqueness there is only one. The results are also stated for
`TauCeti.globalFlow`, the flow of a complete vector field.

The proof differentiates `‖(φ_t)_# V‖(K) = ∫ J_S φ_t(x) dV(x, S)`, the integral over the pairs with
`x ∈ K`, under the integral sign. By the variational equation of the flow, the integrand has
derivative `div_{dφ_t(S)} X (φ_t x) · J_S φ_t(x)`.

## Main results

* `Euclidean.hasDerivAt_jacobian_flowOfLipschitz`: the derivative of the Jacobian of a flow.
* `Euclidean.isFiniteMeasureOnCompacts_pushforward_flow`: `(φ_t)_# V` is a varifold on `W`.
* `Euclidean.hasDerivAt_weight_pushforward_flow`: `d/dt ‖(φ_t)_# V‖(K) = δ((φ_t)_# V)(X)`.
* `Euclidean.hasDerivAt_weight_pushforward_flow_zero`: the derivative at `t = 0` is `δV(X)`.
* `Euclidean.hasDerivAt_weight_pushforward_globalFlow`: the same for `TauCeti.globalFlow`.
* `Euclidean.isStationary_iff_forall_hasDerivAt_weight_pushforward`: `V` is stationary exactly when
  the mass is stationary to first order along every such flow.

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), Section 4.
* L. Simon, *Lectures on Geometric Measure Theory*, §39.
-/

public section

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped Distributions Manifold NNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ}

/-! ### The Jacobian of a flow -/

section Jacobian

variable {v : E → E} {C : ℝ≥0}

/-- The differential of the time-`t` map of the flow of a `C¹` field is injective. -/
private theorem injective_fderiv_flowOfLipschitz (hL : LipschitzWith C v) (hv : ContDiff ℝ 1 v)
    (t : ℝ) (x : E) : Function.Injective (fderiv ℝ (TauCeti.flowOfLipschitz v hL t) x) := by
  have h := Flow.fderiv_neg_comp (ϕ := TauCeti.flowOfLipschitz v hL) (t := t) (x := x)
    (TauCeti.differentiable_flowOfLipschitz_apply hL hv (-t) _)
    (TauCeti.differentiable_flowOfLipschitz_apply hL hv t x)
  exact Function.LeftInverse.injective
    (g := fderiv ℝ (TauCeti.flowOfLipschitz v hL (-t)) (TauCeti.flowOfLipschitz v hL t x))
    fun w ↦ DFunLike.congr_fun h w

/-- The Jacobian of the time-`t` map of the flow of a `C¹` field vanishes along no plane. -/
private theorem jacobian_flowOfLipschitz_ne_zero (hL : LipschitzWith C v) (hv : ContDiff ℝ 1 v)
    (t : ℝ) (x : E) (P : grassmannian ℝ E k) :
    grassmannian.jacobian (fderiv ℝ (TauCeti.flowOfLipschitz v hL t) x) P ≠ 0 :=
  grassmannian.jacobian_ne_zero_iff.2 (injective_fderiv_flowOfLipschitz hL hv t x).injOn

/-- **The derivative of the Jacobian of a flow.** For the flow `φ` of a Lipschitz `C¹` field `v`
and a plane `S`, `∂ₜ J_S φ_t(x) = div_{dφ_t(S)} v (φ_t x) · J_S φ_t(x)`. -/
theorem hasDerivAt_jacobian_flowOfLipschitz (hL : LipschitzWith C v) (hv : ContDiff ℝ 1 v)
    (x : E) (P : grassmannian ℝ E k) (t : ℝ) :
    HasDerivAt
      (fun s ↦ grassmannian.jacobian (fderiv ℝ (TauCeti.flowOfLipschitz v hL s) x) P)
      (tangentialDivergence v (TauCeti.flowOfLipschitz v hL t x)
          (fderiv ℝ (TauCeti.flowOfLipschitz v hL t) x ∘L (P : E →L[ℝ] E)).range.starProjection *
        grassmannian.jacobian (fderiv ℝ (TauCeti.flowOfLipschitz v hL t) x) P) t :=
  (grassmannian.hasDerivAt_jacobian (TauCeti.hasDerivAt_fderiv_flowOfLipschitz hL hv x t)
    P).congr_deriv (by rw [tangentialDivergence_def])

/-- A bound on the derivative of the Jacobian of a flow, uniform in the point and the plane and for
times within `1` of `t`. -/
private theorem norm_tangentialDivergence_mul_jacobian_le (hL : LipschitzWith C v)
    (hv : ContDiff ℝ 1 v) (x : E) (P : grassmannian ℝ E k) {s t : ℝ} (hs : s ∈ Metric.ball t 1) :
    ‖tangentialDivergence v (TauCeti.flowOfLipschitz v hL s x)
          (fderiv ℝ (TauCeti.flowOfLipschitz v hL s) x ∘L (P : E →L[ℝ] E)).range.starProjection *
        grassmannian.jacobian (fderiv ℝ (TauCeti.flowOfLipschitz v hL s) x) P‖ ≤
      k * C * Real.exp (C * (|t| + 1)) ^ k := by
  have hst : |s| ≤ |t| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    linarith [abs_sub_abs_le_abs_sub s t]
  have hexp : ‖fderiv ℝ (TauCeti.flowOfLipschitz v hL s) x‖ ≤ Real.exp (C * (|t| + 1)) :=
    (TauCeti.norm_fderiv_flowOfLipschitz_le hL x s).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hst C.coe_nonneg))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (grassmannian.jacobian_nonneg _ P)]
  refine mul_le_mul ?_ ?_ (grassmannian.jacobian_nonneg _ P) (by positivity)
  · exact (abs_tangentialDivergence_le (grassmannian.starProjection_range_comp_mem P.property
      (injective_fderiv_flowOfLipschitz hL hv s x).injOn) v _).trans
      (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hL) (Nat.cast_nonneg k))
  · exact (grassmannian.jacobian_le_norm_pow _ P).trans (pow_le_pow_left₀ (norm_nonneg _) hexp k)

end Jacobian

/-! ### The mass along the flow -/

variable [MeasurableSpace E] [BorelSpace E] {W : Opens E} {V : Measure (W × grassmannian ℝ E k)}
  {φ : Flow ℝ E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The time-`t` map of the flow of a test vector field is `C¹`. -/
private theorem contDiff_flow (X : 𝓓^{1}(W, E))
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ ⇑X) (t : ℝ) : ContDiff ℝ 1 (φ t) :=
  TauCeti.contDiff_flow_of_forall_isIntegralCurve le_rfl X.contDiff hφ t

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The flow of a test vector field on `W` maps `W` into itself. -/
private theorem mapsTo_flow (X : 𝓓^{1}(W, E))
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ ⇑X) (t : ℝ) : MapsTo (φ t) W W :=
  fun x hx ↦ (TauCeti.flow_apply_mem_iff_of_tsupport_subset hφ X.tsupport_subset t x).2 hx

/-- **The flow of a test vector field moves varifolds to varifolds**: if `V` is finite on compact
sets, so is `(φ_t)_# V`. -/
theorem isFiniteMeasureOnCompacts_pushforward_flow [IsFiniteMeasureOnCompacts V] (X : 𝓓^{1}(W, E))
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ ⇑X) (t : ℝ) :
    IsFiniteMeasureOnCompacts (pushforward (φ t) W V) := by
  refine isFiniteMeasureOnCompacts_pushforward (contDiff_flow X hφ t).contDiffOn
    (mapsTo_flow X hφ t) fun K hKW hK ↦ ?_
  have hsub : φ t ⁻¹' K ⊆ (W : Set E) := fun x hx ↦
    (TauCeti.flow_apply_mem_iff_of_tsupport_subset hφ X.tsupport_subset t x).1 (hKW hx)
  have hpre : IsCompact (φ t ⁻¹' K) := (φ.toHomeomorph t).isCompact_preimage.2 hK
  rw [inter_eq_right.2 hsub]
  exact hpre.inter_right Measure.isClosed_support

/-- The mass on `K` of the varifold moved by the flow, as an integral over the pairs over `K`. -/
private theorem real_weight_pushforward_flow (X : 𝓓^{1}(W, E))
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ ⇑X) {K : Set E} (hK : IsCompact K)
    (hXK : tsupport X ⊆ K) (t : ℝ) :
    (weight (pushforward (φ t) W V)).real K =
      ∫ p in {p : W × grassmannian ℝ E k | (p.1 : E) ∈ K},
        grassmannian.jacobian (fderiv ℝ (φ t) p.1) p.2 ∂V := by
  have hf : ContDiffOn ℝ 1 (φ t) W := (contDiff_flow X hφ t).contDiffOn
  have hset : {p : W × grassmannian ℝ E k | φ t p.1 ∈ K} = {p | (p.1 : E) ∈ K} :=
    Set.ext fun p ↦ TauCeti.flow_apply_mem_iff_of_tsupport_subset hφ hXK t p.1
  rw [measureReal_def, weight_pushforward_apply hf (mapsTo_flow X hφ t)
    hK.measurableSet, hset]
  exact (integral_eq_lintegral_of_nonneg_ae
    (f := fun p : W × grassmannian ℝ E k ↦ grassmannian.jacobian (fderiv ℝ (φ t) p.1) p.2)
    (Eventually.of_forall fun p ↦ grassmannian.jacobian_nonneg _ p.2)
    (continuous_jacobian_fderiv hf).aestronglyMeasurable).symm

/-- The first variation of the varifold moved by the flow, as an integral over the pairs over
`K`. -/
private theorem firstVariation_pushforward_flow [IsFiniteMeasureOnCompacts V] (X : 𝓓^{1}(W, E))
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ ⇑X) {K : Set E}
    (hXK : tsupport X ⊆ K) (t : ℝ) :
    firstVariation (pushforward (φ t) W V) X =
      ∫ p in {p : W × grassmannian ℝ E k | (p.1 : E) ∈ K},
        tangentialDivergence X (φ t p.1)
            (fderiv ℝ (φ t) p.1 ∘L (p.2 : E →L[ℝ] E)).range.starProjection *
          grassmannian.jacobian (fderiv ℝ (φ t) p.1) p.2 ∂V := by
  have := isFiniteMeasureOnCompacts_pushforward_flow (V := V) X hφ t
  have hm : StronglyMeasurable fun q : E × (E →L[ℝ] E) ↦ tangentialDivergence X q.1 q.2 :=
    (continuous_tangentialDivergence X.contDiff).stronglyMeasurable
  have h0 : ∀ p ∉ {p : W × grassmannian ℝ E k | (p.1 : E) ∈ K},
      tangentialDivergence X (φ t p.1)
          (fderiv ℝ (φ t) p.1 ∘L (p.2 : E →L[ℝ] E)).range.starProjection *
        grassmannian.jacobian (fderiv ℝ (φ t) p.1) p.2 = 0 := fun p hp ↦ by
    rw [tangentialDivergence_eq_zero_of_notMem_tsupport fun h ↦
      hp ((TauCeti.flow_apply_mem_iff_of_tsupport_subset hφ hXK t p.1).1 (hXK h)), zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0, firstVariation_apply]
  refine (integral_pushforward (φ := fun q : E × (E →L[ℝ] E) ↦ tangentialDivergence X q.1 q.2)
    (contDiff_flow X hφ t).contDiffOn (mapsTo_flow X hφ t) hm).trans
    (integral_congr_ae (.of_forall fun p ↦ ?_))
  simp only [pairImage_fst, pairImage_snd, smul_eq_mul]
  exact mul_comm _ _

/-- **The first variation is the derivative of mass along the flow.** Let `X` be a `C¹` vector
field supported in a compact set `K ⊆ W`, and `φ` its flow. Then the mass `‖(φ_t)_# V‖(K)` is
differentiable at every time `t`, with derivative `δ((φ_t)_# V)(X)` (Allard, *On the first variation
of a varifold*, Section 4; Simon, *Lectures on Geometric Measure Theory*, §39). -/
theorem hasDerivAt_weight_pushforward_flow [IsFiniteMeasureOnCompacts V] (X : 𝓓^{1}(W, E))
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ ⇑X) {K : Set E} (hK : IsCompact K)
    (hKW : K ⊆ W) (hXK : tsupport X ⊆ K) (t : ℝ) :
    HasDerivAt (fun s ↦ (weight (pushforward (φ s) W V)).real K)
      (firstVariation (pushforward (φ t) W V) X) t := by
  have hS : IsCompact {p : W × grassmannian ℝ E k | (p.1 : E) ∈ K} :=
    isCompact_setOf_coe_fst_mem hK hKW
  have hf (s : ℝ) : ContDiffOn ℝ 1 (φ s) W := (contDiff_flow X hφ s).contDiffOn
  have hJ (s : ℝ) := continuous_jacobian_fderiv (k := k) (hf s)
  obtain ⟨C, hL⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport X.hasCompactSupport X.contDiff one_ne_zero
  have hφL := TauCeti.eq_flowOfLipschitz_of_forall_isIntegralCurve hL hφ
  -- The Jacobian vanishes nowhere, so the image plane depends continuously on the pair.
  have hpair : Continuous (pairImage (W := W) (k := k) (φ t)) :=
    continuousOn_univ.1 ((continuousOn_pairImage (hf t)).mono fun p _ ↦ by
      subst hφL
      exact jacobian_flowOfLipschitz_ne_zero hL X.contDiff t p.1 p.2)
  have hJ' : Continuous fun p : W × grassmannian ℝ E k ↦
      tangentialDivergence X (φ t p.1)
          (fderiv ℝ (φ t) p.1 ∘L (p.2 : E →L[ℝ] E)).range.starProjection *
        grassmannian.jacobian (fderiv ℝ (φ t) p.1) p.2 := by
    simpa only [Function.comp_def, Pi.mul_def, pairImage_fst, pairImage_snd] using
      ((continuous_tangentialDivergence X.contDiff).comp hpair).mul (hJ t)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := V.restrict {p : W × grassmannian ℝ E k | (p.1 : E) ∈ K})
    (F := fun s p ↦ grassmannian.jacobian (fderiv ℝ (φ s) p.1) p.2)
    (F' := fun s p ↦ tangentialDivergence X (φ s p.1)
        (fderiv ℝ (φ s) p.1 ∘L (p.2 : E →L[ℝ] E)).range.starProjection *
      grassmannian.jacobian (fderiv ℝ (φ s) p.1) p.2)
    (bound := fun _ ↦ k * C * Real.exp (C * (|t| + 1)) ^ k)
    (Metric.ball_mem_nhds t one_pos)
    (.of_forall fun s ↦ (hJ s).aestronglyMeasurable)
    ((hJ t).continuousOn.integrableOn_compact hS)
    hJ'.aestronglyMeasurable
    (.of_forall fun p s hs ↦ by
      subst hφL
      exact norm_tangentialDivergence_mul_jacobian_le hL X.contDiff p.1 p.2 hs)
    (integrableOn_const hS.measure_lt_top.ne)
    (.of_forall fun p s _ ↦ by
      subst hφL
      exact hasDerivAt_jacobian_flowOfLipschitz hL X.contDiff p.1 p.2 s)).2
  exact (h.congr_deriv (firstVariation_pushforward_flow X hφ hXK t).symm).congr_of_eventuallyEq
    (.of_forall fun s ↦ real_weight_pushforward_flow X hφ hK hXK s)

/-- **The first variation is the derivative of mass at time `0`**: `d/dt ‖(φ_t)_# V‖(K) = δV(X)` at
`t = 0`, for the flow `φ` of a `C¹` vector field `X` supported in a compact set `K ⊆ W`. -/
theorem hasDerivAt_weight_pushforward_flow_zero [IsFiniteMeasureOnCompacts V] (X : 𝓓^{1}(W, E))
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ ⇑X) {K : Set E} (hK : IsCompact K)
    (hKW : K ⊆ W) (hXK : tsupport X ⊆ K) :
    HasDerivAt (fun s ↦ (weight (pushforward (φ s) W V)).real K) (firstVariation V X) 0 :=
  (hasDerivAt_weight_pushforward_flow X hφ hK hKW hXK 0).congr_deriv
    (by rw [φ.map_zero, pushforward_id])

/-- `Euclidean.hasDerivAt_weight_pushforward_flow` for the flow `TauCeti.globalFlow` of `X` as a
complete vector field. The hypotheses `hX` and `hc`, which `TauCeti.globalFlow` takes as arguments,
hold for every `C¹` test vector field, by `contMDiff_vectorSpace_iff_contDiff` and
`TauCeti.isCompleteVectorField_of_isCompact_of_eq_zero_off`. -/
theorem hasDerivAt_weight_pushforward_globalFlow [IsFiniteMeasureOnCompacts V] (X : 𝓓^{1}(W, E))
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hc : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, E)) (⇑X : E → E)) {K : Set E}
    (hK : IsCompact K) (hKW : K ⊆ W) (hXK : tsupport X ⊆ K) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (weight (pushforward
        (TauCeti.globalFlow (I := 𝓘(ℝ, E)) (⇑X : E → E) hX hc s) W V)).real K)
      (firstVariation (pushforward
        (TauCeti.globalFlow (I := 𝓘(ℝ, E)) (⇑X : E → E) hX hc t) W V) X) t :=
  hasDerivAt_weight_pushforward_flow X
    (fun x ↦ TauCeti.isMIntegralCurve_iff_isIntegralCurve.1
      (TauCeti.isMIntegralCurve_globalFlow hX hc x)) hK hKW hXK t

/-- **Stationary varifolds are the critical points of mass under flows.** A varifold `V` on `W` is
stationary exactly when, for every `C¹` vector field `X` supported in a compact set `K ⊆ W`, the
mass on `K` of `V` moved by the flow of `X` has derivative `0` at time `0`. -/
theorem isStationary_iff_forall_hasDerivAt_weight_pushforward [IsFiniteMeasureOnCompacts V] :
    IsStationary V ↔ ∀ (X : 𝓓^{1}(W, E)) (φ : Flow ℝ E),
      (∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ ⇑X) → ∀ K : Set E, IsCompact K → K ⊆ W →
        tsupport X ⊆ K → HasDerivAt (fun s ↦ (weight (pushforward (φ s) W V)).real K) 0 0 := by
  rw [isStationary_iff]
  refine ⟨fun h X φ hφ K hK hKW hXK ↦ ?_, fun h X ↦ ?_⟩
  · exact (hasDerivAt_weight_pushforward_flow_zero X hφ hK hKW hXK).congr_deriv (h X)
  · obtain ⟨C, hL⟩ :=
      ContDiff.lipschitzWith_of_hasCompactSupport X.hasCompactSupport X.contDiff one_ne_zero
    have hφ := TauCeti.isIntegralCurve_flowOfLipschitz hL
    exact (hasDerivAt_weight_pushforward_flow_zero X hφ X.hasCompactSupport X.tsupport_subset
      Subset.rfl).unique (h X _ hφ _ X.hasCompactSupport X.tsupport_subset Subset.rfl)

end Euclidean
