/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Curve.Endpoint.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength.AbsolutelyContinuous
public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
import TauCeti.Geometry.Manifold.Curve.Endpoint.Complete
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Function.MetricDerivative.Comparison
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Absolutely continuous curves and the Riemannian distance

On a manifold whose extended distance is the Riemannian distance of a continuous Riemannian metric,
the metric derivative of a curve at a point of differentiability is its Riemannian speed. Hence the
distance between two points of an absolutely continuous curve that is differentiable almost
everywhere is at most the length of the curve between them, and if such a curve has speed at most
`K` almost everywhere, it is `K`-Lipschitz. Mathlib's `Manifold.riemannianEDist` is an infimum over
`C¹` curves, so this is not part of its definition.

Differentiability almost everywhere is a restriction only if the model space is incomplete: a
complete model space of a Riemannian manifold is isomorphic to a Hilbert space, where absolutely
continuous curves are differentiable almost everywhere. It cannot be omitted in general. In
`C([0, 1])` with the `L²` inner product, the curve `γ t = fun x ↦ max (t - x) 0`, `t ∈ [0, 1]`, is
`1`-Lipschitz. Its difference quotients at `t ∈ (0, 1)` converge in `L²([0, 1])` to the indicator
function of `[0, t]`, which is not continuous, so `γ` is not differentiable at `t`. Hence the
integral of its speed, with the junk value `0`, vanishes.

If the Riemannian distance is complete, a locally absolutely continuous curve on an interval that is
differentiable almost everywhere and inextendible at one end has infinite length towards that end.
If moreover the interval contains its endpoint at the other end, the arc length parameters measured
from there form `[0, ∞)` or `(-∞, 0]`. If the curve is inextendible at both ends, its arc length
parameters form all of `ℝ`.

## Main results

* `MDifferentiableAt.metricDerivative_eq_eNorm_curveVelocity`: the metric derivative is the speed.

In the namespace `TauCeti.Manifold.IsLocallyAbsolutelyContinuousCurveOn`:

* `edist_le_pathELength`: distance is at most length.
* `lipschitzOnWith_of_ae_norm_curveVelocity_le`: curves of bounded speed are Lipschitz.
* `not_bddAbove_image_integral_norm_curveVelocity` and
  `not_bddBelow_image_integral_norm_curveVelocity`: inextendible curves have infinite length.
* `image_integral_norm_curveVelocity_eq_univ`, `image_integral_norm_curveVelocity_eq_Ici` and
  `image_integral_norm_curveVelocity_eq_Iic`: the arc length parameters of inextendible curves.
-/

public section

open Bundle Filter MeasureTheory Set
open scoped ENNReal Manifold NNReal Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {s : Set ℝ} {a b t₀ : ℝ}

/-- **The metric derivative is the Riemannian speed.** At a point of differentiability, the metric
derivative of a curve for the Riemannian distance is the norm of its velocity. Boundary and corners
are allowed. -/
theorem _root_.MDifferentiableAt.metricDerivative_eq_eNorm_curveVelocity {t : ℝ}
    (h : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    metricDerivative γ t = ‖curveVelocity I γ t‖ₑ := by
  -- Compare `γ` with its reading in the chart at `γ t`, with values in the tangent space there.
  let A : E →L[ℝ] TangentSpace I (γ t) :=
    (trivializationAt E (fun x : M ↦ TangentSpace I x) (γ t)).symmL ℝ (γ t)
  have hA : HasDerivAt (A ∘ extChartAt I (γ t) ∘ γ) (curveVelocity I γ t) t :=
    (HasFDerivAt.comp_hasDerivAt t A.hasFDerivAt
      (hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity h))).congr_deriv
      (symmL_trivializationAt_self (I := I) (γ t) _)
  rw [← hA.metricDerivative_eq]
  refine le_antisymm (metricDerivative_le_of_forall_one_lt fun r hr ↦ ?_)
    (metricDerivative_le_of_forall_one_lt fun r hr ↦ ?_)
  · obtain ⟨U, hU, htU, hle⟩ :=
      exists_open_edist_le_mul_edist_extChartAt_tangentSpace (I := I) (γ t) hr
    filter_upwards [h.continuousAt.preimage_mem_nhds (hU.mem_nhds htU)] with u hu
    exact hle _ hu _ htU
  · obtain ⟨U, hU, htU, hle⟩ :=
      exists_open_lipschitzOnWith_extChartAt_tangentSpace (I := I) (γ t) hr
    filter_upwards [h.continuousAt.preimage_mem_nhds (hU.mem_nhds htU)] with u hu
    exact hle hu htU

namespace IsLocallyAbsolutelyContinuousCurveOn

/-- The distance of the points of a locally absolutely continuous curve on an interval to a fixed
point is a locally absolutely continuous function, with the junk value `0` for infinite
distances. -/
theorem locallyAbsolutelyContinuousOn_toReal_edist
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) (hs : s.OrdConnected) (x : M) :
    LocallyAbsolutelyContinuousOn (fun t ↦ (edist x (γ t)).toReal) s := by
  refine .of_forall_exists_mem_nhdsWithin fun t ht ↦ ?_
  -- Near `t` the distance is a Lipschitz function of the coordinates at `γ t`.
  obtain ⟨K, V, hV, hK⟩ := locallyLipschitzOn_extChartAt_symm (I := I) (γ t)
    (mem_extChartAt_target (γ t))
  rw [nhdsWithin_extChartAt_target_eq, ← map_extChartAt_nhds, mem_map] at hV
  obtain ⟨p, q, htpq, hnhds, -, hmaps, hac⟩ := h.exists_Icc_mem_nhdsWithin hs ht hV
  have hpq := uIcc_of_le (htpq.1.trans htpq.2)
  refine ⟨Icc p q, hnhds, ?_⟩
  rw [← hpq, locallyAbsolutelyContinuousOn_uIcc_iff]
  rw [← hpq] at hmaps
  refine (((lipschitzWith_toReal_edist x).comp_lipschitzOnWith
    hK).comp_absolutelyContinuousOnInterval (fun r hr ↦ (hmaps hr).1) hac).congr fun r hr ↦ ?_
  simp only [Function.comp_apply, (extChartAt I (γ t)).left_inv (hmaps hr).2]

/-- **Distance is at most length.** The Riemannian distance between the endpoints of an absolutely
continuous curve on `[a, b]` that is differentiable almost everywhere is at most the length of the
curve. -/
theorem edist_le_pathELength (h : IsLocallyAbsolutelyContinuousCurveOn I γ (Icc a b))
    (hd : ∀ᵐ t, t ∈ Icc a b → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hab : a ≤ b) :
    edist (γ a) (γ b) ≤ Manifold.pathELength I γ a b := by
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  have hfin : edist (γ a) (γ b) ≠ ∞ := by
    rw [IsRiemannianManifold.out (I := I)]
    exact (riemannianEDist_lt_top_of_isPreconnected I (isPreconnected_Icc.image γ h.continuousOn)
      (mem_image_of_mem γ ha) (mem_image_of_mem γ hb)).ne
  have hF := (h.locallyAbsolutelyContinuousOn_toReal_edist ordConnected_Icc
    (γ a)).absolutelyContinuousOnInterval ordConnected_Icc ha hb
  calc edist (γ a) (γ b)
      = edist (edist (γ a) (γ a)).toReal (edist (γ a) (γ b)).toReal := by
        rw [edist_self, ENNReal.toReal_zero, edist_comm (0 : ℝ), edist_dist, Real.dist_eq, sub_zero,
          abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    _ ≤ ∫⁻ r in uIoc a b, metricDerivative (fun t ↦ (edist (γ a) (γ t)).toReal) r :=
        hF.edist_le_lintegral_metricDerivative left_mem_uIcc right_mem_uIcc
    _ ≤ ∫⁻ r in uIoc a b, ‖curveVelocity I γ r‖ₑ := by
        refine setLIntegral_mono_ae' measurableSet_uIoc ?_
        filter_upwards [hd] with r hr hmem
        rw [uIoc_of_le hab] at hmem
        rw [← (hr (Ioc_subset_Icc_self hmem)).metricDerivative_eq_eNorm_curveVelocity]
        simpa [Function.comp_def] using
          (lipschitzWith_toReal_edist (γ a)).metricDerivative_comp_le γ r
    _ = Manifold.pathELength I γ a b := by
        rw [uIoc_of_le hab, restrict_Ioc_eq_restrict_Icc,
          pathELength_eq_setLIntegral_enorm_curveVelocity_Icc]

/-- For a locally absolutely continuous curve on an interval that is differentiable almost
everywhere, the distance between two points of the curve is at most the distance of their arc length
parameters. -/
theorem edist_le_edist_integral_norm_curveVelocity
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) (hs : s.OrdConnected)
    (hd : ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (ht₀ : t₀ ∈ s) (ha : a ∈ s)
    (hb : b ∈ s) :
    edist (γ a) (γ b) ≤ edist (∫ r in t₀..a, ‖curveVelocity I γ r‖)
      (∫ r in t₀..b, ‖curveVelocity I γ r‖) := by
  wlog hab : a ≤ b generalizing a b
  · rw [edist_comm (γ a), edist_comm (∫ r in t₀..a, _)]
    exact this hb ha (le_of_not_ge hab)
  have hsub := hs.out ha hb
  rw [← h.pathELength_eq_edist_integral_norm_curveVelocity hs hd ht₀ ha hb hab]
  exact (h.mono hsub).edist_le_pathELength (hd.mono fun _ ht hmem ↦ ht (hsub hmem)) hab

/-- **Curves of bounded speed are Lipschitz.** A locally absolutely continuous curve on an interval
that is differentiable with speed at most `K` at almost every parameter is `K`-Lipschitz for the
Riemannian distance. -/
theorem lipschitzOnWith_of_ae_norm_curveVelocity_le
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) (hs : s.OrdConnected)
    (hd : ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) {K : ℝ≥0}
    (hK : ∀ᵐ t, t ∈ s → ‖curveVelocity I γ t‖ ≤ K) : LipschitzOnWith K γ s := by
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [edist_comm, edist_comm x]
    exact this hy hx (le_of_not_ge hxy)
  have hsub := hs.out hx hy
  refine ((h.mono hsub).edist_le_pathELength (hd.mono fun _ ht hmem ↦ ht (hsub hmem)) hxy).trans ?_
  calc Manifold.pathELength I γ x y = ∫⁻ t in Icc x y, ‖curveVelocity I γ t‖ₑ :=
        pathELength_eq_setLIntegral_enorm_curveVelocity_Icc
    _ ≤ ∫⁻ _ in Icc x y, (K : ℝ≥0∞) := by
        refine setLIntegral_mono_ae' measurableSet_Icc ?_
        filter_upwards [hK] with t ht hmem
        exact eNorm_le_coe.2 (NNReal.coe_le_coe.1 (by simpa using ht (hsub hmem)))
    _ = K * edist x y := by
        rw [setLIntegral_const, Real.volume_Icc, edist_comm, edist_dist, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.2 hxy)]

/-- **Future inextendible curves have infinite length towards the future** in a complete Riemannian
manifold: if a locally absolutely continuous curve on an interval is differentiable almost
everywhere and future inextendible, then its arc length is not bounded above. -/
theorem not_bddAbove_image_integral_norm_curveVelocity [CompleteSpace M]
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) (hs : s.OrdConnected)
    (hd : ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hγ : IsFutureInextendible γ s)
    (ht₀ : t₀ ∈ s) : ¬BddAbove ((fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s) :=
  hγ.not_bddAbove_image (h.monotoneOn_integral_norm_curveVelocity hs hd ht₀) fun _ hx _ hy ↦
    h.edist_le_edist_integral_norm_curveVelocity hs hd ht₀ hx hy

/-- **Past inextendible curves have infinite length towards the past** in a complete Riemannian
manifold: if a locally absolutely continuous curve on an interval is differentiable almost
everywhere and past inextendible, then its arc length is not bounded below. -/
theorem not_bddBelow_image_integral_norm_curveVelocity [CompleteSpace M]
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) (hs : s.OrdConnected)
    (hd : ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hγ : IsPastInextendible γ s)
    (ht₀ : t₀ ∈ s) : ¬BddBelow ((fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s) :=
  hγ.not_bddBelow_image (h.monotoneOn_integral_norm_curveVelocity hs hd ht₀) fun _ hx _ hy ↦
    h.edist_le_edist_integral_norm_curveVelocity hs hd ht₀ hx hy

/-- In a complete Riemannian manifold, let `γ` be a locally absolutely continuous curve on an
interval that is differentiable almost everywhere and inextendible at both ends. Its arc length,
measured from any parameter, takes all real values. -/
theorem image_integral_norm_curveVelocity_eq_univ [CompleteSpace M]
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) (hs : s.OrdConnected)
    (hd : ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hp : IsPastInextendible γ s)
    (hf : IsFutureInextendible γ s) (ht₀ : t₀ ∈ s) :
    (fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s = univ :=
  (h.locallyIntegrableOn_norm_curveVelocity hs hd).ordConnected_image_primitive hs t₀
    |>.isPreconnected.eq_univ_of_unbounded
    (h.not_bddBelow_image_integral_norm_curveVelocity hs hd hp ht₀)
    (h.not_bddAbove_image_integral_norm_curveVelocity hs hd hf ht₀)

/-- In a complete Riemannian manifold, let `γ` be a locally absolutely continuous curve on an
interval with least element `t₀` that is differentiable almost everywhere and future inextendible.
Its arc length measured from `t₀` takes exactly the values in `[0, ∞)`. -/
theorem image_integral_norm_curveVelocity_eq_Ici [CompleteSpace M]
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) (hs : s.OrdConnected)
    (hd : ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hγ : IsFutureInextendible γ s)
    (ht₀ : IsLeast s t₀) : (fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s = Ici 0 :=
  (h.locallyIntegrableOn_norm_curveVelocity hs hd).ordConnected_image_primitive hs t₀
    |>.eq_Ici_of_isLeast
    (by simpa using (h.monotoneOn_integral_norm_curveVelocity hs hd ht₀.1).map_isLeast ht₀)
    (h.not_bddAbove_image_integral_norm_curveVelocity hs hd hγ ht₀.1)

/-- In a complete Riemannian manifold, let `γ` be a locally absolutely continuous curve on an
interval with greatest element `t₀` that is differentiable almost everywhere and past inextendible.
Its arc length measured from `t₀` takes exactly the values in `(-∞, 0]`. -/
theorem image_integral_norm_curveVelocity_eq_Iic [CompleteSpace M]
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) (hs : s.OrdConnected)
    (hd : ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hγ : IsPastInextendible γ s)
    (ht₀ : IsGreatest s t₀) : (fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s = Iic 0 :=
  (h.locallyIntegrableOn_norm_curveVelocity hs hd).ordConnected_image_primitive hs t₀
    |>.eq_Iic_of_isGreatest
    (by simpa using (h.monotoneOn_integral_norm_curveVelocity hs hd ht₀.1).map_isGreatest ht₀)
    (h.not_bddBelow_image_integral_norm_curveVelocity hs hd hγ ht₀.1)

end IsLocallyAbsolutelyContinuousCurveOn

end TauCeti.Manifold
