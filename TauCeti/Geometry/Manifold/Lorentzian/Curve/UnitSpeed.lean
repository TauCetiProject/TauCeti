/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Inextendible.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength.AbsolutelyContinuous
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Chart
import TauCeti.Geometry.Manifold.Riemannian.ArcLength.Distance

/-!
# Causal curves parametrized by the arc length of an auxiliary Riemannian metric

Let `M` be a time-oriented Lorentzian manifold with an auxiliary Riemannian metric, which need not
be related to the Lorentzian one. Every absolutely continuous curve whose velocity is
future-directed causal at almost every parameter is an oriented reparametrization of a
future-directed causal curve with unit speed for the auxiliary metric at almost every parameter.
The latter is locally Lipschitz, also if the given curve is not. The change of parameter is the arc
length for the auxiliary metric; it and its inverse are locally absolutely continuous, but neither
need be Lipschitz.

If the auxiliary metric is complete, a unit-speed parametrization of an inextendible causal curve is
defined on all of `ℝ`. That of a future inextendible curve with an initial point is defined on
`[0, ∞)`, and that of a past inextendible curve with a final point on `(-∞, 0]`.
The unit-speed curves are `1`-Lipschitz for the auxiliary Riemannian distance.

The auxiliary metric is given by the type classes `Bundle.RiemannianBundle` and
`IsContinuousRiemannianBundle` on the tangent bundle, and is only assumed to be continuous.

## Main results

In the namespace `TauCeti.Manifold.LorentzianMetric.TimeOrientation`:

* `exists_isFutureCausalCurveOn_unitSpeed` and `exists_isFutureCausalCurve_unitSpeed`: absolutely
  continuous curves with causal velocities on arbitrary and on closed intervals.
* `IsFutureCausalCurve.exists_unitSpeed` and `IsFutureTimelikeLipschitzCurve.exists_unitSpeed`:
  locally Lipschitz causal and timelike curves on closed intervals.
* `IsInextendibleCausalCurve.exists_unitSpeed_univ`, `IsFutureCausalCurveOn.exists_unitSpeed_Ici`
  and `IsFutureCausalCurveOn.exists_unitSpeed_Iic`: inextendible curves for a complete auxiliary
  metric.
-/

public section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold.LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}

section TopologicalSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : LorentzianMetric I M k} {τ : g.TimeOrientation} {γ : ℝ → M} {a b t₀ : ℝ} {s : Set ℝ}

/-- A future-directed causal curve on a parameter set is locally absolutely continuous there. -/
theorem IsFutureCausalCurveOn.isLocallyAbsolutelyContinuousCurveOn
    (h : τ.IsFutureCausalCurveOn γ s) : IsLocallyAbsolutelyContinuousCurveOn I γ s :=
  .of_forall_Icc fun a ha b hb hab ↦
    (isFutureCausalCurveOn_iff.1 h a ha b hb hab).isLocallyLipschitzCurveOn
      |>.isLocallyAbsolutelyContinuousCurveOn

/-- Almost all velocities of a future-directed causal curve on a parameter set are future-directed
causal. -/
theorem IsFutureCausalCurveOn.ae_isFutureCausal_curveVelocity (h : τ.IsFutureCausalCurveOn γ s) :
    ∀ᵐ t, t ∈ s → τ.IsFutureCausal (curveVelocity I γ t) :=
  ae_of_mem_of_ae_of_mem_inter_Ioo fun a b ha hb hab ↦
    ((ae_restrict_iff' measurableSet_Icc).1
      (isFutureCausalCurve_iff.1 (isFutureCausalCurveOn_iff.1 h a ha b hb hab)).2.2).mono
      fun _ ht hmem ↦ ht (Ioo_subset_Icc_self hmem.2)

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Causal curves parametrized by auxiliary arc length.** Let `γ` be a locally absolutely
continuous curve on an interval `s` whose velocity is future-directed causal at almost every
parameter, and let `σ` be its arc length for an auxiliary Riemannian metric, measured from
`t₀ ∈ s`. Then `γ = δ ∘ σ` on `s` for a future-directed causal curve `δ` on the interval `σ '' s`
with unit speed at almost every parameter, and `γ` is an oriented reparametrization of `δ`. -/
theorem exists_isFutureCausalCurveOn_unitSpeed (h : IsLocallyAbsolutelyContinuousCurveOn I γ s)
    (hs : s.OrdConnected) (hv : ∀ᵐ t, t ∈ s → τ.IsFutureCausal (curveVelocity I γ t))
    (ht₀ : t₀ ∈ s) :
    ∃ δ : ℝ → M, EqOn γ (δ ∘ fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) s ∧
      IsOrientedReparametrization γ s δ ((fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s) ∧
      τ.IsFutureCausalCurveOn δ ((fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s) ∧
      ∀ᵐ y, y ∈ (fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s →
        ‖curveVelocity I δ y‖ = 1 := by
  obtain ⟨δ, hδ, hrep, hcausal, hunit⟩ := h.exists_unitSpeed_reparametrization_velocityIn
    (C := {p : TangentBundle I M | τ.IsFutureCausal p.snd})
    (fun _ _ _ hc hv ↦ IsFutureCausal.smul hc hv) (fun _ hp ↦ IsFutureCausal.ne_zero hp) hs
    (by simpa only [curveVelocityLift_apply, mem_ofPred_eq] using hv) ht₀
  exact ⟨δ, hδ, hrep, isFutureCausalCurveOn_iff.2 fun c hc d hd hcd ↦
    isFutureCausalCurve_iff_isLipschitzCurveWithVelocityIn.2 (hcausal c hc d hd hcd), hunit⟩

/-- **Causal curves on `[a, b]` parametrized by auxiliary arc length.** Let `γ` be an absolutely
continuous curve on `[a, b]`, `a < b`, whose velocity is future-directed causal at almost every
parameter. Then `γ` is an oriented reparametrization of a future-directed causal curve on `[0, L]`
from `γ a` to `γ b` with unit speed at almost every parameter, where `L` is the length of `γ` for
the auxiliary Riemannian metric. -/
theorem exists_isFutureCausalCurve_unitSpeed
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ (Icc a b)) (hab : a < b)
    (hv : ∀ᵐ t ∂volume.restrict (Icc a b), τ.IsFutureCausal (curveVelocity I γ t)) :
    ∃ δ : ℝ → M, δ 0 = γ a ∧ δ (∫ r in a..b, ‖curveVelocity I γ r‖) = γ b ∧
      IsOrientedReparametrization γ (Icc a b) δ (Icc 0 (∫ r in a..b, ‖curveVelocity I γ r‖)) ∧
      τ.IsFutureCausalCurve δ 0 (∫ r in a..b, ‖curveVelocity I γ r‖) ∧
      ∀ᵐ y ∂volume.restrict (Icc 0 (∫ r in a..b, ‖curveVelocity I γ r‖)),
        ‖curveVelocity I δ y‖ = 1 := by
  simp only [isFutureCausalCurve_iff_isLipschitzCurveWithVelocityIn]
  exact h.exists_unitSpeed_reparametrization_velocityIn_Icc
    (fun _ _ _ hc hv ↦ IsFutureCausal.smul hc hv) (fun _ hp ↦ IsFutureCausal.ne_zero hp) hab
    (by simpa only [curveVelocityLift_apply, mem_ofPred_eq] using hv)

/-- Every future-directed causal curve on `[a, b]` is an oriented reparametrization of a
future-directed causal curve on `[0, L]` with the same endpoints and with unit speed for the
auxiliary Riemannian metric at almost every parameter. -/
theorem IsFutureCausalCurve.exists_unitSpeed (h : τ.IsFutureCausalCurve γ a b) :
    ∃ δ : ℝ → M, δ 0 = γ a ∧ δ (∫ r in a..b, ‖curveVelocity I γ r‖) = γ b ∧
      IsOrientedReparametrization γ (Icc a b) δ (Icc 0 (∫ r in a..b, ‖curveVelocity I γ r‖)) ∧
      τ.IsFutureCausalCurve δ 0 (∫ r in a..b, ‖curveVelocity I γ r‖) ∧
      ∀ᵐ y ∂volume.restrict (Icc 0 (∫ r in a..b, ‖curveVelocity I γ r‖)),
        ‖curveVelocity I δ y‖ = 1 :=
  exists_isFutureCausalCurve_unitSpeed
    h.isLocallyLipschitzCurveOn.isLocallyAbsolutelyContinuousCurveOn h.lt
    (isFutureCausalCurve_iff.1 h).2.2

/-- Every future-directed timelike Lipschitz curve on `[a, b]` is an oriented reparametrization of a
future-directed timelike Lipschitz curve on `[0, L]` with the same endpoints and with unit speed for
the auxiliary Riemannian metric at almost every parameter. -/
theorem IsFutureTimelikeLipschitzCurve.exists_unitSpeed
    (h : τ.IsFutureTimelikeLipschitzCurve γ a b) :
    ∃ δ : ℝ → M, δ 0 = γ a ∧ δ (∫ r in a..b, ‖curveVelocity I γ r‖) = γ b ∧
      IsOrientedReparametrization γ (Icc a b) δ (Icc 0 (∫ r in a..b, ‖curveVelocity I γ r‖)) ∧
      τ.IsFutureTimelikeLipschitzCurve δ 0 (∫ r in a..b, ‖curveVelocity I γ r‖) ∧
      ∀ᵐ y ∂volume.restrict (Icc 0 (∫ r in a..b, ‖curveVelocity I γ r‖)),
        ‖curveVelocity I δ y‖ = 1 := by
  simp only [isFutureTimelikeLipschitzCurve_iff_isLipschitzCurveWithVelocityIn]
  exact h.isLocallyLipschitzCurveOn.isLocallyAbsolutelyContinuousCurveOn
    |>.exists_unitSpeed_reparametrization_velocityIn_Icc
    (fun _ _ _ hc hv ↦ IsFutureTimelike.smul hc hv) (fun _ hp ↦ IsFutureTimelike.ne_zero hp) h.lt
    ((isFutureTimelikeLipschitzCurve_iff_isLipschitzCurveWithVelocityIn.1 h).ae_mem.mono
      fun _ ht ↦ ht.2)

end TopologicalSpace

/-! ### Complete auxiliary metrics -/

section Complete

variable {M : Type*} [PseudoEMetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : LorentzianMetric I M k} {τ : g.TimeOrientation} {γ : ℝ → M} {a : ℝ} {s : Set ℝ}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [CompleteSpace M] in
/-- A causal curve on an interval with unit speed at almost every parameter is `1`-Lipschitz for the
auxiliary Riemannian distance. -/
theorem IsFutureCausalCurveOn.lipschitzOnWith_one_of_unitSpeed (h : τ.IsFutureCausalCurveOn γ s)
    (hs : s.OrdConnected) (hunit : ∀ᵐ t, t ∈ s → ‖curveVelocity I γ t‖ = 1) :
    LipschitzOnWith 1 γ s :=
  h.isLocallyAbsolutelyContinuousCurveOn.lipschitzOnWith_of_ae_norm_curveVelocity_le hs
    (h.ae_isFutureCausal_curveVelocity.mono fun _ ht hts ↦
      mdifferentiableAt_of_curveVelocity_ne_zero (ht hts).ne_zero)
    (hunit.mono fun _ ht hts ↦ by simpa using (ht hts).le)

/-- **Inextendible causal curves are parametrized by `ℝ` with unit speed.** If the auxiliary
Riemannian metric is complete, every inextendible causal curve is an oriented reparametrization of
an inextendible causal curve on `ℝ` with unit speed at almost every parameter. -/
theorem IsInextendibleCausalCurve.exists_unitSpeed_univ (h : τ.IsInextendibleCausalCurve γ s) :
    ∃ δ : ℝ → M, IsOrientedReparametrization γ s δ univ ∧ τ.IsInextendibleCausalCurve δ univ ∧
      ∀ᵐ t, ‖curveVelocity I δ t‖ = 1 := by
  obtain ⟨t₀, ht₀⟩ := h.nonempty
  have hac := h.isFutureCausalCurveOn.isLocallyAbsolutelyContinuousCurveOn
  have hv := h.isFutureCausalCurveOn.ae_isFutureCausal_curveVelocity
  have hd : ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hv.mono fun _ ht hts ↦
    mdifferentiableAt_of_curveVelocity_ne_zero (ht hts).ne_zero
  obtain ⟨δ, -, hrep, hcausal, hunit⟩ :=
    exists_isFutureCausalCurveOn_unitSpeed hac h.ordConnected hv ht₀
  have hord := (hac.isOrientedChangeOfParameter_integral_norm_curveVelocity h.ordConnected
    (hv.mono fun _ ht hts ↦ (ht hts).ne_zero) ht₀).ordConnected_right
  -- The parameter interval of `δ` is unbounded in both directions.
  have huniv : (fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s = univ :=
    hord.isPreconnected.eq_univ_of_unbounded
      (hac.not_bddBelow_image_integral_norm_curveVelocity h.ordConnected hd
        h.isPastInextendible ht₀)
      (hac.not_bddAbove_image_integral_norm_curveVelocity h.ordConnected hd
        h.isFutureInextendible ht₀)
  rw [huniv] at hrep hcausal hunit
  exact ⟨δ, hrep, ⟨ordConnected_univ, hcausal,
    hrep.isFutureInextendible_iff.1 h.isFutureInextendible,
    hrep.isPastInextendible_iff.1 h.isPastInextendible⟩, hunit.mono fun _ ht ↦ ht (mem_univ _)⟩

/-- **Future inextendible causal curves with an initial point are parametrized by `[0, ∞)` with unit
speed.** If the auxiliary Riemannian metric is complete, every future inextendible causal curve on
an interval with least element `a` is an oriented reparametrization of a future inextendible causal
curve on `[0, ∞)` that starts at `γ a` and has unit speed at almost every parameter. -/
theorem IsFutureCausalCurveOn.exists_unitSpeed_Ici (h : τ.IsFutureCausalCurveOn γ s)
    (hs : s.OrdConnected) (hγ : IsFutureInextendible γ s) (ha : IsLeast s a) :
    ∃ δ : ℝ → M, δ 0 = γ a ∧ IsOrientedReparametrization γ s δ (Ici 0) ∧
      τ.IsFutureCausalCurveOn δ (Ici 0) ∧ IsFutureInextendible δ (Ici 0) ∧
      ∀ᵐ t, 0 ≤ t → ‖curveVelocity I δ t‖ = 1 := by
  have hac := h.isLocallyAbsolutelyContinuousCurveOn
  have hv := h.ae_isFutureCausal_curveVelocity
  have hd : ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hv.mono fun _ ht hts ↦
    mdifferentiableAt_of_curveVelocity_ne_zero (ht hts).ne_zero
  obtain ⟨δ, hδ, hrep, hcausal, hunit⟩ := exists_isFutureCausalCurveOn_unitSpeed hac hs hv ha.1
  have hord := (hac.isOrientedChangeOfParameter_integral_norm_curveVelocity hs
    (hv.mono fun _ ht hts ↦ (ht hts).ne_zero) ha.1).ordConnected_right
  have h0 : (0 : ℝ) ∈ (fun x ↦ ∫ r in a..x, ‖curveVelocity I γ r‖) '' s :=
    ⟨a, ha.1, intervalIntegral.integral_same⟩
  have hIci : (fun x ↦ ∫ r in a..x, ‖curveVelocity I γ r‖) '' s = Ici 0 := by
    refine Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact intervalIntegral.integral_nonneg (ha.2 hx) fun _ _ ↦ norm_nonneg _
    · obtain ⟨z, hz, hyz⟩ := not_bddAbove_iff.1
        (hac.not_bddAbove_image_integral_norm_curveVelocity hs hd hγ ha.1) y
      exact hord.out h0 hz ⟨hy, hyz.le⟩
  rw [hIci] at hrep hcausal hunit
  exact ⟨δ, by simpa using (hδ ha.1).symm, hrep, hcausal, hrep.isFutureInextendible_iff.1 hγ, hunit⟩

/-- **Past inextendible causal curves with a final point are parametrized by `(-∞, 0]` with unit
speed.** If the auxiliary Riemannian metric is complete, every past inextendible causal curve on an
interval with greatest element `a` is an oriented reparametrization of a past inextendible causal
curve on `(-∞, 0]` that ends at `γ a` and has unit speed at almost every parameter. -/
theorem IsFutureCausalCurveOn.exists_unitSpeed_Iic (h : τ.IsFutureCausalCurveOn γ s)
    (hs : s.OrdConnected) (hγ : IsPastInextendible γ s) (ha : IsGreatest s a) :
    ∃ δ : ℝ → M, δ 0 = γ a ∧ IsOrientedReparametrization γ s δ (Iic 0) ∧
      τ.IsFutureCausalCurveOn δ (Iic 0) ∧ IsPastInextendible δ (Iic 0) ∧
      ∀ᵐ t, t ≤ 0 → ‖curveVelocity I δ t‖ = 1 := by
  have hac := h.isLocallyAbsolutelyContinuousCurveOn
  have hv := h.ae_isFutureCausal_curveVelocity
  have hd : ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hv.mono fun _ ht hts ↦
    mdifferentiableAt_of_curveVelocity_ne_zero (ht hts).ne_zero
  obtain ⟨δ, hδ, hrep, hcausal, hunit⟩ := exists_isFutureCausalCurveOn_unitSpeed hac hs hv ha.1
  have hord := (hac.isOrientedChangeOfParameter_integral_norm_curveVelocity hs
    (hv.mono fun _ ht hts ↦ (ht hts).ne_zero) ha.1).ordConnected_right
  have h0 : (0 : ℝ) ∈ (fun x ↦ ∫ r in a..x, ‖curveVelocity I γ r‖) '' s :=
    ⟨a, ha.1, intervalIntegral.integral_same⟩
  have hIic : (fun x ↦ ∫ r in a..x, ‖curveVelocity I γ r‖) '' s = Iic 0 := by
    refine Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      simpa only [mem_Iic, intervalIntegral.integral_symm x a, neg_nonpos] using
        intervalIntegral.integral_nonneg (ha.2 hx) fun _ _ ↦ norm_nonneg (curveVelocity I γ _)
    · obtain ⟨z, hz, hyz⟩ := not_bddBelow_iff.1
        (hac.not_bddBelow_image_integral_norm_curveVelocity hs hd hγ ha.1) y
      exact hord.out hz h0 ⟨hyz.le, hy⟩
  rw [hIic] at hrep hcausal hunit
  exact ⟨δ, by simpa using (hδ ha.1).symm, hrep, hcausal, hrep.isPastInextendible_iff.1 hγ, hunit⟩

end Complete

end TauCeti.Manifold.LorentzianMetric.TimeOrientation
