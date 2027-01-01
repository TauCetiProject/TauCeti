/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Inextendible.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength.AbsolutelyContinuous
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

* `exists_isFutureCausalCurveOn_unit_speed` and `exists_isFutureCausalCurve_unit_speed`: absolutely
  continuous curves with causal velocities on arbitrary and on closed intervals.
* `IsFutureCausalCurve.exists_unit_speed` and `IsFutureTimelikeLipschitzCurve.exists_unit_speed`:
  locally Lipschitz causal and timelike curves on closed intervals.
* `exists_isInextendibleCausalCurve_univ_unit_speed`, `exists_isFutureCausalCurveOn_Ici_unit_speed`
  and `exists_isFutureCausalCurveOn_Iic_unit_speed`: inextendible absolutely continuous curves with
  causal velocities, for a complete auxiliary metric.
* `IsInextendibleCausalCurve.exists_unit_speed_univ`, `IsFutureCausalCurveOn.exists_unit_speed_Ici`
  and `IsFutureCausalCurveOn.exists_unit_speed_Iic`: the same for locally Lipschitz causal curves.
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

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Causal curves parametrized by auxiliary arc length.** Let `γ` be a locally absolutely
continuous curve on an interval `s` whose velocity is future-directed causal at almost every
parameter, and let `σ` be its arc length for an auxiliary Riemannian metric, measured from
`t₀ ∈ s`. Then `γ = δ ∘ σ` on `s` for a future-directed causal curve `δ` on the interval `σ '' s`
with unit speed at almost every parameter, and `γ` is an oriented reparametrization of `δ`. -/
theorem exists_isFutureCausalCurveOn_unit_speed (h : IsLocallyAbsolutelyContinuousCurveOn I γ s)
    (hs : s.OrdConnected) (hv : ∀ᵐ t, t ∈ s → τ.IsFutureCausal (curveVelocity I γ t))
    (ht₀ : t₀ ∈ s) :
    ∃ δ : ℝ → M, EqOn γ (δ ∘ fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) s ∧
      IsOrientedReparametrization γ s δ ((fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s) ∧
      τ.IsFutureCausalCurveOn δ ((fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s) ∧
      ∀ᵐ y, y ∈ (fun x ↦ ∫ r in t₀..x, ‖curveVelocity I γ r‖) '' s →
        ‖curveVelocity I δ y‖ = 1 := by
  obtain ⟨δ, hδ, hrep, hcausal, hunit⟩ := h.exists_unit_speed_reparametrization_velocityIn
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
theorem exists_isFutureCausalCurve_unit_speed
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ (Icc a b)) (hab : a < b)
    (hv : ∀ᵐ t ∂volume.restrict (Icc a b), τ.IsFutureCausal (curveVelocity I γ t)) :
    ∃ δ : ℝ → M, δ 0 = γ a ∧ δ (∫ r in a..b, ‖curveVelocity I γ r‖) = γ b ∧
      IsOrientedReparametrization γ (Icc a b) δ (Icc 0 (∫ r in a..b, ‖curveVelocity I γ r‖)) ∧
      τ.IsFutureCausalCurve δ 0 (∫ r in a..b, ‖curveVelocity I γ r‖) ∧
      ∀ᵐ y ∂volume.restrict (Icc 0 (∫ r in a..b, ‖curveVelocity I γ r‖)),
        ‖curveVelocity I δ y‖ = 1 := by
  simp only [isFutureCausalCurve_iff_isLipschitzCurveWithVelocityIn]
  exact h.exists_unit_speed_reparametrization_velocityIn_Icc
    (fun _ _ _ hc hv ↦ IsFutureCausal.smul hc hv) (fun _ hp ↦ IsFutureCausal.ne_zero hp) hab
    (by simpa only [curveVelocityLift_apply, mem_ofPred_eq] using hv)

/-- Every future-directed causal curve on `[a, b]` is an oriented reparametrization of a
future-directed causal curve on `[0, L]` with the same endpoints and with unit speed for the
auxiliary Riemannian metric at almost every parameter. -/
theorem IsFutureCausalCurve.exists_unit_speed (h : τ.IsFutureCausalCurve γ a b) :
    ∃ δ : ℝ → M, δ 0 = γ a ∧ δ (∫ r in a..b, ‖curveVelocity I γ r‖) = γ b ∧
      IsOrientedReparametrization γ (Icc a b) δ (Icc 0 (∫ r in a..b, ‖curveVelocity I γ r‖)) ∧
      τ.IsFutureCausalCurve δ 0 (∫ r in a..b, ‖curveVelocity I γ r‖) ∧
      ∀ᵐ y ∂volume.restrict (Icc 0 (∫ r in a..b, ‖curveVelocity I γ r‖)),
        ‖curveVelocity I δ y‖ = 1 :=
  exists_isFutureCausalCurve_unit_speed
    h.isLocallyLipschitzCurveOn.isLocallyAbsolutelyContinuousCurveOn h.lt
    (isFutureCausalCurve_iff.1 h).2.2

/-- Every future-directed timelike Lipschitz curve on `[a, b]` is an oriented reparametrization of a
future-directed timelike Lipschitz curve on `[0, L]` with the same endpoints and with unit speed for
the auxiliary Riemannian metric at almost every parameter. -/
theorem IsFutureTimelikeLipschitzCurve.exists_unit_speed
    (h : τ.IsFutureTimelikeLipschitzCurve γ a b) :
    ∃ δ : ℝ → M, δ 0 = γ a ∧ δ (∫ r in a..b, ‖curveVelocity I γ r‖) = γ b ∧
      IsOrientedReparametrization γ (Icc a b) δ (Icc 0 (∫ r in a..b, ‖curveVelocity I γ r‖)) ∧
      τ.IsFutureTimelikeLipschitzCurve δ 0 (∫ r in a..b, ‖curveVelocity I γ r‖) ∧
      ∀ᵐ y ∂volume.restrict (Icc 0 (∫ r in a..b, ‖curveVelocity I γ r‖)),
        ‖curveVelocity I δ y‖ = 1 := by
  simp only [isFutureTimelikeLipschitzCurve_iff_isLipschitzCurveWithVelocityIn]
  exact h.isLocallyLipschitzCurveOn.isLocallyAbsolutelyContinuousCurveOn
    |>.exists_unit_speed_reparametrization_velocityIn_Icc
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
theorem IsFutureCausalCurveOn.lipschitzOnWith_one_of_unit_speed (h : τ.IsFutureCausalCurveOn γ s)
    (hs : s.OrdConnected) (hunit : ∀ᵐ t, t ∈ s → ‖curveVelocity I γ t‖ = 1) :
    LipschitzOnWith 1 γ s :=
  h.isLocallyAbsolutelyContinuousCurveOn.lipschitzOnWith_of_ae_norm_curveVelocity_le hs
    h.ae_mdifferentiableAt (hunit.mono fun _ ht hts ↦ by simpa using (ht hts).le)

/-- **Inextendible causal curves are parametrized by `ℝ` with unit speed.** Let `γ` be a locally
absolutely continuous curve on an interval, inextendible at both ends, whose velocity is
future-directed causal at almost every parameter. If the auxiliary Riemannian metric is complete,
`γ` is an oriented reparametrization of an inextendible causal curve on `ℝ` with unit speed at
almost every parameter. -/
theorem exists_isInextendibleCausalCurve_univ_unit_speed
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s)
    (hs : s.OrdConnected) (hv : ∀ᵐ t, t ∈ s → τ.IsFutureCausal (curveVelocity I γ t))
    (hp : IsPastInextendible γ s) (hf : IsFutureInextendible γ s) :
    ∃ δ : ℝ → M, IsOrientedReparametrization γ s δ univ ∧ τ.IsInextendibleCausalCurve δ univ ∧
      ∀ᵐ t, ‖curveVelocity I δ t‖ = 1 := by
  have : Nonempty M := ⟨γ 0⟩
  obtain ⟨t₀, ht₀⟩ := hf.nonempty
  obtain ⟨δ, -, hrep, hcausal, hunit⟩ := exists_isFutureCausalCurveOn_unit_speed h hs hv ht₀
  rw [h.image_integral_norm_curveVelocity_eq_univ hs
    (hv.mono fun _ ht hts ↦ mdifferentiableAt_of_curveVelocity_ne_zero (ht hts).ne_zero)
    hp hf ht₀] at hrep hcausal hunit
  exact ⟨δ, hrep, ⟨ordConnected_univ, hcausal, hrep.isFutureInextendible_iff.1 hf,
    hrep.isPastInextendible_iff.1 hp⟩, hunit.mono fun _ ht ↦ ht (mem_univ _)⟩

/-- **Future inextendible causal curves with an initial point are parametrized by `[0, ∞)` with unit
speed.** Let `γ` be a locally absolutely continuous, future inextendible curve on an interval with
least element `a` whose velocity is future-directed causal at almost every parameter. If the
auxiliary Riemannian metric is complete, `γ` is an oriented reparametrization of a future
inextendible causal curve on `[0, ∞)` that starts at `γ a` and has unit speed at almost every
parameter. -/
theorem exists_isFutureCausalCurveOn_Ici_unit_speed
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s)
    (hs : s.OrdConnected) (hv : ∀ᵐ t, t ∈ s → τ.IsFutureCausal (curveVelocity I γ t))
    (hγ : IsFutureInextendible γ s) (ha : IsLeast s a) :
    ∃ δ : ℝ → M, δ 0 = γ a ∧ IsOrientedReparametrization γ s δ (Ici 0) ∧
      τ.IsFutureCausalCurveOn δ (Ici 0) ∧ IsFutureInextendible δ (Ici 0) ∧
      ∀ᵐ t, 0 ≤ t → ‖curveVelocity I δ t‖ = 1 := by
  obtain ⟨δ, hδ, hrep, hcausal, hunit⟩ := exists_isFutureCausalCurveOn_unit_speed h hs hv ha.1
  rw [h.image_integral_norm_curveVelocity_eq_Ici hs
    (hv.mono fun _ ht hts ↦ mdifferentiableAt_of_curveVelocity_ne_zero (ht hts).ne_zero)
    hγ ha] at hrep hcausal hunit
  exact ⟨δ, by simpa using (hδ ha.1).symm, hrep, hcausal, hrep.isFutureInextendible_iff.1 hγ, hunit⟩

/-- **Past inextendible causal curves with a final point are parametrized by `(-∞, 0]` with unit
speed.** Let `γ` be a locally absolutely continuous, past inextendible curve on an interval with
greatest element `a` whose velocity is future-directed causal at almost every parameter. If the
auxiliary Riemannian metric is complete, `γ` is an oriented reparametrization of a past inextendible
causal curve on `(-∞, 0]` that ends at `γ a` and has unit speed at almost every parameter. -/
theorem exists_isFutureCausalCurveOn_Iic_unit_speed
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s)
    (hs : s.OrdConnected) (hv : ∀ᵐ t, t ∈ s → τ.IsFutureCausal (curveVelocity I γ t))
    (hγ : IsPastInextendible γ s) (ha : IsGreatest s a) :
    ∃ δ : ℝ → M, δ 0 = γ a ∧ IsOrientedReparametrization γ s δ (Iic 0) ∧
      τ.IsFutureCausalCurveOn δ (Iic 0) ∧ IsPastInextendible δ (Iic 0) ∧
      ∀ᵐ t, t ≤ 0 → ‖curveVelocity I δ t‖ = 1 := by
  obtain ⟨δ, hδ, hrep, hcausal, hunit⟩ := exists_isFutureCausalCurveOn_unit_speed h hs hv ha.1
  rw [h.image_integral_norm_curveVelocity_eq_Iic hs
    (hv.mono fun _ ht hts ↦ mdifferentiableAt_of_curveVelocity_ne_zero (ht hts).ne_zero)
    hγ ha] at hrep hcausal hunit
  exact ⟨δ, by simpa using (hδ ha.1).symm, hrep, hcausal, hrep.isPastInextendible_iff.1 hγ, hunit⟩

/-- If the auxiliary Riemannian metric is complete, every inextendible causal curve is an oriented
reparametrization of an inextendible causal curve on `ℝ` with unit speed at almost every
parameter. -/
theorem IsInextendibleCausalCurve.exists_unit_speed_univ (h : τ.IsInextendibleCausalCurve γ s) :
    ∃ δ : ℝ → M, IsOrientedReparametrization γ s δ univ ∧ τ.IsInextendibleCausalCurve δ univ ∧
      ∀ᵐ t, ‖curveVelocity I δ t‖ = 1 :=
  exists_isInextendibleCausalCurve_univ_unit_speed
    h.isFutureCausalCurveOn.isLocallyAbsolutelyContinuousCurveOn h.ordConnected
    h.isFutureCausalCurveOn.ae_isFutureCausal_curveVelocity h.isPastInextendible
    h.isFutureInextendible

/-- If the auxiliary Riemannian metric is complete, every future inextendible causal curve on an
interval with least element `a` is an oriented reparametrization of a future inextendible causal
curve on `[0, ∞)` that starts at `γ a` and has unit speed at almost every parameter. -/
theorem IsFutureCausalCurveOn.exists_unit_speed_Ici (h : τ.IsFutureCausalCurveOn γ s)
    (hs : s.OrdConnected) (hγ : IsFutureInextendible γ s) (ha : IsLeast s a) :
    ∃ δ : ℝ → M, δ 0 = γ a ∧ IsOrientedReparametrization γ s δ (Ici 0) ∧
      τ.IsFutureCausalCurveOn δ (Ici 0) ∧ IsFutureInextendible δ (Ici 0) ∧
      ∀ᵐ t, 0 ≤ t → ‖curveVelocity I δ t‖ = 1 :=
  exists_isFutureCausalCurveOn_Ici_unit_speed h.isLocallyAbsolutelyContinuousCurveOn hs
    h.ae_isFutureCausal_curveVelocity hγ ha

/-- If the auxiliary Riemannian metric is complete, every past inextendible causal curve on an
interval with greatest element `a` is an oriented reparametrization of a past inextendible causal
curve on `(-∞, 0]` that ends at `γ a` and has unit speed at almost every parameter. -/
theorem IsFutureCausalCurveOn.exists_unit_speed_Iic (h : τ.IsFutureCausalCurveOn γ s)
    (hs : s.OrdConnected) (hγ : IsPastInextendible γ s) (ha : IsGreatest s a) :
    ∃ δ : ℝ → M, δ 0 = γ a ∧ IsOrientedReparametrization γ s δ (Iic 0) ∧
      τ.IsFutureCausalCurveOn δ (Iic 0) ∧ IsPastInextendible δ (Iic 0) ∧
      ∀ᵐ t, t ≤ 0 → ‖curveVelocity I δ t‖ = 1 :=
  exists_isFutureCausalCurveOn_Iic_unit_speed h.isLocallyAbsolutelyContinuousCurveOn hs
    h.ae_isFutureCausal_curveVelocity hγ ha

end Complete

end TauCeti.Manifold.LorentzianMetric.TimeOrientation
