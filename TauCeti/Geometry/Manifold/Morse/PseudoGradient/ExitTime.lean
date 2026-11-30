/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ExitTime.Level
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow

/-!
# Stopped pseudo-gradient trajectories in a band between regular levels

Let `f` be a Morse function on a compact boundaryless manifold `M` and `X` a pseudo-gradient field
adapted to `f`, and let `a` and `b` be regular values of `f`. The band `W = f⁻¹[a, b]` is a
cobordism from its lower level `W₀ = f⁻¹(a)` to its upper level `W₁ = f⁻¹(b)`, and the flow of
`X`, along which `f` decreases, enters `W` through `W₁` and leaves it through `W₀`. It does not
preserve `W`, so the relative Morse theory of `(W, W₀)` uses the trajectories of `X` *stopped* at
their first exit through `W₀`: the flow `Flow.stopAtExit` stopped at the exit time
`Flow.exitTime` from `W`. This file specializes the exit times from a band of a function decreasing
along a flow (`TauCeti.Dynamics.Flow.ExitTime.Level`) to the flow of `X`.

* Along the orbit of a regular point, `f` strictly decreases, so the orbits through a regular
  level strictly decrease below it
  (`TauCeti.IsAdaptedPseudoGradient.apply_flow_lt_of_isRegularValue`). These are the hypotheses
  of the band results for the flow of `X`.
* **Exits are through `W₀`.** A point of `W` leaves it at once exactly when it lies on `W₀`
  (`TauCeti.IsAdaptedPseudoGradient.exitTime_preimage_Icc_eq_zero_iff`). The exit time is the time
  at which the orbit reaches `W₀`
  (`TauCeti.IsAdaptedPseudoGradient.exitTime_preimage_Icc_eq_ofReal_iff`), so at a finite exit
  time the orbit of a point of `W` is on `W₀`
  (`TauCeti.IsAdaptedPseudoGradient.apply_flow_exitTime_preimage_Icc`).
* **The orbits that never exit.** A point of `W` never leaves it exactly when it lies on the
  stable manifold of a critical point `p` of `f` with `a < f p`
  (`TauCeti.IsAdaptedPseudoGradient.exitTime_preimage_Icc_eq_top_iff`); then `f p ≤ b` as well,
  so `p` is a critical point inside `W`.
* **The stopped flow.** The exit time is continuous on `W`
  (`TauCeti.IsAdaptedPseudoGradient.continuousOn_exitTime_preimage_Icc`), so the stopped flow is a
  continuous self-map of `W`, homotopic to the identity relative to `W₀`
  (`TauCeti.IsAdaptedPseudoGradient.homotopicRel_stopAtExitMap_preimage_Icc`), which carries every
  point leaving `W` by time `t` to `W₀`
  (`TauCeti.IsAdaptedPseudoGradient.mapsTo_stopAtExit_preimage_Icc`).

Here the band lies in a compact boundaryless manifold, on which the flow of `X` is defined for all
times. The results of `TauCeti.Dynamics.Flow.ExitTime.Level` apply to any flow along which a
continuous function is antitone and strictly decreases through the lower level of the band; the
continuity of the exit time and the homotopy also need strict decrease through the upper level.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.exitTime_preimage_Icc_eq_zero_iff`,
  `TauCeti.IsAdaptedPseudoGradient.exitTime_preimage_Icc_eq_ofReal_iff`,
  `TauCeti.IsAdaptedPseudoGradient.apply_flow_exitTime_preimage_Icc`: exits are through the lower
  level, at the time of arrival there.
* `TauCeti.IsAdaptedPseudoGradient.exitTime_preimage_Icc_eq_top_iff`: the points never leaving
  the band are those on the stable manifolds of the critical points in the band.
* `TauCeti.IsAdaptedPseudoGradient.continuousOn_exitTime_preimage_Icc`: the exit time is
  continuous on the band.
* `TauCeti.IsAdaptedPseudoGradient.homotopicRel_stopAtExitMap_preimage_Icc`,
  `TauCeti.IsAdaptedPseudoGradient.mapsTo_stopAtExit_preimage_Icc`: the stopped flow is homotopic
  to the identity of the band relative to the lower level, and ends on it.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §3
  (gradient-like vector fields on a cobordism).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.1 (the flow of an adapted pseudo-gradient).
-/

public section

open Filter Set
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {a b : ℝ} {x : M}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)
include hX

/-- **Exits are through the lower level.** If `a` is a regular value of `f`, a point of the band
`f⁻¹[a, b]` leaves the band at once under the flow of `X` exactly when it lies on the lower level
`f⁻¹(a)`. -/
theorem exitTime_preimage_Icc_eq_zero_iff (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hx : x ∈ f ⁻¹' Icc a b) : hX.flow.exitTime (f ⁻¹' Icc a b) x = 0 ↔ f x = a :=
  Flow.exitTime_preimage_Icc_eq_zero_iff hX.mdifferentiable.continuous hX.antitone_flow
    (hX.apply_flow_lt_of_isRegularValue ha) hx

/-- **The exit time is the time of arrival at the lower level.** If `a` is a regular value of `f`,
the exit time of a point of the band `f⁻¹[a, b]` from the band under the flow of `X` is `t ≥ 0`
exactly when its orbit is on the lower level `f⁻¹(a)` at time `t`. -/
theorem exitTime_preimage_Icc_eq_ofReal_iff (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hx : x ∈ f ⁻¹' Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    hX.flow.exitTime (f ⁻¹' Icc a b) x = ENNReal.ofReal t ↔ f (hX.flow t x) = a :=
  Flow.exitTime_preimage_Icc_eq_ofReal_iff hX.mdifferentiable.continuous hX.antitone_flow
    (hX.apply_flow_lt_of_isRegularValue ha) hx ht

/-- **The exit is on the lower level.** If `a` is a regular value of `f`, a point of the band
`f⁻¹[a, b]` leaving the band under the flow of `X` does so on the lower level `f⁻¹(a)`. -/
theorem apply_flow_exitTime_preimage_Icc (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hx : x ∈ f ⁻¹' Icc a b) (h : hX.flow.exitTime (f ⁻¹' Icc a b) x ≠ ⊤) :
    f (hX.flow (hX.flow.exitTime (f ⁻¹' Icc a b) x).toReal x) = a :=
  Flow.apply_exitTime_preimage_Icc hX.mdifferentiable.continuous hX.antitone_flow
    (hX.apply_flow_lt_of_isRegularValue ha) hx h

/-- **The orbits that never leave the band.** If `a` is a regular value of `f`, a point of the
band `f⁻¹[a, b]` never leaves the band under the flow of `X` exactly when it lies on the stable
manifold of a critical point `p` of `f` above the lower level, `a < f p`. -/
theorem exitTime_preimage_Icc_eq_top_iff (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hx : x ∈ f ⁻¹' Icc a b) :
    hX.flow.exitTime (f ⁻¹' Icc a b) x = ⊤ ↔
      ∃ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 ∧ a < f p ∧ x ∈ hX.flow.stableSet p := by
  have hf := hX.mdifferentiable.continuous
  rw [Flow.exitTime_preimage_Icc_eq_top_iff (hX.antitone_flow x) hx]
  refine ⟨fun h ↦ ?_, fun ⟨p, _, hp, hxp⟩ t _ ↦
    hp.le.trans <| (hX.antitone_flow x).le_of_tendsto
      ((hf.tendsto p).comp (Flow.mem_stableSet.1 hxp)) t⟩
  -- the orbit converges to a critical point, at which `f` is at least `a`, hence above `a`
  obtain ⟨p, hp, hlim⟩ := hX.exists_tendsto_atTop x
  have hle : a ≤ f p :=
    ge_of_tendsto ((hf.tendsto p).comp hlim) ((eventually_ge_atTop 0).mono h)
  -- a critical point is a rest point, so it does not lie on the regular level `f⁻¹(a)`
  refine ⟨p, hp, lt_of_le_of_ne hle fun hpa ↦ ?_, Flow.mem_stableSet.2 hlim⟩
  have := hX.apply_flow_lt_of_isRegularValue ha p hpa.symm 1 one_pos
  rw [hX.flow_apply_of_mfderiv_eq_zero hp] at this
  exact this.ne' hpa

/-- **Continuity of the exit time.** If `a` and `b` are regular values of `f`, the exit time from
the band `f⁻¹[a, b]` under the flow of `X` is continuous on the band as a map to `[0, ∞]`. -/
theorem continuousOn_exitTime_preimage_Icc (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b) :
    ContinuousOn (hX.flow.exitTime (f ⁻¹' Icc a b)) (f ⁻¹' Icc a b) :=
  Flow.continuousOn_exitTime_preimage_Icc hX.mdifferentiable.continuous hX.antitone_flow
    (hX.apply_flow_lt_of_isRegularValue ha)
    (hX.apply_flow_lt_of_isRegularValue hb)

/-- **The stopped flow is a deformation of the band relative to its lower level.** If `a` and `b`
are regular values of `f`, the flow of `X` stopped at the exit from the band `f⁻¹[a, b]` is
homotopic to the identity of the band relative to the lower level `f⁻¹(a)`. -/
theorem homotopicRel_stopAtExitMap_preimage_Icc (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b) (t : ℝ≥0) :
    (ContinuousMap.id (f ⁻¹' Icc a b)).HomotopicRel
      (hX.flow.stopAtExitMap (isClosed_Icc.preimage hX.mdifferentiable.continuous)
        (hX.continuousOn_exitTime_preimage_Icc ha hb) t)
      {x | f x = a} :=
  Flow.homotopicRel_stopAtExitMap_preimage_Icc hX.mdifferentiable.continuous hX.antitone_flow
    (hX.apply_flow_lt_of_isRegularValue ha)
    (hX.apply_flow_lt_of_isRegularValue hb) t

/-- **The stopped flow ends on the lower level.** If `a` is a regular value of `f`, at time `t` the
flow of `X` stopped at the exit from the band `f⁻¹[a, b]` sends the points of the band leaving it
by time `t` to the lower level `f⁻¹(a)`. -/
theorem mapsTo_stopAtExit_preimage_Icc (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (t : ℝ≥0) :
    MapsTo (hX.flow.stopAtExit (f ⁻¹' Icc a b) t)
      {x ∈ f ⁻¹' Icc a b | hX.flow.exitTime (f ⁻¹' Icc a b) x ≤ t} (f ⁻¹' {a}) :=
  Flow.mapsTo_stopAtExit_preimage_Icc hX.mdifferentiable.continuous hX.antitone_flow
    (hX.apply_flow_lt_of_isRegularValue ha) t

end IsAdaptedPseudoGradient

end TauCeti
