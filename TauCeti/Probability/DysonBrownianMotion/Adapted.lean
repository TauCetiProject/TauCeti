/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DysonBrownianMotion.Truncation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Process.Adapted
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Interval

/-!
# Measurability and adaptedness of truncated Dyson trajectories

The solution of the truncated Dyson equation at time `t` is a measurable function of the initial
configuration and the forcing restricted to `[0, t]`. Consequently continuous adapted forcing and
an initial configuration measurable at time zero give strongly adapted, strongly progressively
measurable truncated trajectories. These conclusions hold on the original filtration, without
usual conditions or completion, and for random initial configurations. As in `truncatedDysonPath`,
the time-zero value is `x ω + w 0 ω`; it equals `x ω` when the forcing starts at zero.

The finite-horizon solution operator is continuous in the uniform topology by the Grönwall
estimate for `truncatedDysonPath`. Causality permits extending a restricted forcing constantly
past the horizon, so no measurability of future forcing is needed.

The truncation construction follows G. W. Anderson, A. Guionnet, O. Zeitouni,
*An Introduction to Random Matrices* (2010), §4.3.1.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace TauCeti.Probability

private theorem continuous_truncatedDysonPath_extend {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (t : ℝ≥0) [Fact ((0 : ℝ≥0) ≤ t)] :
    Continuous (fun p : (Fin n → ℝ) × C(Icc (0 : ℝ≥0) t, Fin n → ℝ) ↦
      truncatedDysonPath hε n p.1 (ContinuousMap.IccExtendCM p.2)
        (ContinuousMap.IccExtendCM p.2).continuous t) := by
  let K := NNReal.mk (2 * Real.exp (2 * ε⁻¹ ^ 2 * (t : ℝ))) (by positivity)
  apply LipschitzWith.continuous (K := K)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := dist_truncatedDysonPath_le hε n p.1 q.1
    (ContinuousMap.IccExtendCM p.2).continuous (ContinuousMap.IccExtendCM q.2).continuous
    (T := t) (δ := dist p.2 q.2) (fun s hs ↦ by
      simpa only [ContinuousMap.IccExtendCM_of_mem ⟨bot_le, hs⟩] using
        ContinuousMap.dist_apply_le_dist (f := p.2) (g := q.2) ⟨s, bot_le, hs⟩) le_rfl
  calc
    _ ≤ (dist p.1 q.1 + dist p.2 q.2) * Real.exp (2 * ε⁻¹ ^ 2 * (t : ℝ)) := h
    _ ≤ (dist p q + dist p q) * Real.exp (2 * ε⁻¹ ^ 2 * (t : ℝ)) := by
      rw [Prod.dist_eq]
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = (K : ℝ) * dist p q := by rw [NNReal.coe_mk]; ring

/-- The truncated trajectory at `t` is measurable using only a measurable initial configuration
and measurable forcing values up to `t`. Every sample path of the forcing is continuous. -/
theorem measurable_truncatedDysonPath {Ω : Type*} [MeasurableSpace Ω]
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) {x : Ω → Fin n → ℝ}
    {w : ℝ≥0 → Ω → Fin n → ℝ} (hw : ∀ ω, Continuous (w · ω)) (t : ℝ≥0)
    (hx : Measurable x) (hm : ∀ s ≤ t, Measurable (w s)) :
    Measurable (fun ω ↦ truncatedDysonPath hε n (x ω) (w · ω) (hw ω) t) := by
  have : Fact ((0 : ℝ≥0) ≤ t) := ⟨bot_le⟩
  let W : Ω → C(Icc (0 : ℝ≥0) t, Fin n → ℝ) := fun ω ↦
    ⟨fun s ↦ w s ω, (hw ω).comp continuous_subtypeVal⟩
  have hW : Measurable W := ContinuousMap.measurable_iff_eval.2 fun s ↦ hm s s.property.2
  have hmeas := (continuous_truncatedDysonPath_extend hε n t).measurable.comp (hx.prodMk hW)
  convert hmeas using 1
  funext ω
  symm
  exact truncatedDysonPath_eq_of_eqOn hε n (x ω)
    (ContinuousMap.IccExtendCM (W ω)).continuous (hw ω)
    (fun s hs ↦ ContinuousMap.IccExtendCM_of_mem (f := W ω) (x := s) ⟨bot_le, hs⟩) le_rfl

/-- Continuous adapted forcing generates strongly adapted truncated Dyson trajectories, including
when the initial configuration is random and measurable at time zero. No usual conditions on the
filtration are required. -/
theorem stronglyAdapted_truncatedDysonPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    {x : Ω → Fin n → ℝ} {w : ℝ≥0 → Ω → Fin n → ℝ}
    (hw : ∀ ω, Continuous (w · ω)) (hx : Measurable[ℱ 0] x) (hm : Adapted ℱ w) :
    StronglyAdapted ℱ (fun t ω ↦ truncatedDysonPath hε n (x ω) (w · ω) (hw ω) t) := by
  intro t
  exact (@measurable_truncatedDysonPath Ω (ℱ t) ε hε n x w hw t
    (hx.mono (ℱ.mono bot_le) le_rfl) (fun s hs ↦ hm.measurable_le hs)).stronglyMeasurable

/-- Truncated Dyson trajectories driven by continuous adapted forcing are strongly progressively
measurable. In particular they can be used as state processes in stopped stochastic integrals. -/
theorem isStronglyProgressive_truncatedDysonPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    {x : Ω → Fin n → ℝ} {w : ℝ≥0 → Ω → Fin n → ℝ}
    (hw : ∀ ω, Continuous (w · ω)) (hx : Measurable[ℱ 0] x) (hm : Adapted ℱ w) :
    IsStronglyProgressive ℱ (fun t ω ↦ truncatedDysonPath hε n (x ω) (w · ω) (hw ω) t) :=
  (stronglyAdapted_truncatedDysonPath hε n hw hx hm).isStronglyProgressive_of_continuous
    (fun ω ↦ continuous_truncatedDysonPath hε n (x ω) (w · ω) (hw ω))

end TauCeti.Probability
