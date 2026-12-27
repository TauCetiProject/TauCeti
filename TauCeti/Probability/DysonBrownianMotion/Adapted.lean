/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DysonBrownianMotion.Truncation
public import TauCeti.Probability.Process.Filtration.NullAugmentation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Process.Adapted
import TauCeti.Probability.Process.PathLaw.Continuous
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Interval

/-!
# Measurability and adaptedness of Dyson solutions and their truncations

The solution of the truncated Dyson equation at time `t` is a measurable function of the initial
configuration and the forcing restricted to `[0, t]`. Consequently continuous adapted forcing and
an initial configuration measurable at time zero give strongly adapted, strongly progressively
measurable truncated trajectories. These truncation results hold on the original filtration,
without usual conditions or completion, and for random initial configurations.
As in `truncatedDysonPath`, the time-zero value is `x ω + w 0 ω`. It equals `x ω` when the forcing
starts at zero.

The finite-horizon solution operator is continuous in the uniform topology by the Grönwall
estimate for `truncatedDysonPath`. Causality permits extending a restricted forcing constantly
past the horizon, so no measurability of future forcing is needed.

For genuine solutions, `IsDysonSolution` specifies the paths only almost surely. We therefore
prove adaptedness after null augmentation.

## Main results

* `TauCeti.Probability.measurable_dysonSolutionMap`: the value of `dysonSolutionMap` at time `t` is
  measurable in the start and the driving path up to time `t`.
* `TauCeti.Probability.IsDysonSolution.ae_eq_dysonSolutionMap`: a solution is almost surely
  `dysonSolutionMap` at a continuous realization of its scaled driving noise.
* `TauCeti.Probability.IsDysonSolution.stronglyAdapted_nullAugment`: a solution is strongly
  adapted to the null-augmented filtration whenever the driving noise is adapted to it.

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

variable {n : ℕ}

/-- The value of `dysonSolutionMap` at time `t` is a measurable function of the start and of the
values of the driving path up to time `t`. The measurable structure on `Ω` is arbitrary, so it may
be the one of a filtration at time `t`. -/
theorem measurable_dysonSolutionMap {Ω : Type*} [MeasurableSpace Ω] {x : Ω → Fin n → ℝ}
    {w : Ω → C(ℝ≥0, Fin n → ℝ)} {t : ℝ≥0} (hx : Measurable x)
    (hw : ∀ s ≤ t, Measurable fun ω ↦ w ω s) :
    Measurable fun ω ↦ dysonSolutionMap n (x ω) (w ω) t := by
  simp_rw [dysonSolutionMap_def]
  exact (StronglyMeasurable.limUnder fun k ↦ (measurable_truncatedDysonPath
    (Nat.one_div_pos_of_nat (n := k)) n (w := fun s ω ↦ w ω s) (fun ω ↦ (w ω).continuous)
    t hx hw).stronglyMeasurable).measurable

namespace IsDysonSolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {β : ℝ} {x : Fin n → ℝ}
  {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → Fin n → ℝ}

/-- A Dyson solution agrees almost surely with `dysonSolutionMap` applied to any continuous
realization `W` of its scaled driving noise. -/
theorem ae_eq_dysonSolutionMap (hX : IsDysonSolution β n x P B X)
    {W : Ω → C(ℝ≥0, Fin n → ℝ)} (hW : ∀ᵐ ω ∂P, ∀ s, W ω s = fun i ↦ √(2 / (β * n)) * B i s ω) :
    ∀ᵐ ω ∂P, (X · ω) = dysonSolutionMap n x (W ω) := by
  filter_upwards [hX.ae_isDysonPath, hW] with ω hω hWω
  have : IsDysonPath n x (W ω) (X · ω) := (funext hWω : (W ω : ℝ≥0 → Fin n → ℝ) = _) ▸ hω
  exact this.eq_dysonSolutionMap

/-- At each time, a Dyson solution is measurable for the null-augmented filtration if its
driving noise is adapted to that filtration. -/
theorem measurable_nullAugment {ℱ : Filtration ℝ≥0 mΩ} (hX : IsDysonSolution β n x P B X)
    (hB : ∀ i t, Measurable[ℱ.nullAugment P t] (B i t)) (t : ℝ≥0) :
    Measurable[ℱ.nullAugment P t] (X t) := by
  have hm (s : ℝ≥0) : AEMeasurable (fun ω i ↦ √(2 / (β * n)) * B i s ω) P := by
    refine AEMeasurable.of_eval fun i ↦ ?_
    have hi : NullMeasurable (B i s) P :=
      fun _ hu ↦ (ℱ.nullAugment P).le s _ (hB i s hu)
    exact hi.aemeasurable.const_mul _
  obtain ⟨W, -, hW⟩ := exists_measurable_continuousMap_ae_eq
    (X := fun s ω i ↦ √(2 / (β * n)) * B i s ω) hm
    (hX.ae_isDysonPath.mono fun _ h ↦ h.continuous_driving)
  have hWm (s : ℝ≥0) (hs : s ≤ t) : Measurable[ℱ.nullAugment P t] fun ω ↦ W ω s := by
    have hBs : Measurable[ℱ.nullAugment P t] fun ω i ↦ √(2 / (β * n)) * B i s ω :=
      @Measurable.of_eval _ _ _ (ℱ.nullAugment P t) _ _ fun i ↦
        ((hB i s).mono ((ℱ.nullAugment P).mono hs) le_rfl).const_mul _
    rw [Filtration.nullAugment_apply] at hBs ⊢
    exact EventuallyMeasurable.congr hBs (hW.mono fun ω hω ↦ hω s)
  have hsol := @measurable_dysonSolutionMap n Ω (ℱ.nullAugment P t) (fun _ ↦ x) W t
    measurable_const hWm
  rw [Filtration.nullAugment_apply] at hsol ⊢
  refine EventuallyMeasurable.congr hsol ?_
  filter_upwards [hX.ae_eq_dysonSolutionMap hW] with ω hω
  exact congrFun hω t

/-- **Solutions of the Dyson system are strong solutions.** If the driving noise is adapted to the
null-augmented filtration of `ℱ`, then so is every solution. Adaptedness of the noise to `ℱ`
itself is sufficient by `MeasureTheory.Filtration.le_nullAugment`. -/
theorem stronglyAdapted_nullAugment {ℱ : Filtration ℝ≥0 mΩ} (hX : IsDysonSolution β n x P B X)
    (hB : ∀ i t, Measurable[ℱ.nullAugment P t] (B i t)) :
    StronglyAdapted (ℱ.nullAugment P) X :=
  fun t ↦ (hX.measurable_nullAugment hB t).stronglyMeasurable

end IsDysonSolution

end TauCeti.Probability
