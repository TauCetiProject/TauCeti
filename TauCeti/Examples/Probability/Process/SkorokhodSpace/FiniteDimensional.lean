/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Probability.Process.SkorokhodSpace.FiniteDimensional
public import TauCeti.Probability.Process.SkorokhodSpace.FixedJumps
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.Probability.Process.SkorokhodSpace.Concat
import TauCeti.Probability.Process.SkorokhodSpace.Convergence
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRightLim

/-!
# Checks: fixed jump times and finite-dimensional laws of càdlàg paths

These examples check the statements of `TauCeti.Probability.Process.SkorokhodSpace.FixedJumps` and
`TauCeti.Probability.Process.SkorokhodSpace.FiniteDimensional` on explicit real paths:

* the point mass at `1_{[1, ∞)}` has the single fixed jump time `1`, the law of `1_{[U, ∞)}` with
  `U` uniform on `[0, 1]` has none, and the point mass at `t ↦ ⌊t⌋` has infinitely many;
* tightness is needed to deduce convergence from finite-dimensional laws: the point masses at the
  spikes `1_{[1, 1 + 1 / (n + 1))}` have finite-dimensional laws converging to those of the zero
  path at all times other than `1`, but do not converge to it, so they are not tight;
* finite-dimensional laws need not converge at a fixed jump time of the limit: for `t > 0` the point
  masses at `1_{[t + 1 / (n + 1), ∞)}` converge to the point mass at `1_{[t, ∞)}`, but their
  evaluations at `t` do not; for `t = 0` the point masses themselves do not converge.
-/

open Filter Function MeasureTheory Set TauCeti.Cadlag
open scoped NNReal Topology

public noncomputable section

namespace TauCeti.Examples.SkorokhodFiniteDimensional

/-- The path `1_{[a, ∞)}`, which is `0` before `a` and `1` from `a` on. -/
def unitStep (a : ℝ≥0) : Cadlag ℝ := ⟨_, isCadlag_ite_le a 1 0⟩

/-- The values of `1_{[a, ∞)}`. -/
theorem unitStep_apply (a t : ℝ≥0) : unitStep a t = if a ≤ t then 1 else 0 := by rfl

/-- The path `1_{[a, ∞)}` is nondecreasing. -/
theorem monotone_unitStep (a : ℝ≥0) : Monotone (unitStep a) := fun x y hxy ↦ by
  simp only [unitStep_apply]
  split_ifs with hx hy
  exacts [le_rfl, absurd (hx.trans hxy) hy, zero_le_one, le_rfl]

/-- The path `1_{[a, ∞)}` has bounded variation. -/
theorem boundedVariationOn_unitStep (a : ℝ≥0) (S : Set ℝ≥0) : BoundedVariationOn (unitStep a) S :=
  ((monotone_unitStep a).monotoneOn S).boundedVariationOn (C := 1) fun x _ ↦ by
    rw [unitStep_apply]
    split_ifs <;> simp

/-- The path `1_{[a, ∞)}` is continuous away from `a`. -/
theorem continuousAt_unitStep {a t : ℝ≥0} (h : t ≠ a) : ContinuousAt (unitStep a) t := by
  rcases h.lt_or_gt with h | h
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    simp [unitStep_apply, not_le.2 (mem_Iio.1 hs)]
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    simp [unitStep_apply, (mem_Ioi.1 hs).le]

/-- For `a > 0`, the jump of `1_{[a, ∞)}` at `a` has size `1`. -/
theorem jumpSize_unitStep_self {a : ℝ≥0} (ha : 0 < a) : (unitStep a).jumpSize a = 1 := by
  have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ha⟩
  simp [jumpSize_eq_dist, funext (unitStep_apply a)]

/-- For `a > 0`, the jumps of `1_{[a, ∞)}` have size `1` at `a` and `0` at every other time. -/
theorem jumpSize_unitStep {a : ℝ≥0} (ha : 0 < a) (t : ℝ≥0) :
    (unitStep a).jumpSize t = if t = a then 1 else 0 := by
  split_ifs with h
  · rw [h, jumpSize_unitStep_self ha]
  · exact (jumpSize_eq_zero_iff _ _).2 (continuousAt_unitStep h)

/-- For `a > 0`, the path `1_{[a, ∞)}` increases by `1` at its jump at `a`, and it has no other
jump. -/
theorem unitStep_sub_leftLim {a : ℝ≥0} (ha : 0 < a) (t : ℝ≥0) :
    unitStep a t - leftLim (unitStep a) t = if t = a then 1 else 0 := by
  rw [← jumpSize_unitStep ha t, jumpSize_eq_dist, dist_comm, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.2 ((monotone_unitStep a).leftLim_le le_rfl))]

/-- For `a > 0`, the path `1_{[a, ∞)}` is discontinuous at `a`. -/
theorem not_continuousAt_unitStep {a : ℝ≥0} (ha : 0 < a) : ¬ContinuousAt (unitStep a) a :=
  (jumpSize_pos_iff _ _).1 (by simp [jumpSize_unitStep_self ha, -jumpSize_pos_iff])

/-- For `a > 0`, the path `1_{[a, ∞)}` jumps exactly at `a`. -/
theorem jumpSize_unitStep_pos_iff {a t : ℝ≥0} (ha : 0 < a) :
    0 < (unitStep a).jumpSize t ↔ t = a := by
  rw [jumpSize_pos_iff]
  refine ⟨not_imp_comm.1 continuousAt_unitStep, ?_⟩
  rintro rfl
  exact not_continuousAt_unitStep ha

/-- The path `1_{[a, ∞)}` is a measurable function of `a`. -/
theorem measurable_unitStep : Measurable unitStep :=
  measurable_iff_eval.2 fun t ↦ by
    simpa only [unitStep_apply] using
      Measurable.ite measurableSet_Iic measurable_const measurable_const

-- The point mass at `1_{[1, ∞)}` charges a jump at the time `1` and at no other time.
example : {t | Measure.dirac (unitStep 1) {x : Cadlag ℝ | 0 < x.jumpSize t} ≠ 0} = {1} := by
  ext t
  simp [Measure.dirac_apply, -jumpSize_pos_iff, jumpSize_unitStep_pos_iff one_pos]

-- The law of `1_{[U, ∞)}`, with `U` uniform on `[0, 1]`, has no fixed jump time, although each of
-- its paths with `U > 0` jumps.
example (t : ℝ≥0) :
    ∀ᵐ x : Cadlag ℝ ∂(volume : Measure unitInterval).map fun u : unitInterval ↦
      unitStep (Real.toNNReal u),
      ContinuousAt x t := by
  have hm : Measurable fun u : unitInterval ↦ unitStep (Real.toNNReal u) :=
    measurable_unitStep.comp (by fun_prop)
  rw [ae_map_iff hm.aemeasurable (measurableSet_setOf_continuousAt t)]
  have hsub : {u : unitInterval | t = Real.toNNReal u}.Subsingleton := fun u hu v hv ↦
    Subtype.ext <| (Real.toNNReal_eq_toNNReal_iff u.property.1 v.property.1).1 (hu.symm.trans hv)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hsub.measure_zero volume)] with u hu
  exact continuousAt_unitStep hu

/-- The path `t ↦ ⌊t⌋`. -/
def floorPath : Cadlag ℝ where
  toFun t := (⌊t⌋₊ : ℝ)
  isCadlag' := by
    refine Monotone.isCadlag (fun s t hst ↦ by simpa using Nat.floor_le_floor hst) fun t ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (Nat.lt_floor_add_one t)] with s hs
    rw [(Nat.floor_eq_iff (zero_le (a := s))).2 ⟨(Nat.floor_le zero_le).trans hs.1.le, hs.2⟩]

/-- The values of `t ↦ ⌊t⌋`. -/
theorem floorPath_apply (t : ℝ≥0) : floorPath t = (⌊t⌋₊ : ℝ) := by rfl

-- The set of fixed jump times is countable but need not be finite: under the point mass at
-- `t ↦ ⌊t⌋`, every positive integer is one.
example : {t | Measure.dirac floorPath {x : Cadlag ℝ | 0 < x.jumpSize t} ≠ 0}.Infinite := by
  refine (infinite_range_of_injective (f := fun n : ℕ ↦ (n : ℝ≥0) + 1) fun m n h ↦ by
    simpa using h).mono ?_
  rintro _ ⟨n, rfl⟩
  have hjump : ¬ContinuousAt floorPath ((n : ℝ≥0) + 1) := fun h ↦ by
    have : (𝓝[<] ((n : ℝ≥0) + 1)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, by positivity⟩
    have hle : floorPath ((n : ℝ≥0) + 1) ≤ n := by
      refine le_of_tendsto (h.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ((n : ℝ≥0) + 1)))) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [floorPath_apply]
      exact_mod_cast Nat.lt_succ_iff.1 ((Nat.floor_lt zero_le).2 (by simpa using hs))
    have hval : floorPath ((n : ℝ≥0) + 1) = n + 1 := by
      have : ⌊(n : ℝ≥0) + 1⌋₊ = n + 1 := by exact_mod_cast Nat.floor_natCast (R := ℝ≥0) (n + 1)
      rw [floorPath_apply, this, Nat.cast_add_one]
    linarith
  simp [Measure.dirac_apply, hjump]

/-- The spike `1_{[1, 1 + 1 / (n + 1))}`. -/
def spike (n : ℕ) : Cadlag ℝ := concat (1 + 1 / ((n : ℝ≥0) + 1)) (unitStep 1) (const 0)

/-- The values of the spike. -/
theorem spike_apply (n : ℕ) (t : ℝ≥0) :
    spike n t = if t < 1 + 1 / ((n : ℝ≥0) + 1) then unitStep 1 t else 0 := by
  simp [spike, concat_apply]

/-- At each time other than `1`, the spikes are eventually `0`. -/
theorem eventually_spike_apply_eq_zero {t : ℝ≥0} (ht : t ≠ 1) :
    ∀ᶠ n in atTop, spike n t = 0 := by
  rcases ht.lt_or_gt with ht | ht
  · exact .of_forall fun n ↦ by simp [spike_apply, unitStep_apply, not_le.2 ht]
  · have hlim : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    filter_upwards [hlim.eventually_lt_const ht] with n hn
    rw [spike_apply, ite_eq_right (not_lt.2 hn.le)]

/-- At times other than `1`, the finite-dimensional laws of the point masses at the spikes converge
to those of the zero path. -/
theorem tendsto_map_eval_spike {J : Finset ℝ≥0} (hJ : ↑J ⊆ ({1}ᶜ : Set ℝ≥0)) :
    Tendsto (fun n ↦ (diracProba (spike n)).map fun x (t : J) ↦ x t) atTop
      (𝓝 ((diracProba (const (0 : ℝ))).map fun x (t : J) ↦ x t)) := by
  simp only [ProbabilityMeasure.map_diracProba (measurable_finsetRestrict_eval J)]
  refine (continuous_diracProba.tendsto _).comp (tendsto_pi_nhds.2 fun t ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_spike_apply_eq_zero (mem_compl_singleton_iff.1 (hJ t.property))]
    with n hn
  rw [hn, Cadlag.const_apply]

/-- The point masses at the spikes do not converge to the point mass at the zero path. -/
theorem not_tendsto_diracProba_spike :
    ¬Tendsto (fun n ↦ diracProba (spike n)) atTop (𝓝 (diracProba (const (0 : ℝ)))) := by
  intro h
  have hpath : Tendsto spike atTop (𝓝 (const 0)) :=
    tendsto_map'_iff.1 ((tendsto_diracProba_iff_tendsto (atTop.map spike)).1 (tendsto_map'_iff.2 h))
  have heval : ContinuousAt (fun x : Cadlag ℝ ↦ x 1) (const 0) :=
    continuousAt_eval_iff.2 ((jumpSize_eq_zero_iff _ _).1 (jumpSize_const _ _))
  have hone (n : ℕ) : spike n 1 = 1 := by simp [spike_apply, unitStep_apply]
  simpa [comp_def, hone] using heval.tendsto.comp hpath

-- By the criterion, the point masses at the spikes are therefore not tight.
example : ¬IsTightMeasureSet (range fun n ↦ (diracProba (spike n) : Measure (Cadlag ℝ))) :=
  fun h ↦ not_tendsto_diracProba_spike <|
    tendsto_of_isTightMeasureSet h (dense_compl_singleton 1) fun _ ↦ tendsto_map_eval_spike

/-- For `t > 0`, the paths `1_{[a, ∞)}` converge to `1_{[t, ∞)}` as `a` tends to `t`. -/
theorem tendsto_unitStep_nhds {t : ℝ≥0} (ht : 0 < t) :
    Tendsto unitStep (𝓝 t) (𝓝 (unitStep t)) := by
  have h (a : ℝ≥0) : finStepPath ![a] ![0, 1] = unitStep a := by
    ext s
    rw [coe_finStepPath_one, unitStep_apply]
    grind
  have hc : Continuous fun a : ℝ≥0 ↦ (![a], ![(0 : ℝ), 1]) := by fun_prop
  simpa only [comp_def, h] using (continuousAt_finStepPath (r := ![t]) (by simpa using ht)
    (injective_of_subsingleton _) ![(0 : ℝ), 1]).tendsto.comp (hc.tendsto t)

/-- For `t > 0`, the paths `1_{[t + 1 / (n + 1), ∞)}` converge to `1_{[t, ∞)}`. -/
theorem tendsto_unitStep {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ unitStep (t + 1 / ((n : ℝ≥0) + 1))) atTop (𝓝 (unitStep t)) := by
  refine (tendsto_unitStep_nhds ht).comp ?_
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))

/-- For `t > 0`, the point masses at `1_{[t + 1 / (n + 1), ∞)}` converge to that at `1_{[t, ∞)}`. -/
theorem tendsto_diracProba_unitStep {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ diracProba (unitStep (t + 1 / ((n : ℝ≥0) + 1)))) atTop
      (𝓝 (diracProba (unitStep t))) :=
  (continuous_diracProba.tendsto _).comp (tendsto_unitStep ht)

-- Evaluation at `t` does not pass to the limit: the limit law has a fixed jump there.
example (t : ℝ≥0) : ¬Tendsto
    (fun n : ℕ ↦ (diracProba (unitStep (t + 1 / ((n : ℝ≥0) + 1)))).map fun x : Cadlag ℝ ↦ x t)
    atTop (𝓝 ((diracProba (unitStep t)).map fun x : Cadlag ℝ ↦ x t)) := by
  simp only [ProbabilityMeasure.map_diracProba (measurable_eval t)]
  have h0 (n : ℕ) : unitStep (t + 1 / ((n : ℝ≥0) + 1)) t = 0 := by
    simp [unitStep_apply]
  have h1 : unitStep t t = 1 := by simp [unitStep_apply]
  simp only [h0, h1, tendsto_const_nhds_iff]
  exact fun h ↦ zero_ne_one (injective_diracProba h)

-- The hypothesis `0 < t` of `tendsto_diracProba_unitStep` is needed: evaluation at `0` is
-- continuous, so `1_{[1 / (n + 1), ∞)}` does not converge to `1_{[0, ∞)}`.
example : ¬Tendsto (fun n : ℕ ↦ diracProba (unitStep (0 + 1 / ((n : ℝ≥0) + 1)))) atTop
    (𝓝 (diracProba (unitStep 0))) := by
  intro h
  have hmap := ((ProbabilityMeasure.continuous_map
    (continuous_eval_zero (E := ℝ))).tendsto _).comp h
  have h0 (n : ℕ) : unitStep (0 + 1 / ((n : ℝ≥0) + 1)) 0 = 0 := by
    simp [unitStep_apply]
  have h1 : unitStep 0 0 = 1 := by simp [unitStep_apply]
  simp only [comp_def, ProbabilityMeasure.map_diracProba (measurable_eval 0), h0, h1,
    tendsto_const_nhds_iff] at hmap
  exact zero_ne_one (injective_diracProba hmap)

end TauCeti.Examples.SkorokhodFiniteDimensional
