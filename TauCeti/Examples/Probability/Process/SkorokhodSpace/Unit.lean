/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Restriction
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Checks: càdlàg paths on the unit interval and restrictions

These examples check the statements of `TauCeti.Probability.Process.SkorokhodSpace.Unit.Basic` and
`TauCeti.Probability.Process.SkorokhodSpace.Unit.Restriction` on explicit paths:

* rescaled restrictions of constant paths are constant, the restriction of `t ↦ t` to `[0, 2]` is
  `s ↦ 2 s`, and constant paths are at the distance of their values;
* restriction to `[0, 1]` is not continuous at a path that jumps at `1`: the paths `1_{[0, a)}`
  converge to `1_{[0, 1)}` on the half-line as `a → 1`, but for `a < 1` their restrictions to
  `[0, 1]` are at distance `1` from that of `1_{[0, 1)}`;
* the same restrictions show that the continuous injection `extendUnit` is not an embedding.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §16, p. 167.
-/

open Filter Set TauCeti.Cadlag Topology
open scoped ENNReal NNReal unitInterval

public noncomputable section

namespace TauCeti.Examples.SkorokhodUnit

/-- Restrictions of constant paths are constant. -/
example (t : ℝ≥0) (e : ℝ) : restrictUnit t (const e) = .const e := by simp

/-- The path `t ↦ t`, restricted to `[0, 2]` and rescaled, is `s ↦ 2 s`. -/
example (s : I) :
    restrictUnit 2 (⟨fun t : ℝ≥0 ↦ (t : ℝ), NNReal.continuous_coe.isCadlag⟩ : Cadlag ℝ) s =
      2 * (s : ℝ) := by
  simp

/-- Constant paths of the unit interval are at the distance of their values. -/
example (a b : ℝ) : dist (CadlagUnit.const a) (CadlagUnit.const b) = dist a b := by simp

/-- The path `1_{[0, a)}`, which is `1` before `a` and `0` from `a` on. -/
def cutoff (a : ℝ≥0) : Cadlag ℝ := ⟨_, isCadlag_ite_le a 0 1⟩

/-- The values of `1_{[0, a)}`. -/
theorem cutoff_apply (a t : ℝ≥0) : cutoff a t = if a ≤ t then 0 else 1 := by rfl

/-- On the half-line, `1_{[0, a)}` tends to `1_{[0, 1)}` as `a` tends to `1`. -/
theorem tendsto_cutoff : Tendsto cutoff (𝓝 1) (𝓝 (cutoff 1)) := by
  -- The clock is the dilation of ratio `a`, replaced by `1` at the irrelevant value `a = 0`.
  let r (a : ℝ≥0) : ℝ≥0 ≃o ℝ≥0 :=
    if h : 0 < a then OrderIso.mulLeft₀ a h else OrderIso.refl ℝ≥0
  have hr : ∀ᶠ a : ℝ≥0 in 𝓝 1, 0 < a ∧ ∀ t, r a t = a * t := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one (α := ℝ≥0))] with a ha
    exact ⟨ha, fun t ↦ by simp [r, mem_Ioi.1 ha]⟩
  refine tendsto_of_tendsto_orderIso (r := r) (fun t ↦ ?_) fun T ↦ ?_
  · have h : Tendsto (fun a : ℝ≥0 ↦ a * t) (𝓝 1) (𝓝 t) := by
      simpa using (continuous_mul_const t).tendsto (1 : ℝ≥0)
    exact h.congr' (hr.mono fun a ha ↦ (ha.2 t).symm)
  · refine tendsto_const_nhds.congr' (hr.mono fun a ⟨ha, hra⟩ ↦ ?_)
    have (t : ℝ≥0) : cutoff a (r a t) = cutoff 1 t := by
      simp [cutoff_apply, hra, le_mul_iff_one_le_right ha]
    simp [this]

/-- For `a < 1`, the restrictions of `1_{[0, a)}` and `1_{[0, 1)}` to the unit interval are at
distance `1`: a time change of `[0, 1]` sends some time before `1` to `a`. -/
theorem dist_restrictUnit_cutoff {a : ℝ≥0} (ha : a < 1) :
    dist (restrictUnit 1 (cutoff 1)) (restrictUnit 1 (cutoff a)) = 1 := by
  suffices h : edist (restrictUnit 1 (cutoff 1)) (restrictUnit 1 (cutoff a)) = 1 by
    rw [dist_edist, h, ENNReal.toReal_one]
  refine le_antisymm (CadlagUnit.edist_le_of_forall_edist_le fun s ↦ ?_)
    (le_of_not_gt fun h ↦ ?_)
  · simp only [restrictUnit_apply, cutoff_apply]
    split_ifs <;> simp [edist_dist]
  · obtain ⟨r, -, hr⟩ := CadlagUnit.exists_orderIso_of_edist_lt h
    obtain ⟨u, rfl⟩ := unitInterval.mem_range_toNNReal.2 ha.le
    rw [← unitInterval.toNNReal_one, unitInterval.strictMono_toNNReal.lt_iff_lt] at ha
    have hu : ¬1 ≤ unitInterval.toNNReal (r.symm u) := by
      have h1 : r.symm 1 = 1 := r.symm.map_top
      have : r.symm u < 1 := h1 ▸ r.symm.strictMono ha
      rwa [not_le, ← unitInterval.toNNReal_one, unitInterval.strictMono_toNNReal.lt_iff_lt]
    have := hr (r.symm u)
    simp [cutoff_apply, hu, edist_dist] at this

/-- The restrictions of `1_{[0, a)}` to `[0, 1]` do not tend to that of `1_{[0, 1)}` as
`a ↑ 1`. -/
theorem not_tendsto_restrictUnit_cutoff :
    ¬Tendsto (fun a ↦ restrictUnit 1 (cutoff a)) (𝓝[<] 1) (𝓝 (restrictUnit 1 (cutoff 1))) := by
  intro h
  have h0 := tendsto_iff_dist_tendsto_zero.1 h
  have h1 : Tendsto (fun a ↦ dist (restrictUnit 1 (cutoff a)) (restrictUnit 1 (cutoff 1)))
      (𝓝[<] 1) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [dist_comm, dist_restrictUnit_cutoff ha]
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

/-- Restriction to `[0, 1]` is not continuous at `1_{[0, 1)}`, which jumps at `1`. -/
example : ¬ContinuousAt (restrictUnit 1) (cutoff 1) := fun h ↦
  not_tendsto_restrictUnit_cutoff (h.tendsto.comp (tendsto_cutoff.mono_left nhdsWithin_le_nhds))

/-- The extension from the unit interval to the half-line is not an embedding. -/
example : ¬IsEmbedding (extendUnit (E := ℝ)) := fun h ↦ by
  refine not_tendsto_restrictUnit_cutoff (h.tendsto_nhds_iff.2 ?_)
  -- For `a ≤ 1`, the path `1_{[0, a)}` is already stopped at `1`.
  have hstop {a : ℝ≥0} (ha : a ≤ 1) : extendUnit (restrictUnit 1 (cutoff a)) = cutoff a := by
    ext t
    simp [cutoff_apply, ha]
  rw [hstop le_rfl]
  refine (tendsto_cutoff.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (hstop (le_of_lt ha)).symm

end TauCeti.Examples.SkorokhodUnit
