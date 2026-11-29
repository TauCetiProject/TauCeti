/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Morrey
public import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Equicontinuity from bounded planar weak derivatives

The local Morrey inequality gives the continuous representatives of a family of Sobolev maps
a common local modulus when their weak derivatives are bounded in `Lᵖ`, for `p > 2`.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- **Uniform local Morrey estimate.** Continuous maps on a planar open set with a common
`Lᵖ` bound on their weak derivatives are equicontinuous for `p > 2`. -/
theorem equicontinuousOn_of_hasWeakFDerivOn_eLpNorm_le
    {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Opens ℂ} {p : ℝ≥0∞} (hp : 2 < p) {u : ι → ℂ → F} {D : ι → ℂ → ℂ →L[ℝ] F}
    (hc : ∀ i, ContinuousOn (u i) Ω) (hD : ∀ i, HasWeakFDerivOn volume Ω (u i) (D i))
    {B : ℝ≥0}
    (hB : ∀ i, eLpNorm (D i) p (volume.restrict Ω) ≤ B) : EquicontinuousOn u Ω := by
  have hu (i : ι) : MemWkpLoc p Ω 1 (u i) := by
    have hi : MemLp (D i) p (volume.restrict Ω) := (hB i).trans_lt ENNReal.coe_lt_top
    refine memWkpLoc_succ_iff_of_isOpen.2 ⟨(hc i).memLpLoc, D i, hD i, memWkpLoc_zero_iff.2 ?_⟩
    exact memLpLoc_iff.2 fun Q hQ _ ↦ hi.mono_measure (Measure.restrict_mono hQ le_rfl)
  obtain ⟨C, hC, hMorrey⟩ := MemWkpLoc.exists_dist_preciseRepresentative_le (F := F) hp
  let a : ℝ := ((1 - 2 / p : ℝ≥0∞).toNNReal : ℝ)
  have hp' : 2 / p < 1 := by
    by_cases hpfin : p = ⊤
    · simp [hpfin]
    · exact (ENNReal.div_lt_iff (.inl (zero_lt_two.trans hp).ne') (.inl hpfin)).2
        (by simpa using hp)
  have ha : 0 < a := NNReal.coe_pos.mpr (ENNReal.toNNReal_pos (tsub_pos_of_lt hp').ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))
  have hrep (i : ι) : EqOn (preciseRepresentative volume (u i)) (u i) Ω :=
    eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
      ((hu i).memLpLoc.locallyIntegrableOn (one_le_two.trans hp.le) Ω.isOpen.isLocallyClosed)
      EventuallyEq.rfl (hc i)
  intro x hx
  obtain ⟨r, hr, hrΩ⟩ := Metric.mem_nhds_iff.1 (Ω.isOpen.mem_nhds hx)
  apply EquicontinuousAt.equicontinuousWithinAt
  refine Metric.equicontinuousAt_iff_right.2 fun ε hε ↦ ?_
  have hm : ContinuousAt (fun z : ℂ ↦ C * (B : ℝ) * dist x z ^ a) x :=
    continuousAt_const.mul
      ((continuous_const.dist continuous_id).continuousAt.rpow_const (Or.inr ha.le))
  have hsmall : ∀ᶠ z in 𝓝 x, C * (B : ℝ) * dist x z ^ a < ε :=
    hm.eventually_lt continuousAt_const (by simpa only [dist_self, Real.zero_rpow ha.ne',
      mul_zero] using hε)
  filter_upwards [Metric.ball_mem_nhds x (half_pos hr), hsmall] with z hz hzε i
  have hQ : closedBall x (2 * dist x z) ⊆ Ω := by
    have hz' : dist x z < r / 2 := dist_comm z x ▸ Metric.mem_ball.1 hz
    exact (closedBall_subset_ball (by linarith)).trans hrΩ
  have hzΩ : z ∈ (Ω : Set ℂ) := hrΩ (ball_subset_ball (half_le_self hr.le) hz)
  have hLp : eLpNorm (D i) p (volume.restrict (ball x (2 * dist x z))) ≤ (B : ℝ≥0∞) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_closedBall.trans hQ) le_rfl)).trans
      (hB i)
  have h := hMorrey (hu i) (hD i) hQ
  rw [hrep i hx, hrep i hzΩ] at h
  refine h.trans_lt (lt_of_le_of_lt ?_ hzε)
  gcongr
  exact ENNReal.toReal_mono ENNReal.coe_ne_top hLp

end TauCeti
