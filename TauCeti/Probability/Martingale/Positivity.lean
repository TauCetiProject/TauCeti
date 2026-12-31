/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.LeftLimProcess
import TauCeti.Probability.Martingale.MaximalInequality.Supermartingale
import TauCeti.Probability.Process.MonotoneAE
import TauCeti.Topology.Order.LeftRight

/-!
# Zeros of nonnegative supermartingales

Zero is absorbing for a nonnegative real supermartingale with right-continuous paths, in particular
for a nonnegative martingale. On a horizon `T` this is a statement about the past: almost every path
with `M_T > 0` is bounded away from zero at the times `t ≤ T`, so that its reciprocal is bounded
there. Neither its values nor its left limits vanish before `T`. This is what makes the reciprocal
of a density process, and integrals of its left limits, well defined after a change of measure.

The time set is any linear order with a second countable order topology, for instance `ℕ`, `[0, ∞)`
or a closed interval. The filtration is arbitrary, the paths may jump, and no measurability of
hitting times is used. Right-continuity of the paths cannot be dropped: the process equal to `0` at
one uniformly distributed time and to `1` at all other times is a version of the martingale `1`, but
all its paths vanish somewhere.

## Main results

* `MeasureTheory.Supermartingale.ae_terminal_pos_imp_exists_pos_forall_le`: almost surely, if
  `M_T > 0` then the path is bounded below by a positive constant up to time `T`.
* `MeasureTheory.Supermartingale.ae_forall_pos_imp_exists_pos_forall_le`: the same simultaneously
  for all horizons.
* `MeasureTheory.Supermartingale.ae_forall_eq_zero_of_eq_zero`: a path which vanishes at some time
  vanishes from then on.
* `MeasureTheory.Supermartingale.ae_forall_eq_zero_of_leftLimProcess_eq_zero`: so does a path one of
  whose left limits vanishes.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, Springer, 1999,
  Proposition II.3.4.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Chapter II.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory.Supermartingale

variable {ι Ω : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {ℱ : Filtration ι mΩ} {M : ι → Ω → ℝ} {T : ι}

/-- Let `M` be a real supermartingale with `M_T ≥ 0` almost surely, and `S` a countable set of times
`≤ T`. Almost surely, if `M_T > 0` then the values of the path at the times of `S` are bounded below
by a positive constant, which may depend on the path. No path regularity is needed. -/
theorem ae_terminal_pos_imp_exists_pos_forall_mem_le (hM : Supermartingale M ℱ μ) {S : Set ι}
    (hS : S.Countable) (hST : ∀ s ∈ S, s ≤ T) (hT : 0 ≤ᵐ[μ] M T) :
    ∀ᵐ ω ∂μ, 0 < M T ω → ∃ c > 0, ∀ s ∈ S, c ≤ M s ω := by
  -- `H` is the event that the path comes arbitrarily close to zero on `S`.
  let A : ℕ → Set Ω := fun n ↦ {ω | ∃ s ∈ S, M s ω ≤ 1 / ((n : ℝ) + 1)}
  let H : Set Ω := ⋂ n, A n
  have hH : MeasurableSet H := by
    refine .iInter fun n ↦ ?_
    simp only [A, ← exists_prop, ofPred_exists]
    exact .biUnion hS fun s _ ↦
      measurableSet_le ((hM.stronglyMeasurable s).mono (ℱ.le s)).measurable measurable_const
  have hle (n : ℕ) :
      ∫⁻ ω in H, ENNReal.ofReal (M T ω) ∂μ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ univ :=
    calc ∫⁻ ω in H, ENNReal.ofReal (M T ω) ∂μ
        ≤ ∫⁻ ω in A n, ENNReal.ofReal (M T ω) ∂μ := lintegral_mono_set (iInter_subset A n)
      _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ (A n) :=
          hM.setLIntegral_ofReal_exists_mem_le_le hS hST hT _
      _ ≤ _ := by gcongr; exact subset_univ _
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ univ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
      (Or.inr (measure_ne_top μ univ))
  have hzero : ∫⁻ ω in H, ENNReal.ofReal (M T ω) ∂μ = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) zero_le
  have hTm : Measurable fun ω ↦ ENNReal.ofReal (M T ω) :=
    ((hM.stronglyMeasurable T).mono (ℱ.le T)).measurable.ennreal_ofReal
  filter_upwards [(setLIntegral_eq_zero_iff hH hTm).1 hzero] with ω hω hpos
  obtain ⟨n, hn⟩ : ∃ n, ω ∉ A n := by
    by_contra! h
    exact hpos.not_ge (ENNReal.ofReal_eq_zero.1 (hω (mem_iInter.2 h)))
  exact ⟨1 / ((n : ℝ) + 1), by positivity, fun s hs ↦ (not_le.1 fun h ↦ hn ⟨s, hs, h⟩).le⟩

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- **Zeros of nonnegative supermartingales.** Let `M` be a real supermartingale with `M_T ≥ 0`
almost surely, whose paths are almost surely right-continuous before `T`. Almost surely, if
`M_T > 0` then the path is bounded below, up to time `T`, by a positive constant which may depend on
the path. -/
theorem ae_terminal_pos_imp_exists_pos_forall_le (hM : Supermartingale M ℱ μ)
    (hc : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (M · ω) (Ioi t) t) (hT : 0 ≤ᵐ[μ] M T) :
    ∀ᵐ ω ∂μ, 0 < M T ω → ∃ c > 0, ∀ t ≤ T, c ≤ M t ω := by
  obtain ⟨D, hDc, hD, hiso⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  filter_upwards [hc, hM.ae_terminal_pos_imp_exists_pos_forall_mem_le
    (hDc.mono inter_subset_left) (fun s (hs : s ∈ D ∩ Iic T) ↦ hs.2) hT] with ω hcω hω hpos
  obtain ⟨c, hc0, hcD⟩ := hω hpos
  refine ⟨min c (M T ω), lt_min hc0 hpos, fun t ht ↦ ?_⟩
  obtain rfl | htT := ht.eq_or_lt
  · exact min_le_right _ _
  · by_contra! h
    obtain ⟨s, hsD, hs, hsc⟩ := hD.exists_mem_Ico_apply_mem (hiso t) htT (hcω t htT)
      (Iio_mem_nhds (h.trans_le (min_le_left _ _)))
    exact (hcD s ⟨hsD, hs.2.le⟩).not_gt hsc

/-- Let `M` be a real supermartingale with `M_T ≥ 0` almost surely, whose paths are almost surely
right-continuous before `T`. Almost surely, if `M_T > 0` then the path is positive at every time
`t ≤ T`. -/
theorem ae_terminal_pos_imp_forall_pos (hM : Supermartingale M ℱ μ)
    (hc : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (M · ω) (Ioi t) t) (hT : 0 ≤ᵐ[μ] M T) :
    ∀ᵐ ω ∂μ, 0 < M T ω → ∀ t ≤ T, 0 < M t ω :=
  (hM.ae_terminal_pos_imp_exists_pos_forall_le hc hT).mono fun _ h hpos t ht ↦
    let ⟨_, hc0, hcM⟩ := h hpos
    hc0.trans_le (hcM t ht)

/-- A real supermartingale with positive terminal value, whose paths are almost surely
right-continuous before `T`, is almost surely bounded below up to time `T` by a positive constant
which may depend on the path. -/
theorem ae_exists_pos_forall_le_of_terminal_pos (hM : Supermartingale M ℱ μ)
    (hc : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (M · ω) (Ioi t) t) (hT : ∀ᵐ ω ∂μ, 0 < M T ω) :
    ∀ᵐ ω ∂μ, ∃ c > 0, ∀ t ≤ T, c ≤ M t ω :=
  hT.mp (hM.ae_terminal_pos_imp_exists_pos_forall_le hc (hT.mono fun _ h ↦ h.le))

/-- A real supermartingale with positive terminal value, whose paths are almost surely
right-continuous before `T`, is almost surely positive at all times `t ≤ T` simultaneously. -/
theorem ae_forall_pos_of_terminal_pos (hM : Supermartingale M ℱ μ)
    (hc : ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (M · ω) (Ioi t) t) (hT : ∀ᵐ ω ∂μ, 0 < M T ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < M t ω :=
  hT.mp (hM.ae_terminal_pos_imp_forall_pos hc (hT.mono fun _ h ↦ h.le))

/-- Almost every path of a nonnegative supermartingale with right-continuous paths is bounded away
from zero up to each time at which it is positive. The exceptional null set does not depend on the
time. -/
theorem ae_forall_pos_imp_exists_pos_forall_le (hM : Supermartingale M ℱ μ)
    (hc : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hpos : ∀ t, 0 ≤ᵐ[μ] M t) :
    ∀ᵐ ω ∂μ, ∀ t, 0 < M t ω → ∃ c > 0, ∀ s ≤ t, c ≤ M s ω := by
  obtain ⟨D, hDc, hD, hiso⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  filter_upwards [hc, (ae_ball_iff hDc).2 fun u _ ↦ hM.ae_terminal_pos_imp_exists_pos_forall_le
    (hc.mono fun ω hω t _ ↦ hω t) (hpos u)] with ω hcω hω t ht
  -- By right-continuity the path is still positive at some time `u ≥ t` of `D`.
  obtain ⟨u, huD, hu, hMu⟩ := hD.exists_mem_Ici_apply_mem (hiso t) (hcω t) (Ioi_mem_nhds ht)
  obtain ⟨c, hc0, hcM⟩ := hω u huD hMu
  exact ⟨c, hc0, fun s hs ↦ hcM s (hs.trans hu)⟩

/-- **Zero is absorbing** for a nonnegative supermartingale with right-continuous paths: almost
every path which vanishes at a time vanishes at all later times. -/
theorem ae_forall_eq_zero_of_eq_zero (hM : Supermartingale M ℱ μ)
    (hc : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hpos : ∀ t, 0 ≤ᵐ[μ] M t) :
    ∀ᵐ ω ∂μ, ∀ s, M s ω = 0 → ∀ t, s ≤ t → M t ω = 0 := by
  filter_upwards [hM.ae_forall_pos_imp_exists_pos_forall_le hc hpos,
    TauCeti.Probability.ae_forall_mem_of_isClosed_of_isRightContinuous isClosed_Ici hpos hc]
    with ω hω hnonneg s hs t hst
  refine ((hnonneg t).eq_or_lt.resolve_right fun ht ↦ ?_).symm
  obtain ⟨c, hc0, hcM⟩ := hω t ht
  exact (hc0.trans_le (hcM s hst)).ne' hs

/-- If a left limit of a path of a nonnegative càdlàg supermartingale vanishes, then almost surely
the path vanishes from that time on. The left limits are those of `MeasureTheory.leftLimProcess`: at
a time `s` which covers a time `r` it is the value at `r`, and at the least time it is the value
there. -/
theorem ae_forall_eq_zero_of_leftLimProcess_eq_zero (hM : Supermartingale M ℱ μ)
    (hc : ∀ᵐ ω ∂μ, IsCadlag (M · ω)) (hpos : ∀ t, 0 ≤ᵐ[μ] M t) :
    ∀ᵐ ω ∂μ, ∀ s, leftLimProcess M s ω = 0 → ∀ t, s ≤ t → M t ω = 0 := by
  have hrc : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω) := hc.mono fun _ h ↦ h.isRightContinuous
  filter_upwards [hc, hM.ae_forall_pos_imp_exists_pos_forall_le hrc hpos,
    TauCeti.Probability.ae_forall_mem_of_isClosed_of_isRightContinuous isClosed_Ici hpos hrc]
    with ω hcω hω hnonneg s hs t hst
  refine ((hnonneg t).eq_or_lt.resolve_right fun ht ↦ ?_).symm
  obtain ⟨c, hc0, hcM⟩ := hω t ht
  have hle : c ≤ leftLimProcess M s ω := by
    by_cases hmin : IsMin s
    · simpa only [leftLimProcess_of_isMin hmin] using hcM s hst
    · exact leftLimProcess_mem_of_isClosed isClosed_Ici hmin (hcω.tendsto_nhdsLT s)
        fun r hr ↦ hcM r (hr.le.trans hst)
  exact (hc0.trans_le hle).ne' hs

end MeasureTheory.Supermartingale
