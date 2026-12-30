/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Potential
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Boundary
import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Exterior

/-!
# The maximum principle for logarithmic potentials

Let `μ` be a probability measure on `ℂ` carried by a bounded set `K`. If its logarithmic potential
`U(z) = ∫ log (1 / |z - w|) dμ(w)` is at most `M` on `K`, then it is at most `M` on `ℂ`.
The same holds for a finite measure if `K` is nonempty.

## Main results

* `MeasureTheory.ProbabilityMeasure.logPotential_le_of_forall_mem_le`: the maximum principle, for
  `M` in the extended reals.
* `MeasureTheory.ProbabilityMeasure.iSup_logPotential_eq_iSup_mem`: the supremum of `U` over `ℂ` is
  its supremum over `K`.
* `MeasureTheory.FiniteMeasure.mass_mul_logPotential_normalize_le_of_forall_mem_le`: the maximum
  principle for a finite measure, whose potential is its mass times that of its normalization.

## Proof

The potential is lower semicontinuous, so that the bound extends to the closure of `K`, and `K` may
be taken compact. For real `c > M` the set `{z | c ≤ U(z)}` is closed and does not meet `K`, because
`U < c` on a neighbourhood of `K`, and it is bounded, because `U(z) → -∞` as `z → ∞`. Since `U` is
harmonic off `K`, its maximum over this compact set, if the set is nonempty, is attained on the
frontier, where `U = c`.

## References

* J. B. Conway, *Functions of One Complex Variable II*, Chapter 19, Lemma 5.9, p. 232, and
  Proposition 5.10, p. 233.
-/

public section

open Bornology Filter InnerProductSpace Set Topology

namespace MeasureTheory.ProbabilityMeasure

variable {μ : ProbabilityMeasure ℂ} {K : Set ℂ}

/-- Off a compact carrier the potential is finite. -/
private theorem logPotential_eq_coe_toReal (hK : IsCompact K) (hμ : (μ : Measure ℂ) Kᶜ = 0) {z : ℂ}
    (hz : z ∉ K) : μ.logPotential z = (μ.logPotential z).toReal := by
  simp [logPotential_eq_neg_measure_logarithmicPotential_of_notMem hK hμ hz]

/-- The potential tends to `-∞` at infinity. -/
private theorem tendsto_toReal_logPotential_atBot (hK : IsBounded K)
    (hμ : (μ : Measure ℂ) Kᶜ = 0) :
    Tendsto (fun z ↦ (μ.logPotential z).toReal) (cobounded ℂ) atBot := by
  have h := (tendsto_toReal_logPotential_add_log_norm hK hμ).add_atBot
    (tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop))
  simpa using h

/-- If `U ≤ M` on `K` and `M < c`, then `{z | c ≤ U z}` is a compact subset of the complement of
`K`. -/
private theorem isCompact_setOf_le_logPotential (hK : IsCompact K) (hμ : (μ : Measure ℂ) Kᶜ = 0)
    {M c : ℝ} (hM : ∀ z ∈ K, μ.logPotential z ≤ M) (hc : M < c) :
    IsCompact {z | (c : EReal) ≤ μ.logPotential z} ∧
      {z | (c : EReal) ≤ μ.logPotential z} ⊆ Kᶜ := by
  have hnear : ∀ᶠ z in 𝓝ˢ K, μ.logPotential z < c := by
    filter_upwards [eventually_logPotential_le_add_nhdsSet hK hμ hM (half_pos (sub_pos.2 hc))]
      with z hz
    exact hz.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  have hreal {z : ℂ} (hz : z ∉ K) := logPotential_eq_coe_toReal hK hμ hz
  refine ⟨Metric.isCompact_of_isClosed_isBounded ?_ ?_,
    fun z hz hzK ↦ hz.not_gt (hnear.self_of_nhdsSet z hzK)⟩
  · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz ↦ ?_)
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hz
    by_cases hzK : z ∈ K
    · filter_upwards [eventually_nhdsSet_iff_forall.1 hnear z hzK] with w hw using hw.not_ge
    · rw [hreal hzK, EReal.coe_lt_coe_iff] at hz
      filter_upwards [((harmonicOnNhd_toReal_logPotential hK hμ) z hzK).1.continuousAt
        |>.eventually_lt_const hz, hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw hwK
      rw [mem_compl_iff, mem_ofPred_eq, hreal hwK, EReal.coe_le_coe_iff]
      exact hw.not_ge
  · rw [← isCobounded_compl_iff, isCobounded_def]
    filter_upwards [(tendsto_toReal_logPotential_atBot hK.isBounded hμ).eventually_lt_atBot c,
      isCobounded_def.1 (isCobounded_compl_iff.2 hK.isBounded)] with w hw hwK
    rw [mem_compl_iff, mem_ofPred_eq, hreal hwK, EReal.coe_le_coe_iff]
    exact hw.not_ge

/-- The maximum principle for a compact carrier. -/
private theorem logPotential_le_of_isCompact (hK : IsCompact K) (hμ : (μ : Measure ℂ) Kᶜ = 0)
    {M : EReal} (hM : ∀ z ∈ K, μ.logPotential z ≤ M) (z : ℂ) : μ.logPotential z ≤ M := by
  by_contra! hz
  obtain ⟨m, hMm, hmz⟩ := EReal.lt_iff_exists_real_btwn.1 hz
  obtain ⟨c, hmc, hcz⟩ := EReal.lt_iff_exists_real_btwn.1 hmz
  let A := {z | (c : EReal) ≤ μ.logPotential z}
  obtain ⟨hA, hAK⟩ : IsCompact A ∧ A ⊆ Kᶜ := isCompact_setOf_le_logPotential hK hμ
    (fun w hw ↦ (hM w hw).trans hMm.le) (EReal.coe_lt_coe_iff.1 hmc)
  have hharm := harmonicOnNhd_toReal_logPotential hK hμ
  -- The maximum over `A` is attained at a point `x` of the frontier, where the potential is `c`.
  obtain ⟨x, hx, hmax⟩ := TauCeti.exists_mem_frontier_isMaxOn_of_harmonicOnNhd hA ⟨z, hcz.le⟩
    (fun w hw ↦ (hharm w (hAK hw)).1.continuousAt.continuousWithinAt)
    (hharm.mono (interior_subset.trans hAK))
  have hxA : x ∈ A := hA.isClosed.frontier_subset hx
  have hxc : (μ.logPotential x).toReal ≤ c := by
    by_contra! h
    refine hx.2 (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [(hharm x (hAK hxA)).1.continuousAt.eventually_const_lt h,
      hK.isClosed.isOpen_compl.mem_nhds (hAK hxA)] with w hw hwK
    rw [mem_ofPred_eq, logPotential_eq_coe_toReal hK hμ hwK]
    exact EReal.coe_le_coe_iff.2 hw.le
  have hzA : z ∈ A := hcz.le
  rw [logPotential_eq_coe_toReal hK hμ (hAK hzA), EReal.coe_lt_coe_iff] at hcz
  exact hcz.not_ge ((hmax hzA).trans hxc)

/-- **The maximum principle for logarithmic potentials**: if a probability measure on `ℂ` is
carried by a bounded set `K` and its logarithmic potential is at most `M` on `K`, then the potential
is at most `M` on `ℂ`. -/
theorem logPotential_le_of_forall_mem_le (hK : IsBounded K) (hμ : (μ : Measure ℂ) Kᶜ = 0)
    {M : EReal} (hM : ∀ z ∈ K, μ.logPotential z ≤ M) (z : ℂ) : μ.logPotential z ≤ M := by
  have hcl : closure K ⊆ {z | μ.logPotential z ≤ M} :=
    closure_minimal hM ((lowerSemicontinuous_logPotential hK hμ).isClosed_preimage M)
  exact logPotential_le_of_isCompact hK.isCompact_closure
    (measure_mono_null (compl_subset_compl.2 subset_closure) hμ) hcl z

/-- The supremum of the logarithmic potential of a probability measure on `ℂ` is its supremum over
any bounded set carrying the measure. -/
theorem iSup_logPotential_eq_iSup_mem (hK : IsBounded K) (hμ : (μ : Measure ℂ) Kᶜ = 0) :
    ⨆ z, μ.logPotential z = ⨆ z ∈ K, μ.logPotential z :=
  le_antisymm (iSup_le (logPotential_le_of_forall_mem_le hK hμ fun z hz ↦
    le_iSup₂ (f := fun z _ ↦ μ.logPotential z) z hz)) (iSup₂_le_iSup _ _)

end MeasureTheory.ProbabilityMeasure

/-- **The maximum principle for the logarithmic potential of a finite measure** `μ` on `ℂ`, written
as `μ(ℂ) * U`, where `U` is the potential of the normalized measure: if `μ` is carried by a nonempty
bounded set `K` and its potential is at most `M` on `K`, then it is at most `M` on `ℂ`. -/
theorem MeasureTheory.FiniteMeasure.mass_mul_logPotential_normalize_le_of_forall_mem_le
    {μ : FiniteMeasure ℂ} {K : Set ℂ} (hK : IsBounded K) (hKne : K.Nonempty)
    (hμ : (μ : Measure ℂ) Kᶜ = 0) {M : EReal}
    (hM : ∀ z ∈ K, ((μ.mass : ℝ) : EReal) * μ.normalize.logPotential z ≤ M) (z : ℂ) :
    ((μ.mass : ℝ) : EReal) * μ.normalize.logPotential z ≤ M := by
  obtain rfl | h0 := eq_or_ne μ 0
  · obtain ⟨w, hw⟩ := hKne
    simpa using hM w hw
  have hpos : (0 : EReal) < ((μ.mass : ℝ) : EReal) := by
    exact_mod_cast pos_iff_ne_zero.2 (μ.mass_ne_zero_iff.2 h0)
  have hle (w : ℂ) : ((μ.mass : ℝ) : EReal) * μ.normalize.logPotential w ≤ M ↔
      μ.normalize.logPotential w ≤ M / ((μ.mass : ℝ) : EReal) := by
    rw [EReal.le_div_iff_mul_le hpos (EReal.coe_ne_top _), mul_comm]
  refine (hle z).2 (μ.normalize.logPotential_le_of_forall_mem_le hK ?_
    (fun w hw ↦ (hle w).1 (hM w hw)) z)
  simp [μ.toMeasure_normalize_eq_of_ne_zero h0, hμ]
