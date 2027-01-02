/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Potential
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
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
* `MeasureTheory.ProbabilityMeasure.iSup_logPotential_eq_biSup`: the supremum of `U` over `ℂ` is
  its supremum over `K`.
* `MeasureTheory.FiniteMeasure.mass_mul_logPotential_normalize_le_of_forall_mem_le`: the maximum
  principle for a finite measure, whose potential is its mass times that of its normalization.

## Proof

The potential is lower semicontinuous, so that the bound extends to the closure of `K`, and `K` may
be taken compact. For real `c > M`, the potential is at most `c` on an open neighbourhood of
`K`, hence also on its frontier. On the closed complement, the weak maximum principle applies
because the potential is harmonic there and tends to `-∞` at infinity.

## References

* J. B. Conway, *Functions of One Complex Variable II*, Chapter 19, Lemma 5.9, p. 232, and
  Proposition 5.10, p. 233.
-/

public section

open Bornology Filter InnerProductSpace Set Topology

namespace MeasureTheory.ProbabilityMeasure

variable {μ : ProbabilityMeasure ℂ} {K : Set ℂ}

/-- **The maximum principle for logarithmic potentials**: if a probability measure on `ℂ` is
carried by a bounded set `K` and its logarithmic potential is at most `M` on `K`, then the potential
is at most `M` on `ℂ`. -/
theorem logPotential_le_of_forall_mem_le (hK : IsBounded K) (hμ : (μ : Measure ℂ) Kᶜ = 0)
    {M : EReal} (hM : ∀ z ∈ K, μ.logPotential z ≤ M) (z : ℂ) : μ.logPotential z ≤ M := by
  have hcl : closure K ⊆ {z | μ.logPotential z ≤ M} :=
    closure_minimal hM ((lowerSemicontinuous_logPotential hK hμ).isClosed_preimage M)
  have hcomp := hK.isCompact_closure
  have hnull := measure_mono_null (compl_subset_compl.2 subset_closure) hμ
  by_contra! hz
  obtain ⟨m, hMm, hmz⟩ := EReal.lt_iff_exists_real_btwn.1 hz
  obtain ⟨c, hmc, hcz⟩ := EReal.lt_iff_exists_real_btwn.1 hmz
  have hnear := eventually_logPotential_le_add_nhdsSet hcomp hnull
    (fun w hw ↦ (show μ.logPotential w ≤ M from hcl hw).trans hMm.le)
    (sub_pos.2 (EReal.coe_lt_coe_iff.1 hmc))
  rw [add_sub_cancel] at hnear
  obtain ⟨V, hV, hKV, hbound⟩ := eventually_nhdsSet_iff_exists.1 hnear
  have hzV : z ∈ Vᶜ := fun h ↦ hcz.not_ge (hbound z h)
  have hoff := compl_subset_compl.2 hKV
  have hharm := (harmonicOnNhd_toReal_logPotential hcomp hnull).mono hoff
  rw [logPotential_eq_coe_toReal_of_notMem hcomp hnull (hoff hzV), EReal.coe_lt_coe_iff] at hcz
  refine hcz.not_ge (TauCeti.le_of_laplacian_nonneg_of_eventually_le_add_mul
    (u := fun w ↦ (μ.logPotential w).toReal) (h := fun _ ↦ 0) hV.isClosed_compl
    (fun w hw ↦ (hharm w hw).1.continuousAt.continuousWithinAt) continuousOn_const
    (fun w hw _ ↦ (hharm w (interior_subset hw)).1)
    (fun w hw _ ↦ (hharm w (interior_subset hw)).2.self_of_nhds.ge)
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ by simp) ?_ ?_ hzV)
  · intro w hw
    have hwV := hV.isClosed_compl.frontier_subset hw
    rw [frontier_compl] at hw
    have hclosure : closure V ⊆ {w | μ.logPotential w ≤ c} :=
      closure_minimal hbound ((lowerSemicontinuous_logPotential hK hμ).isClosed_preimage c)
    have hle : μ.logPotential w ≤ c := hclosure hw.1
    rwa [logPotential_eq_coe_toReal_of_notMem hcomp hnull (hoff hwV), EReal.coe_le_coe_iff] at hle
  · intro ε _
    rw [← Metric.cobounded_eq_cocompact]
    simpa using ((tendsto_toReal_logPotential_atBot hK hμ).eventually_le_atBot c).filter_mono
      (inf_le_left (b := 𝓟 Vᶜ))

/-- The supremum of the logarithmic potential of a probability measure on `ℂ` is its supremum over
any bounded set carrying the measure. -/
theorem iSup_logPotential_eq_biSup (hK : IsBounded K) (hμ : (μ : Measure ℂ) Kᶜ = 0) :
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
