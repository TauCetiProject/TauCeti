/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import TauCeti.Probability.Process.Poisson.Filtered
public import TauCeti.Probability.Process.Predictable.Announcing
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.Process.Poisson.JumpTimes
import TauCeti.Probability.Process.Poisson.Martingale
import TauCeti.Probability.Process.Stopping

/-!
# The arrival times of a Poisson process cannot be announced

The arrival times of a Poisson process of positive rate come as a surprise: no sequence of strictly
smaller stopping times converges to one of them. This holds for every filtration relative to which
the process is a Poisson process, and it does not follow from the laws of the arrival times alone.

The proof uses the compensated martingale. If stopping times `σ n` below one deterministic time
increase to `τ`, then the mean number of jumps between `σ n` and `τ` is the rate times the mean of
`τ - σ n`, and this tends to zero. As the number of jumps is an integer, almost surely there is no
jump between `σ n` and `τ` for some `n`.

The process is a family `M : ℝ≥0 → Ω → ℕ` with almost surely right-continuous paths. Nothing is
assumed about the filtration besides the Poisson property.

## Main results

* `TauCeti.Probability.IsFilteredPoissonProcess.ae_exists_stoppedValue_eq_iSup`: for a sequence of
  stopping times, almost surely, if their supremum is finite, then the process has the same value at
  the supremum as at one of them.
* `TauCeti.Probability.IsFilteredPoissonProcess.ae_continuousAt_iSup`: almost surely, the process
  does not jump at a finite time which is the unattained supremum of a given sequence of stopping
  times.
* `TauCeti.Probability.IsFilteredPoissonProcess.ae_iSup_lt_hittingAfter_Ici`: almost surely, if
  given stopping times are all smaller than a finite arrival time, then so is their supremum.
* `TauCeti.Probability.IsFilteredPoissonProcess.not_ae_tendsto_and_lt_hittingAfter_Ici`,
  `TauCeti.Probability.IsFilteredPoissonProcess.not_hasAnnouncingSequence_hittingAfter_Ici`: for a
  positive rate an arrival time has no announcing sequence, not even an almost sure one.

## References

* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer,
  2005, Chapter I, §3 and Chapter III, §2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti.Probability.IsFilteredPoissonProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {α k : ℝ≥0}
  {M : ℝ≥0 → Ω → ℕ} {P : Measure Ω}

/-- Let `σ n` be stopping times below one deterministic time. For a Poisson process with almost
surely right-continuous paths, almost surely some `σ n` gives the same value of the process as the
supremum of the `σ n`. This is the bounded case of `ae_exists_stoppedValue_eq_iSup`. -/
private theorem ae_exists_stoppedValue_eq_iSup_of_le
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) {σ : ℕ → Ω → WithTop ℝ≥0}
    (hσ : ∀ n, IsStoppingTime ℱ (σ n)) (hb : ∀ n ω, σ n ω ≤ k) :
    ∀ᵐ ω ∂P, ∃ n, stoppedValue M (σ n) ω = stoppedValue M (fun ω ↦ ⨆ n, σ n ω) ω := by
  have := h.isProbabilityMeasure
  have hrc' : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (M t ω : ℝ) := hrc.mono fun _ hω ↦
    hω.continuous_comp continuous_of_discreteTopology
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ (M t ω : ℝ)
  let τ (ω : Ω) : WithTop ℝ≥0 := ⨆ n, σ n ω
  let ρ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := partialSups (σ · ω) n
  have hτ : IsStoppingTime ℱ τ := .iSup hσ
  have hρ (n) : IsStoppingTime ℱ (ρ n) := by
    simp only [ρ, partialSups_eq_ciSup_Iic]
    exact .iSup fun i : Iic n ↦ hσ i
  have hτk (ω) : τ ω ≤ k := iSup_le (hb · ω)
  have hNτ := h.integrable_stoppedValue hrc' hτ (.of_forall hτk)
  have hle (n ω) : ρ n ω ≤ τ ω := partialSups_le _ _ _ fun i _ ↦ le_iSup (σ · ω) i
  have hρk (n ω) : ρ n ω ≤ k := (hle n ω).trans (hτk ω)
  have hNρ (n) := h.integrable_stoppedValue hrc' (hρ n) (.of_forall (hρk n))
  have hlim (ω) : Tendsto (ρ · ω) atTop (𝓝 (τ ω)) := by
    simpa only [iSup_partialSups_eq] using tendsto_atTop_iSup (partialSups (σ · ω)).monotone
  -- The mean of the increment is `α` times the mean of `τ - ρ n`, which tends to zero.
  have hmean : Tendsto (fun n ↦ ∫ ω, (stoppedValue N τ - stoppedValue N (ρ n)) ω ∂P) atTop
      (𝓝 0) := by
    have := (tendsto_integral_untopA_of_le (P := P) (fun n ↦ (hρ n).measurable'.aemeasurable)
      (fun n ↦ .of_forall (hρk n)) (.of_forall hlim)).const_sub (∫ ω, ((τ ω).untopA : ℝ) ∂P)
    rw [sub_self] at this
    refine (mul_zero (α : ℝ) ▸ this.const_mul (α : ℝ)).congr fun n ↦ ?_
    rw [integral_sub' hNτ (hNρ n), h.integral_stoppedValue hrc' hτ (.of_forall hτk),
      h.integral_stoppedValue hrc' (hρ n) (.of_forall (hρk n)), mul_sub]
  have hD : ∀ᵐ ω ∂P, ∀ n, stoppedValue M (ρ n) ω ≤ stoppedValue M τ ω := by
    filter_upwards [h.ae_monotone_of_isRightContinuous hrc] with ω hω n
    exact hω (WithTop.untopA_mono (ne_top_of_le_ne_top WithTop.coe_ne_top (hτk ω)) (hle n ω))
  -- Hence almost surely the increment is smaller than `1` for some `n`.
  have hlt := ae_frequently_lt_of_frequently_integral_lt (.of_forall fun n ↦ hNτ.sub (hNρ n))
    (.of_forall fun n ↦ hD.mono fun ω hω ↦ sub_nonneg.2 (Nat.cast_le.2 (hω n)))
    (fun _ hδ ↦ (hmean.eventually_lt_const hδ).frequently) one_pos
  filter_upwards [hD, hlt] with ω hω hωlt
  obtain ⟨n, hn⟩ := hωlt.exists
  -- As the increment is a natural number, it is zero.
  have hn' : ((stoppedValue M τ ω : ℕ) : ℝ) < (stoppedValue M (ρ n) ω : ℕ) + 1 :=
    sub_lt_iff_lt_add'.1 hn
  replace hn := (hω n).antisymm (Nat.lt_succ_iff.1 (mod_cast hn'))
  -- The running maximum is attained by one of the times.
  obtain ⟨i, -, hi⟩ := exists_partialSups_eq (σ · ω) n
  exact ⟨i, by simpa only [stoppedValue, ρ, hi] using hn⟩

/-- Let `σ n` be stopping times. For a Poisson process with almost surely right-continuous paths,
almost surely, if the supremum of the `σ n` is finite, then the process has the same value at this
supremum as at some `σ n`. -/
theorem ae_exists_stoppedValue_eq_iSup
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) {σ : ℕ → Ω → WithTop ℝ≥0}
    (hσ : ∀ n, IsStoppingTime ℱ (σ n)) :
    ∀ᵐ ω ∂P, ⨆ n, σ n ω ≠ ⊤ →
      ∃ n, stoppedValue M (σ n) ω = stoppedValue M (fun ω ↦ ⨆ n, σ n ω) ω := by
  -- Cut the times off at `k`, for `k = 0, 1, 2, …`.
  have key (k : ℕ) := h.ae_exists_stoppedValue_eq_iSup_of_le hrc
    (fun n ↦ (hσ n).min_const (k : ℝ≥0)) (fun _ _ ↦ min_le_right _ _)
  filter_upwards [ae_all_iff.2 key] with ω hω hfin
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hfin
  obtain ⟨k, hk⟩ := exists_nat_ge t
  obtain ⟨n, hn⟩ := hω k
  have hle (n) : σ n ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0) :=
    (le_iSup (σ · ω) n).trans (ht ▸ WithTop.coe_le_coe.2 hk)
  exact ⟨n, by simpa only [stoppedValue, min_eq_left (hle _)] using hn⟩

/-- **A Poisson process does not jump at an announced time.** Let `ρ n` be stopping times. For a
Poisson process with almost surely right-continuous paths, almost surely, if the supremum of the
`ρ n` is a finite time `t` and all `ρ n` are smaller than `t`, then the path is continuous at
`t`. -/
theorem ae_continuousAt_iSup (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) {ρ : ℕ → Ω → WithTop ℝ≥0}
    (hρ : ∀ n, IsStoppingTime ℱ (ρ n)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (∀ n, ρ n ω < t) → ⨆ n, ρ n ω = t → ContinuousAt (M · ω) t := by
  filter_upwards [h.ae_exists_stoppedValue_eq_iSup hrc hρ,
    h.ae_monotone_of_isRightContinuous hrc, hrc] with ω hω hmω hrω t hlt ht
  obtain ⟨n, hn⟩ := hω (ht ▸ WithTop.coe_ne_top)
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hlt n).ne_top
  have hst : s < t := WithTop.coe_lt_coe.1 (hs ▸ hlt n)
  replace hn : M s ω = M t ω := by simpa only [stoppedValue, ht, ← hs, WithTop.untopD_coe] using hn
  -- The path is constant on `[s, t]`, hence left-continuous at `t`.
  refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, hrω t⟩
  refine (tendsto_const_nhds (x := M t ω)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hst] with r hr
  exact (hn.symm.trans_le (hmω hr.1.le)).antisymm (hmω hr.2.le)

/-- **The arrival times of a Poisson process cannot be approached by smaller stopping times.** Let
`ρ n` be stopping times. For a Poisson process with almost surely right-continuous paths, almost
surely, if the `c`-th arrival time is finite and all `ρ n` are smaller, then their supremum is
smaller too. -/
theorem ae_iSup_lt_hittingAfter_Ici
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (c : ℕ) {ρ : ℕ → Ω → WithTop ℝ≥0}
    (hρ : ∀ n, IsStoppingTime ℱ (ρ n)) :
    ∀ᵐ ω ∂P, Function.hittingAfter (M · ω) (Ici c) 0 ≠ ⊤ →
      (∀ n, ρ n ω < Function.hittingAfter (M · ω) (Ici c) 0) →
        ⨆ n, ρ n ω < Function.hittingAfter (M · ω) (Ici c) 0 := by
  filter_upwards [h.ae_exists_stoppedValue_eq_iSup hrc hρ, hrc] with ω hω hrω hfin hlt
  refine (iSup_le fun n ↦ (hlt n).le).lt_of_ne fun heq ↦ ?_
  obtain ⟨n, hn⟩ := hω (heq ▸ hfin)
  -- The count is at least `c` at the arrival time, but below `c` at every smaller time.
  have hc := isClosed_Ici.hittingAfter_mem_set_of_isRightContinuous_of_ne_top hrω hfin
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hlt n).ne_top
  have hst : M s ω = M (Function.hittingAfter (M · ω) (Ici c) 0).untopA ω := by
    simpa only [stoppedValue, heq, ← hs, WithTop.untopD_coe] using hn
  exact Function.notMem_of_lt_hittingAfter zero_le (hs ▸ hlt n) (hst ▸ hc)

/-- **The arrival times of a Poisson process have no announcing sequence, not even an almost sure
one.** For a Poisson process of positive rate with almost surely right-continuous paths and
`c ≠ 0`, no stopping times converge almost surely to the `c`-th arrival time and are almost surely
smaller than it. The strict inequality is only imposed where the arrival time is positive, as in
`TauCeti.IsAnnouncingSequence`. -/
theorem not_ae_tendsto_and_lt_hittingAfter_Ici
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (hα : 0 < α) {c : ℕ} (hc : c ≠ 0)
    {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : ∀ n, IsStoppingTime ℱ (ρ n)) :
    ¬ ∀ᵐ ω ∂P, Tendsto (ρ · ω) atTop (𝓝 (Function.hittingAfter (M · ω) (Ici c) 0)) ∧
      ∀ n, 0 < Function.hittingAfter (M · ω) (Ici c) 0 →
        ρ n ω < Function.hittingAfter (M · ω) (Ici c) 0 := by
  intro hann
  have := h.isProbabilityMeasure
  obtain ⟨ω, hω, hfin, hpos, hlim, hlt⟩ := ((h.ae_iSup_lt_hittingAfter_Ici hrc c hρ).and
    ((h.hittingAfter_Ici_ae_ne_top hα c).and ((h.hittingAfter_Ici_ae_pos hrc hc).and hann))).exists
  exact (hω hfin fun n ↦ hlt n hpos).not_ge (le_of_tendsto' hlim fun n ↦ le_iSup (ρ · ω) n)

/-- For a Poisson process of positive rate with almost surely right-continuous paths and `c ≠ 0`,
the `c`-th arrival time has no announcing sequence. -/
theorem not_hasAnnouncingSequence_hittingAfter_Ici
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (hα : 0 < α) {c : ℕ} (hc : c ≠ 0) :
    ¬ HasAnnouncingSequence ℱ (fun ω ↦ Function.hittingAfter (M · ω) (Ici c) 0) := by
  rw [hasAnnouncingSequence_iff]
  rintro ⟨ρ, hρ⟩
  exact h.not_ae_tendsto_and_lt_hittingAfter_Ici hrc hα hc hρ.isStoppingTime
    (.of_forall fun ω ↦ ⟨(hρ.announces ω).tendsto fun _ ↦ not_covBy_of_denselyOrdered,
      fun n ↦ hρ.lt n ω⟩)

end TauCeti.Probability.IsFilteredPoissonProcess
