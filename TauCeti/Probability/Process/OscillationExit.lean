/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Filtration.Ray
public import TauCeti.Probability.Process.Progressive
public import TauCeti.Topology.Order.Cadlag.OscillationExit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.InverseClock
import TauCeti.Probability.Process.Stopping.Basic

/-!
# Oscillation exit stopping times and step-process ray measurability

For a strongly adapted process `X : ι → Ω → E` on a second-countable conditionally complete
linear order with bottom having everywhere càdlàg paths in a pseudometric space `E` and any
threshold `ε > 0`, the pathwise `ε`-oscillation exit time
`TauCeti.oscillationExitAfter (X · ω) ε (τ ω)` after a stopping time `τ` is a stopping time on
the raw filtration `ℱ` (`MeasureTheory.StronglyAdapted.isStoppingTime_oscillationExitAfter`),
assuming neither completeness nor right continuity of `ℱ`, no a priori measurable structure on
`ι`, and neither separability nor algebraic structure on `E`. Iterating from `⊥` gives an
increasing exhausting sequence of stopping times `TauCeti.oscillationExit (X · ω) ε n`
(`MeasureTheory.StronglyAdapted.isStoppingTime_oscillationExit`), proved via right-continuous
strong progressive measurability
(`MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous`)
and specializing immediately to adapted càdlàg processes
(`MeasureTheory.Adapted.isStoppingTime_oscillationExitAfter`,
`MeasureTheory.Adapted.isStoppingTime_oscillationExit`).

If the paths are only right-continuous and the time axis is densely ordered, then for every stopping
time `σ` and every `c` there is a stopping time for the right-continuation of `ℱ` that, on each path
which is more than `c` away from its value at `σ` at some time after `σ`, comes no earlier than `σ`
and no later than any such time, and at which the distance is at least `c`
(`MeasureTheory.StronglyAdapted.exists_isStoppingTime_rightCont_le_dist`). For càdlàg paths such a
time comes no later than the first oscillation exit after `σ` of a threshold larger than `c`
(`MeasureTheory.StronglyAdapted.exists_isStoppingTime_rightCont_of_oscillationExitAfter_le`).

Specializing `MeasureTheory.Filtration.measurable_rayMeasurableSpace_of_eq_on_Ico` to the
deterministic step approximation `TauCeti.oscillationApprox` (defined in
`TauCeti.Topology.Order.Cadlag.OscillationExit`) yields joint ray measurability of
`oscillationApprox`
(`MeasureTheory.StronglyAdapted.measurable_rayMeasurableSpace_oscillationApprox`).

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, Chapter IV, Theorem 64 (generation
  of the optional σ-algebra by stopping-time intervals).
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Chapter I, Proposition 1.21.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

section StoppingTime

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {m : MeasurableSpace Ω} [PseudoMetricSpace E]
  {ℱ : Filtration ι m} {X : ι → Ω → E}

/-- For a strongly adapted process with everywhere càdlàg paths, the first `ε`-oscillation
exit time (`ε > 0`) after a stopping time `τ` is a stopping time on the raw filtration `ℱ`, with no
right-continuity or completeness assumption on `ℱ` and no separability assumption on `E`. -/
theorem StronglyAdapted.isStoppingTime_oscillationExitAfter
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (X · ω))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) {ε : ℝ} (hε : 0 < ε) :
    IsStoppingTime ℱ (fun ω ↦ TauCeti.oscillationExitAfter (X · ω) ε (τ ω)) := by
  borelize ι
  have hprog : IsStronglyProgressive ℱ X :=
    hX.isStronglyProgressive_of_isRightContinuous fun ω ↦ (hc ω).isRightContinuous
  intro T
  obtain ⟨S, hSc, hST, hS⟩ :=
    TauCeti.exists_countable_subset_Iic_oscillationExitAfter_le_coe_iff (E := E) T
  have hstop : StronglyAdapted ℱ (MeasureTheory.stoppedProcess X τ) :=
    hprog.stronglyAdapted_stoppedProcess hτ
  have heq : {ω | TauCeti.oscillationExitAfter (X · ω) ε (τ ω) ≤ (T : WithTop ι)} =
      (fun ω ↦ ⨆ s ∈ S, edist (X s ω) (MeasureTheory.stoppedProcess X τ s ω)) ⁻¹'
        Ici (ENNReal.ofReal ε) := by
    ext ω
    simpa only [mem_ofPred_eq, mem_preimage, mem_Ici, MeasureTheory.stoppedProcess] using
      hS (hc ω) hε (τ ω)
  rw [heq]
  let _ : MeasurableSpace Ω := ℱ T
  refine Measurable.biSup S hSc (fun s hs ↦ ?_) measurableSet_Ici
  have hsT : s ≤ T := hST hs
  exact (((hX s).mono (ℱ.mono hsT)).edist ((hstop s).mono (ℱ.mono hsT))).measurable

/-- Iterated `ε`-oscillation exit times (`ε > 0`) of a strongly adapted càdlàg process are stopping
times on the raw filtration `ℱ`. -/
theorem StronglyAdapted.isStoppingTime_oscillationExit
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (X · ω)) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ TauCeti.oscillationExit (X · ω) ε n) := by
  induction n with
  | zero => simpa only [TauCeti.oscillationExit_zero] using isStoppingTime_const ℱ (⊥ : ι)
  | succ n ih =>
    simpa only [TauCeti.oscillationExit_succ] using
      hX.isStoppingTime_oscillationExitAfter hc ih hε

/-- For an adapted càdlàg process in a second-countable pseudometric space with measurable open
sets, the first `ε`-oscillation exit time (`ε > 0`) after a stopping time `τ` is a stopping time on
the raw filtration `ℱ`. -/
theorem Adapted.isStoppingTime_oscillationExitAfter
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (hX : Adapted ℱ X) (hc : ∀ ω, IsCadlag (X · ω))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) {ε : ℝ} (hε : 0 < ε) :
    IsStoppingTime ℱ (fun ω ↦ TauCeti.oscillationExitAfter (X · ω) ε (τ ω)) :=
  hX.stronglyAdapted.isStoppingTime_oscillationExitAfter hc hτ hε

/-- Iterated `ε`-oscillation exit times (`ε > 0`) of an adapted càdlàg process in a
second-countable pseudometric space with measurable open sets are stopping times on the raw
filtration `ℱ`. -/
theorem Adapted.isStoppingTime_oscillationExit
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (hX : Adapted ℱ X) (hc : ∀ ω, IsCadlag (X · ω)) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ TauCeti.oscillationExit (X · ω) ε n) :=
  hX.stronglyAdapted.isStoppingTime_oscillationExit hc hε n

/-- For a strongly adapted process with right-continuous paths, a stopping time `σ` and a real `c`,
there is a stopping time `ρ` for the right-continuation of the filtration with the following
property. Whenever some `t ≥ σ` satisfies `c < dist (X t) (X σ)`, `ρ` is a finite time in `[σ, t]`,
and the distance between `X ρ` and `X σ` is at least `c`. Nothing is claimed about `ρ` on the paths
without such a time `t`. -/
theorem StronglyAdapted.exists_isStoppingTime_rightCont_le_dist
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsRightContinuous (X · ω)) {σ : Ω → WithTop ι}
    (hσ : IsStoppingTime ℱ σ) (c : ℝ) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime ℱ.rightCont ρ ∧
      ∀ ω (s t : ι), σ ω = s → s ≤ t → c < dist (X t ω) (X s ω) →
        ∃ p ∈ Icc s t, ρ ω = p ∧ c ≤ dist (X p ω) (X s ω) := by
  -- If `c ≤ 0`, take `ρ = σ`. Otherwise `ρ` is the first time of deviation above `c` after `σ`.
  obtain hc0 | hc0 := le_or_gt c 0
  · exact ⟨σ, fun i ↦ ℱ.le_rightCont i _ (hσ i),
      fun ω s t hs hst _ ↦ ⟨s, left_mem_Icc.2 hst, hs, by rwa [dist_self]⟩⟩
  borelize ι
  -- `Y t` is the distance between `X t` and `X (min t σ)`.
  let Y : ι → Ω → ℝ := fun t ω ↦ dist (X t ω) (MeasureTheory.stoppedProcess X σ t ω)
  have hYrc (ω : Ω) : IsRightContinuous (Y · ω) :=
    (hc ω).continuous_comp₂ (hc ω).stoppedProcess continuous_dist
  have hY : Adapted ℱ.rightCont Y := fun t ↦
    (((hX t).dist ((hX.isStronglyProgressive_of_isRightContinuous hc).stronglyAdapted_stoppedProcess
      hσ t)).mono (ℱ.le_rightCont t)).measurable
  refine ⟨fun ω ↦ Function.hittingAfter (Y · ω) (Ioi c) ⊥,
    hY.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous hYrc isOpen_Ioi ⊥,
    fun ω s t hs hst hdist ↦ ?_⟩
  have hYs {u : ι} (hu : s ≤ u) : Y u ω = dist (X u ω) (X s ω) := by
    simp only [Y, MeasureTheory.stoppedProcess_eq_of_ge (hs.trans_le (WithTop.coe_le_coe.2 hu)), hs,
      WithTop.untopA, WithTop.untopD_coe]
  have hle : Function.hittingAfter (Y · ω) (Ioi c) ⊥ ≤ (t : WithTop ι) :=
    Function.hittingAfter_le_of_mem bot_le (by rwa [mem_Ioi, hYs hst])
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  have hpc := (hYrc ω).le_apply_of_hittingAfter_Ioi_eq hp.symm
  have hsp : s ≤ p := by
    by_contra! hps
    have hzero : Y p ω = 0 := by
      simp only [Y, dist_self,
        MeasureTheory.stoppedProcess_eq_of_le (hs.ge.trans' (WithTop.coe_le_coe.2 hps.le))]
    exact (hc0.trans_le hpc).ne' hzero
  exact ⟨p, ⟨hsp, WithTop.coe_le_coe.1 (hp ▸ hle)⟩, hp.symm, hYs hsp ▸ hpc⟩

/-- **A large move before an oscillation exit, at a stopping time.** Let `X` be a strongly adapted
process with càdlàg paths, `σ` a stopping time and `c < r`. For any horizons `T` and `T'` there are
a stopping time `S ≤ T` and a stopping time `R ≤ T'` for the right-continuation of the filtration
with the following property. On each path with `σ = s ≤ T` whose first `r`-oscillation exit after
`s` comes by a time `t ≤ T'`, `S = s ≤ R ≤ t` and the distance between `X R` and `X s` is at least
`c`. Nothing more is claimed on the other paths. -/
theorem StronglyAdapted.exists_isStoppingTime_rightCont_of_oscillationExitAfter_le
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (X · ω)) {r c : ℝ} (hcr : c < r)
    {σ : Ω → WithTop ι} (hσ : IsStoppingTime ℱ σ) (T T' : ι) :
    ∃ S R : Ω → ι, IsStoppingTime ℱ (fun ω ↦ (S ω : WithTop ι)) ∧
      IsStoppingTime ℱ.rightCont (fun ω ↦ (R ω : WithTop ι)) ∧ (∀ ω, S ω ≤ T) ∧ (∀ ω, R ω ≤ T') ∧
      ∀ ω (s t : ι), σ ω = s → s ≤ T → t ≤ T' →
        TauCeti.oscillationExitAfter (X · ω) r s ≤ t →
          S ω = s ∧ s ≤ R ω ∧ R ω ≤ t ∧ c ≤ dist (X (R ω) ω) (X s ω) := by
  obtain ⟨ρ, hρ, hρspec⟩ :=
    hX.exists_isStoppingTime_rightCont_le_dist (fun ω ↦ (hc ω).isRightContinuous) hσ c
  -- `S` and `R` are `σ` and `ρ` cut off at the horizons.
  choose S hS hST using fun ω ↦ WithTop.le_coe_iff.1 (min_le_right (σ ω) (T : WithTop ι))
  choose R hR hRT using fun ω ↦ WithTop.le_coe_iff.1 (min_le_right (ρ ω) (T' : WithTop ι))
  refine ⟨S, R, by simpa only [← hS] using hσ.min_const T,
    by simpa only [← hR] using hρ.min_const T', hST, hRT, fun ω s t hs hsT htT' hexit ↦ ?_⟩
  -- For `r ≤ 0` the value at `s` itself is more than `c` away from the one at `s`, as `c < 0`.
  obtain ⟨t', hst', ht't, hdist⟩ : ∃ t', s ≤ t' ∧ t' ≤ t ∧ c < dist (X t' ω) (X s ω) := by
    obtain hr | hr := le_or_gt r 0
    · refine ⟨s, le_rfl, WithTop.coe_le_coe.1 ((TauCeti.le_oscillationExitAfter _ _ _).trans hexit),
        ?_⟩
      simpa only [dist_self] using hcr.trans_le hr
    · obtain ⟨t', ht', hdist⟩ := (hc ω).exists_lt_dist_of_oscillationExitAfter_le_coe hr hcr hexit
      exact ⟨t', ht'.1.le, ht'.2, hdist⟩
  obtain ⟨p, hp, hρp, hpc⟩ := hρspec ω s t' hs hst' hdist
  have hpt : p ≤ t := hp.2.trans ht't
  have hSs : S ω = s :=
    WithTop.coe_injective (by rw [← hS, hs, min_eq_left (WithTop.coe_le_coe.2 hsT)])
  have hRp : R ω = p :=
    WithTop.coe_injective (by rw [← hR, hρp, min_eq_left (WithTop.coe_le_coe.2 (hpt.trans htT'))])
  exact ⟨hSs, hRp ▸ hp.1, hRp ▸ hpt, hRp ▸ hpc⟩

end StoppingTime

/-- For a strongly adapted càdlàg process in a pseudometric Borel space and `ε > 0`, the pathwise
step approximation `fun p ↦ TauCeti.oscillationApprox (X · p.2) ε p.1` is measurable with respect
to `ℱ.rayMeasurableSpace` on the raw filtration `ℱ`. -/
theorem StronglyAdapted.measurable_rayMeasurableSpace_oscillationApprox
    {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] {m : MeasurableSpace Ω}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ι m} {X : ι → Ω → E}
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (X · ω)) {ε : ℝ} (hε : 0 < ε) :
    Measurable[ℱ.rayMeasurableSpace]
      (fun p : ι × Ω ↦ TauCeti.oscillationApprox (X · p.2) ε p.1) := by
  borelize ι
  have hprog : IsStronglyProgressive ℱ X :=
    hX.isStronglyProgressive_of_isRightContinuous fun ω ↦ (hc ω).isRightContinuous
  let τ (n : ℕ) (ω : Ω) : WithTop ι := TauCeti.oscillationExit (X · ω) ε n
  have hτ (n : ℕ) : IsStoppingTime ℱ (τ n) := hX.isStoppingTime_oscillationExit hc hε n
  exact Filtration.measurable_rayMeasurableSpace_of_eq_on_Ico hτ
    (fun t ω ↦ (hc ω).exists_mem_Ico_oscillationExit hε t)
    (fun n ↦ measurable_stoppedValue hprog (hτ n))
    (Z := fun t ω ↦ TauCeti.oscillationApprox (X · ω) ε t)
    (fun _ _ _ hle hlt ↦ TauCeti.oscillationApprox_eq_of_mem_Ico hle hlt)

end MeasureTheory
