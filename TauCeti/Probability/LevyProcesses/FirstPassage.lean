/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.FirstPassage

import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Independence.ZeroOneLaw
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.Process.Filtration.Natural
import TauCeti.Probability.Process.MonotoneAE

/-!
# First-passage times of Lévy processes

Let the random càdlàg path `Y` be a Lévy process, and let `τ a` be its first-passage time strictly
above the level `a`, that is, `τ a ω = TauCeti.Cadlag.firstPassage a (Y ω)`. If random càdlàg paths
converge in law to `Y` for the J1 topology, their first-passage times above `a` converge in law to
`τ a` as soon as the first-passage time above `a` is almost surely J1-continuous at `Y`. This file
shows that the almost sure J1-continuity holds for every real level `a` if and only if `Y` almost
surely passes above its starting point `0` immediately, that is, `τ 0 = 0` almost surely. By
`TauCeti.Cadlag.firstPassage_eq_zero_iff`, `τ 0 = 0` means that `Y` is positive at arbitrarily small
times.

If `τ b` is finite, then `Y` is at least `b` at time `τ b`. By the strong Markov property, the time
that it needs after `τ b` to pass above `b + a` is stochastically at most `τ a`. So the probability
of `τ b + ε < τ (b + a)` is at most that of `ε < τ a`. If `τ 0 = 0` almost surely, the latter tends
to `0` as `a` decreases to `0`, for every fixed `ε > 0`, so `τ` is almost surely left-continuous at
every given level.

By a zero-one law, `τ 0 = 0` has probability `0` or `1`. It has probability `1` if `P (0 < Y t)`
does not tend to `0` as `t` decreases to `0`, for instance if `Y t` has a symmetric law without
atom at `0` for every `t > 0`. For a Poisson process it has probability `0`. These two results do
not use that the increments are stationary: they hold for every random càdlàg path with independent
increments that almost surely starts at `0`.

## Main results

In the namespace `TauCeti.IsLevyProcessInLaw`:

* `measure_firstPassage_add_lt_le`: `P (τ b + ε < τ (b + a)) ≤ P (ε < τ a)`.
* `ae_continuousAt_firstPassage`: if `τ 0 = 0` almost surely, the first-passage time above every
  given level is almost surely J1-continuous at `Y`.
* `forall_ae_continuousAt_firstPassage_iff`: the first-passage time above every given level is
  almost surely J1-continuous at `Y` if and only if `τ 0 = 0` almost surely. Level `0` alone
  suffices for the direct implication (`TauCeti.Cadlag.ae_continuousAt_firstPassage_iff`).
* `tendstoInDistribution_firstPassage`: convergence in law of first-passage times.

In the namespace `ProbabilityTheory.HasIndepIncrements`, for increments that need not be stationary:

* `measure_firstPassage_zero_eq_zero_or_one`: the zero-one law for `τ 0 = 0`.
* `ae_firstPassage_zero_eq_zero_of_not_tendsto`: a sufficient condition for `τ 0 = 0` almost surely.

## References

* J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press,
  1996, Chapter I for the zero-one law and Chapter VI for the regularity of `0` for `(0, ∞)`.
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Theorem 2.7, p. 21,
  for the mapping theorem.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.IsLevyProcessInLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → Cadlag ℝ}

/-- **The first-passage time is stochastically subadditive in the level.** The time that a Lévy
process needs, after its first passage above `b`, to pass above `b + a` exceeds `ε` with probability
at most `P (ε < τ a)`, where `τ a` is its first-passage time above `a`. The event on the left
requires that the process passes above `b`. The levels `a` and `b` can be negative. -/
theorem measure_firstPassage_add_lt_le (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) (a b : ℝ)
    (ε : ℝ≥0∞) :
    P {ω | (Y ω).firstPassage b + ε < (Y ω).firstPassage (b + a)} ≤
      P {ω | ε < (Y ω).firstPassage a} := by
  have hsm (t : ℝ≥0) := (hY.measurable t).stronglyMeasurable
  have hℱ := Filtration.stronglyAdapted_natural hsm
  -- Restart at the minimum of the passage time above `b` and a fixed time `N`, which is finite.
  have key (N : ℕ) : P {ω | (Y ω).firstPassage b ≤ N ∧
      (Y ω).firstPassage b + ε < (Y ω).firstPassage (b + a)} ≤
        P {ω | ε < (Y ω).firstPassage a} := by
    let σ (ω : Ω) : WithTop ℝ≥0 := min ((Y ω).firstPassage b) (N : ℝ≥0)
    have hσ : IsStoppingTime (Filtration.natural _ hsm).rightCont σ :=
      (hℱ.adapted.isStoppingTime_firstPassage b).min_const (N : ℝ≥0)
    have hfin (ω : Ω) : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    have hlaw : P {ω | ε < (Cadlag.restart (σ ω).untopA (Y ω)).firstPassage a} =
        P {ω | ε < (Y ω).firstPassage a} :=
      (hY.strongMarkov_restart hℱ
        (fun _ _ ↦ hY.hasIndepIncrements.indep_comap_sub_natural hsm hY.ae_eval_zero) hσ
        (.of_forall hfin)).1.measure_mem_eq (s := {x | ε < x.firstPassage a})
          (measurableSet_lt measurable_const (Cadlag.measurable_firstPassage a))
    refine hlaw ▸ measure_mono fun ω ⟨hN, hlt⟩ ↦ ?_
    have hne : (Y ω).firstPassage b ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) hN
    -- On this event the restart is at the passage time above `b`, where `Y` is at least `b`. Times
    -- in `WithTop ℝ≥0` and in `ℝ≥0∞`, which is `WithTop ℝ≥0` by definition, are compared here.
    have hs : (((σ ω).untopA : ℝ≥0) : ℝ≥0∞) = (Y ω).firstPassage b := by
      rw [WithTop.untopA_eq_untop (hfin ω)]
      exact (WithTop.coe_untop _ (hfin ω)).trans (min_eq_left hN)
    have hb : b ≤ Y ω (σ ω).untopA := by simpa [← hs] using Cadlag.le_apply_firstPassage hne
    refine lt_of_add_lt_add_left (a := (Y ω).firstPassage b) (hlt.trans_le ?_)
    refine (Cadlag.firstPassage_le_add_firstPassage_restart (b + a) (Y ω) (σ ω).untopA).trans ?_
    rw [hs]
    gcongr
    exact Cadlag.monotone_firstPassage _ (by linarith)
  calc
    _ ≤ P (⋃ N : ℕ, {ω | (Y ω).firstPassage b ≤ N ∧
          (Y ω).firstPassage b + ε < (Y ω).firstPassage (b + a)}) := measure_mono fun ω hω ↦ by
        obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ne_top_of_lt (le_self_add.trans_lt hω))
        exact mem_iUnion.2 ⟨N, hN.le, hω⟩
    _ = ⨆ N : ℕ, _ := Monotone.measure_iUnion fun M N hMN ω hω ↦
        ⟨hω.1.trans (Nat.cast_le.2 hMN), hω.2⟩
    _ ≤ _ := iSup_le key

/-! ### Immediate passage above the starting point -/

/-- An almost everywhere measurable random càdlàg path with independent increments that almost
surely starts at `0` is almost surely equal to a measurable one with the same properties. -/
private theorem exists_measurable_ae_eq_of_hasIndepIncrements
    (hY : HasIndepIncrements (fun t ω ↦ Y ω t) P) (hYm : AEMeasurable Y P)
    (h0 : ∀ᵐ ω ∂P, Y ω 0 = 0) :
    ∃ Z : Ω → Cadlag ℝ, Measurable Z ∧ Y =ᵐ[P] Z ∧ HasIndepIncrements (fun t ω ↦ Z ω t) P ∧
      ∀ᵐ ω ∂P, Z ω 0 = 0 := by
  have hae := hYm.ae_eq_mk
  refine ⟨hYm.mk Y, hYm.measurable_mk, hae,
    hY.congr fun t ↦ hae.mono fun ω hω ↦ congrArg (· t) hω, ?_⟩
  filter_upwards [hae, h0] with ω hω h
  rwa [← hω]

/-- **Zero-one law for immediate passage.** Let the almost everywhere measurable random càdlàg path
`Y` have independent increments and almost surely start at `0`, for instance let it be a Lévy
process. It passes above `0` immediately, that is, it is positive at arbitrarily small times, with
probability `0` or `1`. The increments need not be stationary. -/
theorem _root_.ProbabilityTheory.HasIndepIncrements.measure_firstPassage_zero_eq_zero_or_one
    (hY : HasIndepIncrements (fun t ω ↦ Y ω t) P) (hYm : AEMeasurable Y P)
    (h0 : ∀ᵐ ω ∂P, Y ω 0 = 0) :
    P {ω | (Y ω).firstPassage 0 = 0} = 0 ∨ P {ω | (Y ω).firstPassage 0 = 0} = 1 := by
  have := hY.isProbabilityMeasure
  obtain ⟨Z, hZm, hae, hZ, hZ0⟩ := exists_measurable_ae_eq_of_hasIndepIncrements hY hYm h0
  have hP : P {ω | (Y ω).firstPassage 0 = 0} = P {ω | (Z ω).firstPassage 0 = 0} :=
    measure_congr (hae.mono fun ω hω ↦ by simp only [mem_ofPred_eq, hω])
  rw [hP]
  have hsm (t : ℝ≥0) := (Cadlag.measurable_iff_eval.1 hZm t).stronglyMeasurable
  have hℱ := Filtration.stronglyAdapted_natural hsm
  have hpast : MeasurableSet[(Filtration.natural _ hsm).rightCont 0]
      {ω | (Z ω).firstPassage 0 = 0} := by
    -- A stopping time takes values in `WithTop ℝ≥0`, which is `ℝ≥0∞` by definition.
    simpa only [WithTop.coe_zero, ← nonpos_iff_eq_zero] using!
      hℱ.adapted.isStoppingTime_firstPassage 0 0
  refine hℱ.adapted.measure_eq_zero_or_one_of_rightCont
    (fun _ _ ↦ hZ.indep_comap_sub_natural hsm hZ0)
    (Eventually.of_forall fun ω ↦ (Z ω).isCadlag.isRightContinuous 0).exists_seq_ae_tendsto_eval
    hZ0 hpast ?_
  rw [← Filtration.iSup_natural_eq_comap _ hsm]
  exact ((Filtration.rightCont_le_of_lt _ zero_lt_one).trans (le_iSup _ 1)) _ hpast

/-- Let the almost everywhere measurable random càdlàg path `Y` have independent increments and
almost surely start at `0`, for instance let it be a Lévy process. If the probability that it is
positive at time `t` does not tend to `0` as `t` decreases to `0`, then it almost surely passes
above `0` immediately. -/
theorem _root_.ProbabilityTheory.HasIndepIncrements.ae_firstPassage_zero_eq_zero_of_not_tendsto
    (hY : HasIndepIncrements (fun t ω ↦ Y ω t) P) (hYm : AEMeasurable Y P)
    (h0 : ∀ᵐ ω ∂P, Y ω 0 = 0)
    (h : ¬Tendsto (fun t ↦ P {ω | 0 < Y ω t}) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ ω ∂P, (Y ω).firstPassage 0 = 0 := by
  have := hY.isProbabilityMeasure
  obtain ⟨Z, hZm, hae, hZ, hZ0⟩ := exists_measurable_ae_eq_of_hasIndepIncrements hY hYm h0
  have hP (t : ℝ≥0) : P {ω | 0 < Y ω t} = P {ω | 0 < Z ω t} :=
    measure_congr (hae.mono fun ω hω ↦ by simp only [mem_ofPred_eq, hω])
  simp only [hP] at h
  have hsm (t : ℝ≥0) := (Cadlag.measurable_iff_eval.1 hZm t).stronglyMeasurable
  -- The probability exceeds some `δ > 0` along a sequence of times `t n > 0` tending to `0`.
  obtain ⟨δ, hδ, hfreq⟩ : ∃ δ > 0, ∃ᶠ t in 𝓝[>] 0, δ < P {ω | 0 < Z ω t} := by
    simpa [ENNReal.tendsto_nhds_zero] using h
  obtain ⟨t, ht, htδ⟩ := exists_seq_forall_of_frequently hfreq
  have hvisit := (Filtration.stronglyAdapted_natural hsm).adapted
    |>.ae_frequently_mem_of_frequently_le_measure
      (fun _ _ ↦ hZ.indep_comap_sub_natural hsm hZ0)
      (Eventually.of_forall fun ω ↦ (Z ω).isCadlag.isRightContinuous 0).exists_seq_ae_tendsto_eval
      hZ0 ht measurableSet_Ioi hδ.ne' (.of_forall fun n ↦ (htδ n).le)
  filter_upwards [hae, hvisit] with ω hω hv
  exact hω ▸ Cadlag.firstPassage_eq_zero_iff.2 (ht.frequently hv)

/-! ### Continuity at a Lévy process -/

/-- If a Lévy process almost surely passes above its starting point `0` immediately, then for every
given level the first-passage time above it is almost surely J1-continuous at the process. The
exceptional event can depend on the level. -/
theorem ae_continuousAt_firstPassage (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P)
    (h0 : ∀ᵐ ω ∂P, (Y ω).firstPassage 0 = 0) (a : ℝ) :
    ∀ᵐ ω ∂P, ContinuousAt (Cadlag.firstPassage a) (Y ω) := by
  have := hY.isProbabilityMeasure
  have hYm : Measurable Y := Cadlag.measurable_iff_eval.2 hY.measurable
  obtain ⟨c, -, hc0, hclim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  -- For a fixed gap `δ`, the passage above `a` is within `δ` of that above `a - c n` for some `n`.
  have hgap (δ : ℝ≥0∞) (hδ : δ ≠ 0) :
      ∀ᵐ ω ∂P, ∃ n, (Y ω).firstPassage a ≤ (Y ω).firstPassage (a - c n) + δ := by
    -- The first-passage time is right-continuous in the level.
    have hlim : Tendsto (fun n ↦ P {ω | δ ≤ (Y ω).firstPassage (c n)}) atTop (𝓝 0) :=
      tendsto_measure_ge_of_ae_tendsto_zero
        (.of_forall fun n ↦ ((Cadlag.measurable_firstPassage (c n)).comp hYm).aemeasurable)
        (h0.mono fun ω hω ↦ hω ▸ (Cadlag.isRightContinuous_firstPassage (Y ω) 0).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hclim, .of_forall hc0⟩)) hδ
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' hlim fun n ↦ (measure_mono fun ω hω ↦ ?_).trans
      ((hY.measure_firstPassage_add_lt_le (c n) (a - c n) δ).trans
        (measure_mono fun _ (h : δ < _) ↦ h.le))) zero_le
    simp only [mem_ofPred_eq, not_exists, not_le] at hω
    simpa using hω n
  filter_upwards [ae_all_iff.2 fun k : ℕ ↦ hgap (k + 1 : ℝ≥0∞)⁻¹ (by simp)] with ω hω
  -- So the passage time is left-continuous in the level at `a`; it is always right-continuous.
  have hmono := (Y ω).monotone_firstPassage
  refine Cadlag.continuousAt_firstPassage_iff_continuousAt_level.2 <|
    continuousAt_iff_continuous_left'_right'.2
      ⟨?_, Cadlag.isRightContinuous_firstPassage (Y ω) a⟩
  have hsup : sSup ((fun b ↦ (Y ω).firstPassage b) '' Iio a) = (Y ω).firstPassage a := by
    refine le_antisymm (sSup_le (forall_mem_image.2 fun b hb ↦ hmono (le_of_lt hb)))
      (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.2 hε.ne')
    obtain ⟨n, hn⟩ := hω k
    refine hn.trans (add_le_add (le_sSup (mem_image_of_mem _ (sub_lt_self a (hc0 n)))) ?_)
    exact (ENNReal.inv_le_inv.2 le_self_add).trans hk.le
  simpa only [ContinuousWithinAt, hsup] using hmono.tendsto_nhdsLT a

/-- The first-passage time above every given level is almost surely J1-continuous at a Lévy process
if and only if the process almost surely passes above its starting point `0` immediately. -/
theorem forall_ae_continuousAt_firstPassage_iff (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) :
    (∀ a, ∀ᵐ ω ∂P, ContinuousAt (Cadlag.firstPassage a) (Y ω)) ↔
      ∀ᵐ ω ∂P, (Y ω).firstPassage 0 = 0 :=
  ⟨fun h ↦ (Cadlag.ae_continuousAt_firstPassage_iff hY.ae_eval_zero).1 (h 0),
    hY.ae_continuousAt_firstPassage⟩

/-! ### Convergence in law -/

variable {ι : Type*} {Ω' : ι → Type*} {m : ∀ i, MeasurableSpace (Ω' i)} {μ : ∀ i, Measure (Ω' i)}
  [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure P] {l : Filter ι}
  {X : ∀ i, Ω' i → Cadlag ℝ}

/-- **Convergence in law of first-passage times to those of a Lévy process.** Let random càdlàg
paths converge in law, for the J1 topology, to a Lévy process that almost surely passes above its
starting point `0` immediately. Then their first-passage times above every level `a` converge in
law, in `[0, ∞]`, to that of the Lévy process. -/
theorem tendstoInDistribution_firstPassage (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P)
    (h0 : ∀ᵐ ω ∂P, (Y ω).firstPassage 0 = 0) (hX : TendstoInDistribution X l Y μ P) (a : ℝ) :
    TendstoInDistribution (fun i ω ↦ (X i ω).firstPassage a) l (fun ω ↦ (Y ω).firstPassage a)
      μ P :=
  hX.firstPassage ((hY.ae_continuousAt_firstPassage h0 a).mono fun _ ↦
    Cadlag.continuousAt_firstPassage_iff.1)

end TauCeti.IsLevyProcessInLaw
