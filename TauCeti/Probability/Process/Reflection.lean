/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Probability.HasLaw
import TauCeti.Probability.IdentDistrib.Conditional
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Reflection of a process at a stopping time

Let `X` be a process with values in a commutative additive group `E`, adapted to a filtration `ℱ`.
Time is linearly ordered and has an addition such that `s ≤ t` gives `t = s + d` for some `d`, as in
`ℕ` and `ℝ≥0`. The reflection of `X` at a random time `τ` is the process that equals `X` up to `τ`
and moves by the negatives of the increments of `X` afterwards. Its value at time `t` is
`2 • stoppedProcess X τ t - X t`.

If the increments of the adapted process `X` after every deterministic time `s` are independent of
`ℱ s` and symmetric, the reflection at a stopping time `τ` has the same law as `X`, also on every
event of the past of `τ`. The increments need not be stationary, and `τ` may take the value `⊤`. If
`τ` has countably many values, no regularity of the paths is needed. Otherwise time has a
second-countable order topology and almost every path is assumed to be right continuous, so
processes with jumps are included.

## Main results

* `MeasureTheory.Adapted.identDistrib_two_nsmul_min_sub`: reflection of an adapted process at one
  deterministic time `s`, if the increments after `s` are symmetric and independent of the past.
* `MeasureTheory.IsStoppingTime.identDistrib_two_nsmul_stoppedProcess_sub_of_countable_range`: the
  reflection principle for adapted processes with symmetric increments independent of the past, at a
  stopping time with countably many values.
* `MeasureTheory.IsStoppingTime.identDistrib_two_nsmul_stoppedProcess_sub`: the reflection
  principle for such processes at any stopping time, if time has a second-countable order topology
  and almost every path is right continuous.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991, §2.6.
* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, §2.2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [Add ι] [ExistsAddOfLE ι] {mΩ : MeasurableSpace Ω}
  [MeasurableSpace E] [AddCommGroup E] {ℱ : Filtration ι mΩ} {P : Measure Ω} {X : ι → Ω → E}
  {τ : Ω → WithTop ι} {A : Set Ω}

/-- **Reflection at a deterministic time `s`.** Let `X` be a process adapted to `ℱ`, and suppose
that the increments `X (s + ·) - X s` are independent of `ℱ s` and have the same law as their
negatives. Let `A` be an event of `ℱ s`. Under the restriction of `P` to `A`, the path of `X`
reflected at `s`, which is `t ↦ 2 • X (min t s) ω - X t ω`, has the same law as the path of `X`. -/
theorem Adapted.identDistrib_two_nsmul_min_sub [MeasurableAdd₂ E] [MeasurableNeg E]
    [IsFiniteMeasure P] (hX : Adapted ℱ X) (s : ι)
    (hsymm : IdentDistrib (fun ω t ↦ X s ω - X (s + t) ω) (fun ω t ↦ X (s + t) ω - X s ω) P P)
    (hind : Indep (.comap (fun ω t ↦ X (s + t) ω - X s ω) inferInstance) (ℱ s) P)
    (hA : MeasurableSet[ℱ s] A) :
    IdentDistrib (fun ω t ↦ 2 • X (min t s) ω - X t ω) (fun ω t ↦ X t ω)
      (P.restrict A) (P.restrict A) := by
  choose d hd using fun t ↦ exists_add_of_le (le_max_left s t)
  let Y (ω : Ω) (t : ι) : E := X (s + t) ω - X s ω
  have hneg : IdentDistrib (-Y) Y P P := by
    convert hsymm using 1
    ext ω t
    simp [Y]
  have hind' : Indep (.comap (-Y) inferInstance) (ℱ s) P :=
    indep_of_indep_of_le_left hind (comap_measurable Y).neg.comap_le
  -- The increments `Y` after `s` and their negatives have the same law on every event of `ℱ s`.
  have hY : TauCeti.CondIdentDistrib (ℱ s) (-Y) Y P :=
    TauCeti.condIdentDistrib_iff.2 fun B hB ↦
      (hind'.hasLaw_restrict (hneg.symm.hasLaw (hasLaw_map hneg.aemeasurable_snd)) hB).identDistrib
        (hind.hasLaw_restrict (hasLaw_map hneg.aemeasurable_snd) hB)
  have hXY (ω : Ω) (t : ι) : X (min t s) ω + Y ω (d t) = X t ω := by
    simp only [Y, ← hd]
    rcases le_total t s with hts | hst
    · simp [hts]
    · simp [hst]
  -- The path is a function of `Y` and of the path up to `s`. The reflected path is the same
  -- function of `-Y` and of the path up to `s`.
  have h := TauCeti.condIdentDistrib_iff.1 (hY.comp_prodMk (ℱ.le s) (v := fun ω t ↦ X (min t s) ω)
    (@measurable_pi_iff _ _ _ (ℱ s) _ _ |>.2 fun t ↦ hX.measurable_le (min_le_right t s))
    (u := fun z t ↦ z.2 t + z.1 (d t)) (by fun_prop)) A hA
  convert h using 1 with ω
  · ext ω t
    simp only [← hXY ω t, Pi.neg_apply, two_nsmul]
    abel
  · ext ω t
    exact (hXY ω t).symm

/-- **Reflection principle at a stopping time with countably many values.** Let `X` be an adapted
process, and suppose that for every time `s` the increments `X (s + ·) - X s` are independent of
`ℱ s` and have the same law as their negatives. Let `τ` be a stopping time with countably many
values and `A` an event of the past of `τ`. Under the restriction of `P` to `A`, the path of `X`
reflected at `τ`, which is `t ↦ 2 • stoppedProcess X τ t ω - X t ω`, has the same law as the path of
`X`. No regularity of the paths is assumed. -/
theorem IsStoppingTime.identDistrib_two_nsmul_stoppedProcess_sub_of_countable_range [Nonempty ι]
    [MeasurableAdd₂ E] [MeasurableNeg E] [IsFiniteMeasure P] (hτ : IsStoppingTime ℱ τ)
    (hc : (range τ).Countable) (hX : Adapted ℱ X)
    (hsymm : ∀ s, IdentDistrib (fun ω t ↦ X s ω - X (s + t) ω) (fun ω t ↦ X (s + t) ω - X s ω) P P)
    (hind : ∀ s, Indep (.comap (fun ω t ↦ X (s + t) ω - X s ω) inferInstance) (ℱ s) P)
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    IdentDistrib (fun ω t ↦ 2 • stoppedProcess X τ t ω - X t ω) (fun ω t ↦ X t ω)
      (P.restrict A) (P.restrict A) := by
  have hXp : Measurable fun ω t ↦ X t ω := measurable_pi_iff.2 fun _ ↦ hX.measurable
  have hst (t : ι) : Measurable (stoppedProcess X τ t) := by
    rw [stoppedProcess_eq_stoppedValue]
    exact ((isStoppingTime_const ℱ t).min hτ).measurable_stoppedValue_of_countable_range
      (range_comp (min (t : WithTop ι)) τ ▸ hc.image _) fun _ ↦ hX.measurable
  have hRp : Measurable fun ω t ↦ 2 • stoppedProcess X τ t ω - X t ω :=
    measurable_pi_iff.2 fun t ↦ ((hst t).const_smul 2).sub hX.measurable
  have hfib (v : WithTop ι) : MeasurableSet[hτ.measurableSpace] (τ ⁻¹' {v}) :=
    hτ.measurableSet_stopping_eq_of_countable_range hc v
  have hfibm (v : WithTop ι) : MeasurableSet (τ ⁻¹' {v}) := hτ.measurableSpace_le _ (hfib v)
  -- On `{τ = v}` the path is reflected at the deterministic time `v`, or not at all if `v = ⊤`.
  have hv (v : WithTop ι) : IdentDistrib (fun ω t ↦ 2 • X (min (v.untopD t) t) ω - X t ω)
      (fun ω t ↦ X t ω) ((P.restrict A).restrict (τ ⁻¹' {v}))
      ((P.restrict A).restrict (τ ⁻¹' {v})) := by
    rw [Measure.restrict_restrict (hfibm v), inter_comm]
    cases v with
    | top => simpa [two_nsmul] using IdentDistrib.refl hXp.aemeasurable
    | coe s =>
      have hAs : MeasurableSet[ℱ s] (A ∩ τ ⁻¹' {(s : WithTop ι)}) :=
        (hτ.measurableSet_inter_eq_iff A s).1 (hA.inter (hfib s))
      simpa only [WithTop.untopD_coe, min_comm s] using
        hX.identDistrib_two_nsmul_min_sub s (hsymm s) (hind s) hAs
  refine ⟨hRp.aemeasurable, hXp.aemeasurable, Measure.ext fun S hS ↦ ?_⟩
  -- Split both events along the values of `τ`.
  have hsplit (C : Set Ω) :
      P.restrict A C = ∑' v : range τ, (P.restrict A).restrict C (τ ⁻¹' {↑v}) := by
    rw [tsum_measure_preimage_singleton hc fun v _ ↦ hfibm v, preimage_range,
      Measure.restrict_apply_univ]
  rw [Measure.map_apply hRp hS, Measure.map_apply hXp hS, hsplit, hsplit (_ ⁻¹' S)]
  refine tsum_congr fun ⟨v, _⟩ ↦ ?_
  have hEq : EqOn (fun ω t ↦ 2 • stoppedProcess X τ t ω - X t ω)
      (fun ω t ↦ 2 • X (min (v.untopD t) t) ω - X t ω) (τ ⁻¹' {v}) :=
    fun ω hω ↦ funext fun t ↦ by simp only [stoppedProcess_of_eq (mem_singleton_iff.1 hω)]
  rw [Measure.restrict_apply (hfibm v), Measure.restrict_apply (hfibm v), hEq.inter_preimage_eq S]
  simpa only [Measure.restrict_apply' (hfibm v), inter_comm] using (hv v).measure_mem_eq hS

/-- **Reflection principle at a stopping time.** Let time have a second-countable order topology.
Let `X` be an adapted process whose paths are almost surely right continuous, and suppose that for
every time `s` the increments `X (s + ·) - X s` are independent of `ℱ s` and have the same law as
their negatives. Let `τ` be a stopping time and `A` an event of the past of `τ`. Under the
restriction of `P` to `A`, the path of `X` reflected at `τ`, which is
`t ↦ 2 • stoppedProcess X τ t ω - X t ω`, has the same law as the path of `X`. -/
theorem IsStoppingTime.identDistrib_two_nsmul_stoppedProcess_sub [Nonempty ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [SecondCountableTopology E] [BorelSpace E] [IsFiniteMeasure P]
    (hτ : IsStoppingTime ℱ τ) (hX : Adapted ℱ X)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (hsymm : ∀ s, IdentDistrib (fun ω t ↦ X s ω - X (s + t) ω) (fun ω t ↦ X (s + t) ω - X s ω) P P)
    (hind : ∀ s, Indep (.comap (fun ω t ↦ X (s + t) ω - X s ω) inferInstance) (ℱ s) P)
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    IdentDistrib (fun ω t ↦ 2 • stoppedProcess X τ t ω - X t ω) (fun ω t ↦ X t ω)
      (P.restrict A) (P.restrict A) := by
  -- Reflect at stopping times with finitely many values which decrease to `τ`.
  obtain ⟨σ, hσ, hσf, -, hle, hσlim⟩ := hτ.exists_seq_antitone_finite_range_tendsto
  let R (n : ℕ) (ω : Ω) (t : ι) : E := 2 • stoppedProcess X (σ n) t ω - X t ω
  have hR (n : ℕ) : IdentDistrib (R n) (fun ω t ↦ X t ω) (P.restrict A) (P.restrict A) :=
    (hσ n).identDistrib_two_nsmul_stoppedProcess_sub_of_countable_range (hσf n).countable hX hsymm
      hind (hτ.measurableSpace_mono (hσ n) (hle n) _ hA)
  have hlim {ω : Ω} (hω : IsRightContinuous (X · ω)) (t : ι) :
      Tendsto (fun n ↦ R n ω t) atTop (𝓝 (2 • stoppedProcess X τ t ω - X t ω)) := by
    simp only [R, stoppedProcess_eq_stoppedValue_apply]
    exact ((TauCeti.tendsto_stoppedValue_of_tendsto_of_le X
      (σ := fun n ω ↦ min (t : WithTop ι) (σ n ω)) (τ := fun ω ↦ min (t : WithTop ι) (τ ω))
      (min_lt_of_left_lt (WithTop.coe_lt_top t)).ne (tendsto_const_nhds.min (hσlim ω))
      (.of_forall fun n ↦ min_le_min_left _ (hle n ω))
      ((isRightContinuous_iff_continuousWithinAt_Ici.1 hω) _)).const_smul 2).sub_const _
  have hm : AEMeasurable (fun ω t ↦ 2 • stoppedProcess X τ t ω - X t ω) P := by
    -- On a measurable set of full measure the path is right continuous, and the reflected path is a
    -- limit of measurable functions there.
    have hRm (n : ℕ) (t : ι) : Measurable (R n · t) :=
      ((hX.stronglyAdapted.stoppedProcess_of_countable_range (hσ n)
        (hσf n).countable).stronglyMeasurable.measurable.const_smul 2).sub hX.measurable
    obtain ⟨G, hGP, hGm, hG⟩ := hrc.exists_measurable_mem
    refine ⟨fun ω t ↦ G.indicator (fun ω ↦ 2 • stoppedProcess X τ t ω - X t ω) ω,
      measurable_pi_iff.2 fun t ↦ ?_, ?_⟩
    · refine measurable_of_tendsto_metrizable (f := fun n ↦ G.indicator (R n · t))
        (fun n ↦ (hRm n t).indicator hGm) (tendsto_pi_nhds.2 fun ω ↦ ?_)
      by_cases hω : ω ∈ G
      · simpa only [indicator_of_mem hω] using hlim (hG ω hω) t
      · simp only [indicator_of_notMem hω, tendsto_const_nhds]
    · filter_upwards [hGP] with ω hω
      simp only [indicator_of_mem hω]
  refine HasLaw.identDistrib ((hasLaw_pi_iff_forall_finset_restrict hm.restrict).2 fun I ↦ ?_)
    (hasLaw_map (hR 0).aemeasurable_snd)
  refine .of_ae_tendsto_metrizable (l := atTop) (.of_forall fun n ↦
    (hasLaw_pi_iff_forall_finset_restrict (hR n).aemeasurable_fst).1
      ((hR n).symm.hasLaw (hasLaw_map (hR n).aemeasurable_snd)) I) ?_
  filter_upwards [ae_restrict_of_ae hrc] with ω hω
  exact tendsto_pi_nhds.2 fun t ↦ hlim hω t

end MeasureTheory
