/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Process.StopIndicator
import TauCeti.Data.Set.Countable
import TauCeti.Probability.Process.AttainedMinimum
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Countable
import TauCeti.Probability.Process.HittingTime.Sampled
import TauCeti.Probability.Process.LocalProperty

/-!
# Countable-range level localizers on raw filtrations

For an adapted process with almost surely continuous paths, construct countable-range
stopping times which localize its centered norm. Each time lies between the first hits of
half its level and its full level, almost surely. Finite maxima make the times increasing, and
they exhaust every finite horizon. If moreover the paths almost surely take the same value at a
time as at any time it covers, then the times bound all centered stopped paths simultaneously.
Neither completeness nor right continuity of the filtration is assumed, and the initial
value needs no moment assumption.

The time index is any second-countable conditionally complete linear order with a least element and
the order topology, such as `ℝ≥0`, `ℕ` or a compact interval. On a densely ordered index no time
covers another one. In general, continuity together with equality of the values across covering
pairs says that the paths are càdlàg without jumps, the value before a jump being the value at the
predecessor if there is one. Without the second condition a path may jump over the level when it
first hits it.

The continuous-path level hits are comparison times only: they need not be stopping times
on a raw filtration. The actual stopping times are attained minima of hits along finitely many
sampling times, with infinity on exceptional paths where no minimum exists. Countable-range optional
sampling can therefore be applied without completing the filtration.

## Main results

* `MeasureTheory.StronglyAdapted.exists_countable_range_isStoppingTime_between_level_hits`
  constructs a stopping time with countable range between the hits of any two levels `a < C`.
* `MeasureTheory.StronglyAdapted.exists_isLocalizingSequence_countable_range_level`
  constructs a native localizing sequence with countable ranges and centered stopped-path bounds.
* `MeasureTheory.StronglyAdapted.exists_isLocalizingSequence_countable_range_norm_stopIndicator_le`
  constructs a localizing sequence with countable ranges along which the native stopped stages are
  bounded.
* `MeasureTheory.StronglyAdapted.exists_isLocalizingSequence_countable_range_norm_stopIndicator_le₂`
  does the same for two processes at once.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Chapter 1, §5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.StronglyAdapted

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {m : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
  {ℱ : Filtration ι m}

section Real

variable {X : ι → Ω → ℝ}

/-- There is a countable-range stopping time on the raw filtration which, almost surely,
lies between the continuous-path hits of two levels `a < C`, for instance `C / 2` and `C` if
`0 < C`. Path continuity is only almost sure; no stopping-time property of the comparison hits is
asserted. -/
theorem exists_countable_range_isStoppingTime_between_level_hits
    (hX : StronglyAdapted ℱ X) (hc : ∀ᵐ ω ∂P, Continuous (X · ω))
    {a C : ℝ} (haC : a < C) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime ℱ ρ ∧ (range ρ).Countable ∧
      ∀ᵐ ω ∂P, Function.hittingAfter (X · ω) (Ici a) ⊥ ≤ ρ ω ∧
        ρ ω ≤ Function.hittingAfter (X · ω) (Ici C) ⊥ := by
  have hXm (t : ι) : Measurable (X t) := (hX t).measurable.mono (ℱ.le t) le_rfl
  obtain ⟨θ, -, hθ, hθlim⟩ := exists_seq_strictMono_tendsto' haC
  obtain ⟨σ, hσ, hσeq⟩ := TauCeti.Probability.exists_measurable_eq_hittingAfter_Ici hXm C ⊥
  -- The process is above each lower level at the hit of `C`.
  have hlevel (j : ℕ) : ∀ᵐ ω ∂P, ∀ t : ι, σ ω = t → X t ω ∈ Ioi (θ j) := by
    filter_upwards [hc] with ω hω t ht
    have hhit := (hσeq ω hω).symm.trans ht
    obtain ⟨u, hu, _, huc⟩ := isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous
      hω.isRightContinuous (hhit.trans_ne WithTop.coe_ne_top)
    have hut : u = t := WithTop.coe_injective (hu.symm.trans hhit)
    exact (hθ j).2.trans_le (hut ▸ huc)
  -- Sample finely enough to detect the lower levels before that hit, up to summable errors.
  obtain ⟨F, hF⟩ := TauCeti.exists_tsum_measure_lt_sampledHit_ne_top (P := P.toFinite) hXm
    (by simpa only [ae_toFinite] using hc.mono fun ω hω ↦ hω.isLeftContinuous) hσ
    (fun _ ↦ isOpen_Ioi) (fun j ↦ by simpa only [ae_toFinite] using hlevel j)
  have hle (j : ℕ) (ω : Ω) : Function.hittingAfter (X · ω) (Ici (θ j)) ⊥ ≤
      TauCeti.sampledHit X (Ioi (θ j)) (F j) ω :=
    (Function.hittingAfter_set_antitone (X · ω) ⊥ Ioi_subset_Ici_self).trans
      (TauCeti.hittingAfter_le_sampledHit fun _ _ ↦ bot_le)
  obtain ⟨ρ, hρ, hcount, heq⟩ := TauCeti.exists_countable_range_isStoppingTime_ae_eq_iInf
    (P := P.toFinite) (c := σ)
    (fun j ↦ hX.adapted.isStoppingTime_sampledHit measurableSet_Ioi (F j))
    (fun j ↦ (TauCeti.finite_range_sampledHit X _ (F j)).countable)
    (by simpa only [ae_toFinite] using hc.mono fun ω hω ↦ (hσeq ω hω).symm ▸
      hω.tendsto_hittingAfter_Ici (fun j ↦ (hθ j).2.le) hθlim)
    (.of_forall fun ω j ↦ hle j ω) hF
  rw [ae_toFinite] at heq
  refine ⟨ρ, hρ, hcount, ?_⟩
  filter_upwards [hc, heq] with ω hω hρω
  refine ⟨?_, hρω.2.trans_eq (hσeq ω hω)⟩
  rw [hρω.1]
  exact le_iInf fun j ↦ (Function.hittingAfter_set_antitone (X · ω) ⊥
    (Ici_subset_Ici.mpr (hθ j).1.le)).trans (hle j ω)

private theorem exists_monotone_level_stopping_times
    (hX : StronglyAdapted ℱ X) (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    ∃ ρ : ℕ → Ω → WithTop ι,
      (∀ n, IsStoppingTime ℱ (ρ n)) ∧ (∀ n, (range (ρ n)).Countable) ∧
      (∀ ω, Monotone (ρ · ω)) ∧ ∀ᵐ ω ∂P, ∀ n : ℕ,
        Function.hittingAfter (X · ω) (Ici (((n : ℝ) + 1) / 2)) ⊥ ≤ ρ n ω ∧
          ρ n ω ≤ Function.hittingAfter (X · ω) (Ici ((n : ℝ) + 1)) ⊥ := by
  have hex (n : ℕ) := hX.exists_countable_range_isStoppingTime_between_level_hits hc
    (half_lt_self (by positivity : (0 : ℝ) < (n : ℝ) + 1))
  choose η hη hcount hbounds using hex
  let ρ (n : ℕ) (ω : Ω) := (Finset.range (n + 1)).sup (fun j ↦ η j ω)
  have hmono (ω : Ω) : Monotone (ρ · ω) := fun i j hij ↦
    Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hij 1))
  refine ⟨ρ, fun n ↦ (Finset.range (n + 1)).isStoppingTime_sup (fun j _ ↦ hη j),
    fun n ↦ (Finset.range (n + 1)).countable_range_sup (fun j _ ↦ hcount j), hmono, ?_⟩
  filter_upwards [ae_all_iff.mpr hbounds] with ω hω n
  refine ⟨(hω n).1.trans (Finset.le_sup (f := fun j ↦ η j ω)
    (Finset.mem_range.mpr (Nat.lt_succ_self n))), ?_⟩
  apply Finset.sup_le
  intro j hj
  have hjn : (j : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) 1
  exact (hω j).2.trans (Function.hittingAfter_set_antitone (X · ω) ⊥ (Ici_subset_Ici.mpr hjn))

end Real

variable {E : Type*} [NormedAddCommGroup E] {X : ι → Ω → E}

/-- Every strongly adapted process whose paths are almost surely continuous, with the same value
at a time as at any time it covers, has countable-range level localizers on its original filtration.
The times are pointwise increasing; on one common full-measure event they lie between the half-level
and full-level centered-norm hits and bound the entire centered stopped path. No integrability of
the initial value is needed. On a densely ordered index, the condition `hcov` on covering pairs is
void. -/
theorem exists_isLocalizingSequence_countable_range_level (hX : StronglyAdapted ℱ X)
    (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → X t ω = X s ω) :
    ∃ ρ : ℕ → Ω → WithTop ι, IsLocalizingSequence ℱ ρ P ∧
      (∀ n, (range (ρ n)).Countable) ∧ (∀ ω, Monotone (ρ · ω)) ∧
      ∀ᵐ ω ∂P, ∀ n : ℕ,
        (Function.hittingAfter (fun t ↦ ‖X t ω - X ⊥ ω‖) (Ici (((n : ℝ) + 1) / 2)) ⊥ ≤
          ρ n ω ∧ ρ n ω ≤
            Function.hittingAfter (fun t ↦ ‖X t ω - X ⊥ ω‖) (Ici ((n : ℝ) + 1)) ⊥) ∧
        ∀ t, ‖MeasureTheory.stoppedProcess X (ρ n) t ω - X ⊥ ω‖ ≤ (n : ℝ) + 1 := by
  let Y (t : ι) (ω : Ω) := ‖X t ω - X ⊥ ω‖
  have hY : StronglyAdapted ℱ Y := fun t ↦
    ((hX t).sub ((hX ⊥).mono (ℱ.mono bot_le))).norm
  have hcY : ∀ᵐ ω ∂P, Continuous (Y · ω) :=
    hc.mono fun ω hω ↦ (hω.sub continuous_const).norm
  obtain ⟨ρ, hρ, hcount, hmono, hb⟩ := exists_monotone_level_stopping_times hY hcY
  have hlevels : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / 2) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_div_const two_pos
  have hlim : ∀ᵐ ω ∂P, Tendsto (ρ · ω) atTop (𝓝 ⊤) := by
    filter_upwards [hcY, hb] with ω hω hbound
    exact tendsto_nhds_top_mono' (Function.tendsto_hittingAfter_Ici
      (fun t ↦ (isCompact_Icc.image hω).bddAbove) hlevels) fun n ↦ (hbound n).1
  refine ⟨ρ, ⟨⟨hρ, hlim⟩, Eventually.of_forall hmono⟩, hcount, hmono, ?_⟩
  filter_upwards [hcY, hcov, hb] with ω hω hcovω hbound n
  refine ⟨hbound n, stoppedProcess_mem (s := {x | ‖x - X ⊥ ω‖ ≤ (n : ℝ) + 1}) fun t ht ↦ ?_⟩
  exact hω.isLeftContinuous.le_of_le_hittingAfter_Ici_of_covBy
    (fun s t hst ↦ by simp only [Y, hcovω s t hst, le_refl]) bot_le
    (by simp only [Y, sub_self, norm_zero]; positivity) (ht.trans (hbound n).2)

/-- Every strongly adapted process whose paths are almost surely continuous, with the same value
at a time as at any time it covers, has a localizing sequence of countable-range stopping times
whose native stopped stages are bounded: outside one common null set, for all `n` and `t`, the stage
`stopIndicator (ρ n) X` is within `n + 1` of its initial value and has norm at most `2 * n + 1`.
No integrability of the initial value is needed, since the stages vanish where it is large. On a
densely ordered index, the condition `hcov` on covering pairs is void. -/
theorem exists_isLocalizingSequence_countable_range_norm_stopIndicator_le
    (hX : StronglyAdapted ℱ X) (hc : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → X t ω = X s ω) :
    ∃ ρ : ℕ → Ω → WithTop ι, IsLocalizingSequence ℱ ρ P ∧ (∀ n, (range (ρ n)).Countable) ∧
      ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ι),
        ‖stopIndicator (ρ n) X t ω - stopIndicator (ρ n) X ⊥ ω‖ ≤ (n : ℝ) + 1 ∧
          ‖stopIndicator (ρ n) X t ω‖ ≤ 2 * (n : ℝ) + 1 := by
  classical
  obtain ⟨η, hη, hcount, -, hbound⟩ := hX.exists_isLocalizingSequence_countable_range_level hc hcov
  let A (n : ℕ) := {ω | ‖X ⊥ ω‖ ≤ (n : ℝ)}
  have hA (n : ℕ) : MeasurableSet[ℱ ⊥] (A n) :=
    measurableSet_le (hX ⊥).norm.measurable measurable_const
  have hAmono : Monotone A := fun n k hnk ω (hω : _ ≤ _) ↦ hω.trans (Nat.cast_le.2 hnk)
  -- The initial cutoff is essential: stopping alone does not bound the initial value.
  refine ⟨fun n ↦ (A n).piecewise (η n) fun _ ↦ ⊥, hη.piecewise_bot hA hAmono (ae_of_all _ fun ω ↦
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖X ⊥ ω‖)), fun n ↦ ?_, ?_⟩
  · rw [range_piecewise]
    exact ((hcount n).mono (image_subset_range _ _)).union
      ((countable_singleton ⊥).mono (by simp))
  filter_upwards [hbound] with ω hb n t
  by_cases hω : ω ∈ A n
  · have hη' : (A n).piecewise (η n) (fun _ ↦ ⊥) ω = η n ω := piecewise_eq_of_mem _ _ _ hω
    simp only [stopIndicator_apply_congr hη' fun _ _ ↦ rfl, stopIndicator_eq_indicator,
      stoppedProcess_bot, indicator_apply]
    split_ifs
    · have h1 := (hb n).2 t
      have h2 := norm_add_le (MeasureTheory.stoppedProcess X (η n) t ω - X ⊥ ω) (X ⊥ ω)
      rw [sub_add_cancel] at h2
      have h3 : ‖X ⊥ ω‖ ≤ n := hω
      exact ⟨h1, by linarith⟩
    · simp only [sub_self, norm_zero]
      constructor <;> positivity
  · have hη' : (A n).piecewise (η n) (fun _ ↦ ⊥) ω = ⊥ := piecewise_eq_of_notMem _ _ _ hω
    simp only [stopIndicator_apply_of_eq_bot hη', sub_self, norm_zero]
    constructor <;> positivity

/-- Two strongly adapted processes whose paths are almost surely continuous, with the same value at
a time as at any time it covers, have a common localizing sequence of countable-range stopping times
along which the native stopped stages of both are bounded: outside one common null set, for all `n`
and `t`, the stages `stopIndicator (ρ n) X` and `stopIndicator (ρ n) Y` have norm at most
`2 * n + 1`. On a densely ordered index, the conditions on covering pairs are void. -/
theorem exists_isLocalizingSequence_countable_range_norm_stopIndicator_le₂ {F : Type*}
    [NormedAddCommGroup F] {Y : ι → Ω → F} (hX : StronglyAdapted ℱ X) (hY : StronglyAdapted ℱ Y)
    (hcX : ∀ᵐ ω ∂P, Continuous (X · ω)) (hcY : ∀ᵐ ω ∂P, Continuous (Y · ω))
    (hcovX : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → X t ω = X s ω)
    (hcovY : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → Y t ω = Y s ω) :
    ∃ ρ : ℕ → Ω → WithTop ι, IsLocalizingSequence ℱ ρ P ∧ (∀ n, (range (ρ n)).Countable) ∧
      ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ι), ‖stopIndicator (ρ n) X t ω‖ ≤ 2 * (n : ℝ) + 1 ∧
        ‖stopIndicator (ρ n) Y t ω‖ ≤ 2 * (n : ℝ) + 1 := by
  have hXY : StronglyAdapted ℱ fun t ω ↦ (X t ω, Y t ω) := fun t ↦ (hX t).prodMk (hY t)
  obtain ⟨ρ, hρ, hcount, hb⟩ :=
    hXY.exists_isLocalizingSequence_countable_range_norm_stopIndicator_le (P := P)
      (by filter_upwards [hcX, hcY] with ω h1 h2 using h1.prodMk h2)
      (by filter_upwards [hcovX, hcovY] with ω h1 h2 s t hst using
        Prod.ext (h1 s t hst) (h2 s t hst))
  refine ⟨ρ, hρ, hcount, hb.mono fun ω h n t ↦ ?_⟩
  simpa only [stopIndicator_comp₂ (ρ n) X Y Prod.mk rfl, norm_prod_le_iff] using (h n t).2

end MeasureTheory.StronglyAdapted
