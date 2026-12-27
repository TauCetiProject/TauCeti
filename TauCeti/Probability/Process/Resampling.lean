/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.MeasurableSpace.Eval
public import TauCeti.Probability.Process.Filtration.Measurable
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.Stopping
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.Process.StoppedValue

/-!
# Resampling at the increments of a clock

Let `M` be a process with values in `ℕ`, the *clock*, measurable at every time, and let
`ξ 0, ξ 1, …` be independent random variables, the *marks*, independent of `M` and such that
`ξ 1, ξ 2, …` have the same law `ν`. The process `X t = ξ (M t)` keeps its value as long as the
clock does. If the paths of the clock are nondecreasing, then it takes the value of a new mark, not
used before, whenever the clock increases.

If `M r ≤ M s` almost surely for every `r ≤ s`, then on the event `M s < M t` the value `X t` has
law `ν` and is independent of the past of `X` up to time `s`
(`ProbabilityTheory.iIndepFun.hasLaw_restrict_comp_mark`).

If `K` is a random index independent of every mark `ξ (k + 1)`, then `f (ξ K)` is integrable as soon
as `f (ξ 0)` is integrable and `f` is integrable for `ν` (`MeasureTheory.Integrable.comp_mark`).

The case of a Poisson clock is in `TauCeti.Probability.Process.Poisson.Resampling`.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 4, Section 2.
-/

public section

open MeasureTheory ProbabilityTheory Set Function

namespace ProbabilityTheory

variable {Ω E ι : Type*} {𝒢 mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {M : ι → Ω → ℕ} {ξ : ℕ → Ω → E} {ν : Measure E}

/-- The information carried by the σ-algebra `𝒢`, in which the whole path of the clock is known, and
by the marks up to index `k`. -/
private noncomputable def clockMarks (h𝒢 : 𝒢 ≤ mΩ) (hξ : ∀ k, Measurable (ξ k)) :
    Filtration ℕ mΩ :=
  Filtration.const ℕ 𝒢 h𝒢 ⊔ Filtration.naturalOfMeasurable ξ hξ

private theorem clockMarks_apply (h𝒢 : 𝒢 ≤ mΩ) (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    clockMarks h𝒢 hξ k = 𝒢 ⊔ ⨆ i ∈ Iic k, .comap (ξ i) inferInstance := by
  simp only [clockMarks, Filtration.coeFn_sup, Pi.sup_apply, Filtration.const_apply,
    Filtration.naturalOfMeasurable_apply, mem_Iic]

/-- The mark of index `k + 1` is independent of the clock and of the marks up to index `k`. -/
private theorem indep_comap_mark_succ (hξ : ∀ k, Measurable (ξ k))
    (hind : iIndepFun ξ P) (h𝒢 : 𝒢 ≤ mΩ) (h𝒢ξ : Indep 𝒢 (⨆ k, .comap (ξ k) inferInstance) P)
    (k : ℕ) : Indep (.comap (ξ (k + 1)) inferInstance) (clockMarks h𝒢 hξ k) P := by
  have := hind.isProbabilityMeasure
  have hle (i : ℕ) : MeasurableSpace.comap (ξ i) inferInstance ≤ mΩ := (hξ i).comap_le
  have hmarks : Indep (⨆ i ∈ Iic k, .comap (ξ i) inferInstance)
      (.comap (ξ (k + 1)) inferInstance) P := by
    simpa using indep_iSup_of_disjoint hle hind.iIndep (S := Iic k) (T := {k + 1}) (by simp)
  have hclock : Indep 𝒢
      ((⨆ i ∈ Iic k, .comap (ξ i) inferInstance) ⊔ .comap (ξ (k + 1)) inferInstance) P :=
    indep_of_indep_of_le_right h𝒢ξ (sup_le (iSup₂_le fun i _ ↦ le_iSup_of_le i le_rfl)
      (le_iSup_of_le (k + 1) le_rfl))
  have hsup := hmarks.sup_left hclock (iSup₂_le fun i _ ↦ hle i) h𝒢 (hle _)
  rw [clockMarks_apply, sup_comm]
  exact hsup.symm

/-- The past of the process up to time `s` only depends, up to null sets, on the values
`ξ (min (M r) (M s))` for `r ≤ s`. On the event that the clock is at most `k` at time `s`, these
values only depend on the clock and on the marks up to index `k`. -/
private theorem exists_ae_eq_measurableSet_inter_clock_le [Preorder ι] (h𝒢 : 𝒢 ≤ mΩ)
    (hM : ∀ t, Measurable[𝒢] (M t)) (hξ : ∀ k, Measurable (ξ k))
    (hX : ∀ t, Measurable fun ω ↦ ξ (M t ω) ω) {s : ι} (hmono : ∀ r ≤ s, M r ≤ᵐ[P] M s) {A : Set Ω}
    (hA : MeasurableSet[Filtration.naturalOfMeasurable _ hX s] A) :
    ∃ A', A =ᵐ[P] A' ∧ ∀ k, MeasurableSet[clockMarks h𝒢 hξ k] (A' ∩ {ω | M s ω ≤ k}) := by
  let X' (ω : Ω) (r : Iic s) : E := ξ (min (M r ω) (M s ω)) ω
  have hle : Filtration.naturalOfMeasurable _ hX s ≤
      eventuallyMeasurableSpace (.comap X' inferInstance) (ae P) := by
    rw [Filtration.naturalOfMeasurable_apply]
    refine iSup₂_le fun r hr ↦ measurable_iff_comap_le.1 ?_
    have hX' : Measurable[.comap X' inferInstance] fun ω ↦ X' ω ⟨r, hr⟩ :=
      (measurable_pi_apply (⟨r, hr⟩ : Iic s)).comp (comap_measurable X')
    refine hX'.eventuallyMeasurable_of_eventuallyEq ?_
    filter_upwards [hmono r hr] with ω hω
    simp only [X', min_eq_left hω]
  obtain ⟨_, ⟨B, hB, rfl⟩, hAB⟩ := hle A hA
  refine ⟨X' ⁻¹' B, hAB, fun k ↦ ?_⟩
  have hset : X' ⁻¹' B ∩ {ω | M s ω ≤ k} =
      (fun ω (r : Iic s) ↦ ξ (min (min (M r ω) (M s ω)) k) ω) ⁻¹' B ∩ {ω | M s ω ≤ k} := by
    ext ω
    refine and_congr_left fun hω ↦ ?_
    have hr (r : Iic s) : min (min (M r ω) (M s ω)) k = min (M r ω) (M s ω) :=
      min_eq_left ((min_le_right _ _).trans hω)
    simp only [mem_preimage, hr, X']
  have hmark (i : ℕ) : Measurable[clockMarks h𝒢 hξ k] (ξ (min i k)) := by
    rw [measurable_iff_comap_le, clockMarks_apply]
    exact le_sup_of_le_right (le_iSup₂_of_le (min i k) (min_le_right i k) le_rfl)
  have hclock (r : ι) : Measurable[clockMarks h𝒢 hξ k] (M r) :=
    (hM r).mono (by rw [clockMarks_apply]; exact le_sup_left) le_rfl
  rw [hset]
  let : MeasurableSpace Ω := clockMarks h𝒢 hξ k
  refine MeasurableSet.inter (measurable_pi_iff.2 (fun r ↦ ?_) hB)
    (measurableSet_le (hclock s) measurable_const)
  exact (measurable_pi_iff.2 hmark).eval_index ((hclock r).min (hclock s))

/-- The version of `iIndepFun.hasLaw_restrict_comp_mark` for a clock whose path is known in a
σ-algebra `𝒢` which is independent of the marks. -/
private theorem hasLaw_restrict_comp_mark_of_indep [Preorder ι] (hind : iIndepFun ξ P)
    (hξ : ∀ k, Measurable (ξ k)) (h𝒢 : 𝒢 ≤ mΩ) (hM : ∀ t, Measurable[𝒢] (M t))
    (h𝒢ξ : Indep 𝒢 (⨆ k, .comap (ξ k) inferInstance) P) (hlaw : ∀ k, HasLaw (ξ (k + 1)) ν P)
    (hX : ∀ t, Measurable fun ω ↦ ξ (M t ω) ω) {s : ι} (hmono : ∀ r ≤ s, M r ≤ᵐ[P] M s) (t : ι)
    {A : Set Ω} (hA : MeasurableSet[Filtration.naturalOfMeasurable _ hX s] A) :
    HasLaw (fun ω ↦ ξ (M t ω) ω) (P (A ∩ {ω | M s ω < M t ω}) • ν)
      (P.restrict (A ∩ {ω | M s ω < M t ω})) := by
  have hclock (r : ι) (k : ℕ) : Measurable[clockMarks h𝒢 hξ k] (M r) :=
    (hM r).mono (by rw [clockMarks_apply]; exact le_sup_left) le_rfl
  obtain ⟨A', hAA', hA'⟩ := exists_ae_eq_measurableSet_inter_clock_le h𝒢 hM hξ hX hmono hA
  have hae : (A ∩ {ω | M s ω < M t ω} : Set Ω) =ᵐ[P] (A' ∩ {ω | M s ω < M t ω} : Set Ω) :=
    hAA'.inter .rfl
  rw [Measure.restrict_congr_set hae, measure_congr hae]
  -- `M t - 1` is a stopping time for the marks, and `X t` is the mark which follows it.
  have hτ : IsStoppingTime (clockMarks h𝒢 hξ) fun ω ↦ WithTop.some (M t ω - 1) := fun k ↦ by
    have hk := hclock t k
    let : MeasurableSpace Ω := clockMarks h𝒢 hξ k
    simpa only [WithTop.coe_le_coe, comp_apply] using measurableSet_le
      ((measurable_of_countable (fun j : ℕ ↦ j - 1)).comp hk) (measurable_const (a := k))
  have hB : MeasurableSet[hτ.measurableSpace] (A' ∩ {ω | M s ω < M t ω}) := by
    have hk (k : ℕ) : MeasurableSet[clockMarks h𝒢 hξ k] (A' ∩ {ω | M s ω < M t ω} ∩
        {ω | WithTop.some (M t ω - 1) ≤ WithTop.some k}) := by
      have hset : A' ∩ {ω | M s ω < M t ω} ∩ {ω | WithTop.some (M t ω - 1) ≤ WithTop.some k} =
          A' ∩ {ω | M s ω ≤ k} ∩ {ω | M s ω < M t ω} ∩
            {ω | WithTop.some (M t ω - 1) ≤ WithTop.some k} := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, WithTop.coe_le_coe]
        grind
      have hlt : MeasurableSet[clockMarks h𝒢 hξ k] {ω | M s ω < M t ω} := by
        have hs := hclock s k
        have ht := hclock t k
        let : MeasurableSpace Ω := clockMarks h𝒢 hξ k
        exact measurableSet_lt hs ht
      rw [hset]
      exact ((hA' k).inter hlt).inter (hτ k)
    have huniv : ⋃ k : ℕ, {ω | WithTop.some (M t ω - 1) ≤ WithTop.some k} = univ :=
      iUnion_eq_univ_iff.2 fun ω ↦ ⟨M t ω - 1, le_rfl (a := WithTop.some (M t ω - 1))⟩
    refine (hτ.measurableSet _).2 ⟨?_, hk⟩
    rw [← inter_univ (A' ∩ _), ← huniv, inter_iUnion]
    exact .iUnion fun k ↦ le_iSup (fun k ↦ clockMarks h𝒢 hξ k) k _ (hk k)
  have hstop := hτ.hasLaw_restrict_stoppedValue_of_countable_range (to_countable _) hlaw
    (indep_comap_mark_succ hξ hind h𝒢 h𝒢ξ) hB
  have htop : {ω | WithTop.some (M t ω - 1) ≠ ⊤} = univ := by simp
  rw [htop, inter_univ] at hstop
  refine hstop.congr ?_
  filter_upwards [ae_restrict_mem (hτ.measurableSpace_le _ hB)] with ω hω
  simp only [stoppedValue_coe, Nat.sub_add_cancel (Nat.one_le_of_lt hω.2)]

/-- **Resampling after an increment of the clock.** Let `X t = ξ (M t)`, where `M` is a process with
values in `ℕ`, the marks `ξ 0, ξ 1, …` are independent, and independent of `M`, and `ξ 1, ξ 2, …`
have law `ν`. If `M r ≤ M s` almost surely for every `r ≤ s`, then on the event `M s < M t` the
value `X t` has law `ν` and is independent of the past of `X` up to time `s`. For `t ≤ s` this event
is null and the statement is trivial. -/
theorem iIndepFun.hasLaw_restrict_comp_mark [Preorder ι] (hind : iIndepFun ξ P)
    (hξ : ∀ k, Measurable (ξ k)) (hM : ∀ t, Measurable (M t))
    (hMξ : IndepFun (fun ω t ↦ M t ω) (fun ω k ↦ ξ k ω) P)
    (hlaw : ∀ k, HasLaw (ξ (k + 1)) ν P) {s : ι} (hmono : ∀ r ≤ s, M r ≤ᵐ[P] M s) (t : ι)
    {A : Set Ω} (hA : MeasurableSet[Filtration.naturalOfMeasurable (fun t ω ↦ ξ (M t ω) ω)
      (fun t ↦ (measurable_pi_iff.2 hξ).eval_index (hM t)) s] A) :
    HasLaw (fun ω ↦ ξ (M t ω) ω) (P (A ∩ {ω | M s ω < M t ω}) • ν)
      (P.restrict (A ∩ {ω | M s ω < M t ω})) := by
  -- The σ-algebra generated by the path of the clock is independent of the marks.
  refine hasLaw_restrict_comp_mark_of_indep hind hξ (measurable_pi_iff.2 hM).comap_le
    (fun r ↦ (measurable_pi_apply r).comp (comap_measurable fun ω t ↦ M t ω)) ?_ hlaw _ hmono t hA
  rw [← MeasurableSpace.comap_process_pi]
  exact (IndepFun_iff_Indep _ _ _).1 hMξ

/-- Let `K` be a random index which is independent of every mark `ξ (k + 1)`, and let `ξ 1, ξ 2, …`
have law `ν`. If `f (ξ 0)` is integrable and `f` is integrable for `ν`, then `f (ξ K)` is
integrable. The marks need not be independent of each other, and `K` and `ξ 0` need not be
independent. -/
theorem _root_.MeasureTheory.Integrable.comp_mark {G : Type*} [TopologicalSpace G]
    [ESeminormedAddMonoid G] {f : E → G} (hf₀ : Integrable (fun ω ↦ f (ξ 0 ω)) P)
    (hfν : Integrable f ν) {K : Ω → ℕ}
    (hK : AEMeasurable K P) (hKξ : ∀ k, IndepFun K (ξ (k + 1)) P)
    (hlaw : ∀ k, HasLaw (ξ (k + 1)) ν P) : Integrable (fun ω ↦ f (ξ (K ω) ω)) P := by
  have hpred : Measurable fun k : ℕ ↦ k - 1 := measurable_of_countable _
  -- The mark of index `(K - 1) + 1` has law `ν`; it is the mark of index `K` unless `K = 0`.
  have hbind : HasLaw (fun ω ↦ ξ (K ω - 1 + 1) ω) ((P.map fun ω ↦ K ω - 1).bind fun _ ↦ ν) P :=
    (hasLaw_map (hpred.comp_aemeasurable hK)).eval_bind (Y := fun k ↦ ξ (k + 1))
      (ae_of_all _ fun k ↦ (hKξ k).comp hpred measurable_id) (ae_of_all _ hlaw)
  have hν : (P.map fun ω ↦ K ω - 1).bind (fun _ ↦ ν) = ν := by
    have huniv := ((IndepFun_iff_Indep _ _ _).1 (hKξ 0).symm).hasLaw_restrict (hlaw 0) .univ
    rw [Measure.bind_const, Measure.map_apply_of_aemeasurable (hpred.comp_aemeasurable' hK) .univ,
      preimage_univ, ← huniv.map_eq, Measure.restrict_univ, (hlaw 0).map_eq]
  rw [hν] at hbind
  classical
  refine (Integrable.piecewise (hK.nullMeasurableSet_preimage (measurableSet_singleton 0))
    hf₀.integrableOn (hbind.integrable_comp hfν).integrableOn).congr (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : K ω = 0
  · simp [hω]
  · simp [hω, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hω)]

end ProbabilityTheory
