/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.MeasurableSpace.Eval
public import TauCeti.Probability.Process.Filtration.Measurable
public import TauCeti.Probability.Process.Poisson.Filtered
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Independence.Stopping
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.Process.Filtration.Natural
import TauCeti.Probability.Process.StoppedValue

/-!
# Resampling at the increments of a counting process

Let `M` be a process with values in `ℕ`, the *clock*, measurable at every time, and let
`ξ 0, ξ 1, …` be independent random variables, the *marks*, independent of `M` and such that
`ξ 1, ξ 2, …` have the same law `ν`. The process `X t = ξ (M t)` keeps its value as long as the
clock does. If the paths of the clock are nondecreasing, then it takes the value of a new mark, not
used before, whenever the clock increases.

If `M r ≤ M s` almost surely for every `r ≤ s`, then on the event `M s < M t` the value `X t` has
law `ν` and is independent of the past of `X` up to time `s`
(`ProbabilityTheory.iIndepFun.hasLaw_restrict_comp_mark`). The clock need not be a Poisson process.

If `M` is a Poisson process of rate `α`, then `M s = M t` has probability `exp (-α (t - s))` for
`s ≤ t`. Hence, for every strongly measurable function `f` with values in a real Banach space such
that `f (ξ 0)` is integrable and `f` is integrable for `ν`,

`E[f (X t) | X r, r ≤ s] = exp (-α (t - s)) f (X s) + (1 - exp (-α (t - s))) ∫ f dν`

almost surely (`TauCeti.Probability.IsFilteredPoissonProcess.condExp_comp_mark`). This is the
uniformization of a Markov process which is resampled from `ν` at rate `α` in every state. The new
value may be equal to the old one, so `α` is the rate of the resamplings and not of the changes of
state.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 4, Section 2.
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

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
    ext B hB
    have hmul := (hKξ 0).measure_inter_preimage_eq_mul univ B .univ hB
    have hB' : P (ξ (0 + 1) ⁻¹' B) = ν B := (hlaw 0).measure_eq hB
    rw [preimage_univ, univ_inter, hB'] at hmul
    rw [Measure.bind_const, Measure.map_apply_of_aemeasurable (hpred.comp_aemeasurable' hK) .univ,
      preimage_univ, smul_apply, smul_eq_mul, ← hmul]
  rw [hν] at hbind
  classical
  refine (Integrable.piecewise (hK.nullMeasurableSet_preimage (measurableSet_singleton 0))
    hf₀.integrableOn (hbind.integrable_comp hfν).integrableOn).congr (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : K ω = 0
  · simp [hω]
  · simp [hω, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hω)]

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPoissonProcess

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0} {M : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → E} {ν : Measure E}

/-- If the marks are independent of the clock, then they are independent of its natural
filtration. -/
private theorem indep_iSup_natural
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hMξ : IndepFun (fun ω t ↦ M t ω) (fun ω k ↦ ξ k ω) P) :
    Indep (⨆ t, Filtration.natural (fun t ω ↦ (M t ω : ℝ))
      (fun t ↦ (h.measurable t).stronglyMeasurable) t) (⨆ k, .comap (ξ k) inferInstance) P := by
  have hcast : Measurable fun (x : ℝ≥0 → ℕ) t ↦ (x t : ℝ) :=
    measurable_pi_iff.2 fun t ↦ measurable_from_nat.comp (measurable_pi_apply t)
  rw [Filtration.iSup_natural_eq_comap, ← MeasurableSpace.comap_process_pi]
  exact (IndepFun_iff_Indep _ _ _).1 (hMξ.comp hcast measurable_id)

/-- The increment of the clock over `(s, t]` is independent of the past of the process up to time
`s`. -/
private theorem indep_comap_clock_sub
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P) (hξ : ∀ k, Measurable (ξ k))
    (hℱξ : Indep (⨆ t, ℱ t) (⨆ k, .comap (ξ k) inferInstance) P) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (.comap (fun ω ↦ (M t ω : ℝ) - M s ω) inferInstance)
      (Filtration.naturalOfMeasurable (fun t ω ↦ ξ (M t ω) ω)
        (fun t ↦ (measurable_pi_iff.2 hξ).eval_index (h.measurable_eval_nat t)) s) P := by
  have hle : ⨆ k, MeasurableSpace.comap (ξ k) inferInstance ≤ mΩ := iSup_le fun k ↦ (hξ k).comap_le
  have hN := h.sup_of_indep (𝒢 := Filtration.const ℝ≥0 _ hle) (by simpa using hℱξ)
  refine indep_of_indep_of_le_right (hN.indep_sub hst) ?_
  refine (Filtration.naturalOfMeasurable_le_iff _ _ _).2 (fun r ↦ ?_) s
  let : MeasurableSpace Ω := (ℱ ⊔ Filtration.const ℝ≥0 _ hle) r
  refine Measurable.eval_index (g := fun ω k ↦ ξ k ω) (measurable_pi_iff.2 fun k ↦ ?_)
    (hN.adapted_nat r)
  exact measurable_iff_comap_le.2 ((le_iSup (fun k ↦ MeasurableSpace.comap (ξ k) _) k).trans
    ((le_sup_right : Filtration.const ℝ≥0 _ hle ≤ _) r))

/-- **The Markov property of a process resampled at the increments of a Poisson process.** Let
`X t = ξ (M t)`, where `M` is a natural-valued Poisson process of rate `α`, the marks `ξ 0, ξ 1, …`
are independent, and independent of `M`, and `ξ 1, ξ 2, …` have law `ν`. For `s ≤ t` and a strongly
measurable function `f` with values in a real Banach space, integrable for `ν` and such that
`f (ξ 0)` is integrable, the conditional expectation of `f (X t)` given the past of `X` up to time
`s` is almost surely `exp (-α (t - s)) f (X s) + (1 - exp (-α (t - s))) ∫ f dν`. -/
theorem condExp_comp_mark {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hξ : ∀ k, Measurable (ξ k)) (hind : iIndepFun ξ P)
    (hMξ : IndepFun (fun ω t ↦ M t ω) (fun ω k ↦ ξ k ω) P)
    (hlaw : ∀ k, HasLaw (ξ (k + 1)) ν P) {f : E → G} (hf : StronglyMeasurable f)
    (hf₀ : Integrable (fun ω ↦ f (ξ 0 ω)) P) (hfν : Integrable f ν) {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ f (ξ (M t ω) ω) | Filtration.naturalOfMeasurable (fun t ω ↦ ξ (M t ω) ω)
      (fun t ↦ (measurable_pi_iff.2 hξ).eval_index (h.measurable_eval_nat t)) s] =ᵐ[P] fun ω ↦
      Real.exp (-(α * (t - s))) • f (ξ (M s ω) ω) +
        (1 - Real.exp (-(α * (t - s)))) • ∫ x, f x ∂ν := by
  have := h.isProbabilityMeasure
  have hM := h.measurable_eval_nat
  have hX (t : ℝ≥0) := (measurable_pi_iff.2 hξ).eval_index (hM t)
  set F := Filtration.naturalOfMeasurable _ hX
  have hFs : StronglyMeasurable[F s] fun ω ↦ f (ξ (M s ω) ω) :=
    hf.comp_measurable ((Filtration.naturalOfMeasurable_le_iff _ hX F).1 le_rfl s)
  have hfX (t : ℝ≥0) : Integrable (fun ω ↦ f (ξ (M t ω) ω)) P :=
    hf₀.comp_mark hfν (hM t).aemeasurable
      (fun k ↦ hMξ.comp (measurable_pi_apply t) (measurable_pi_apply (k + 1))) hlaw
  have hcomap : MeasurableSpace.comap (fun ω ↦ (M t ω : ℝ) - M s ω) inferInstance ≤ mΩ :=
    ((h.measurable t).sub (h.measurable s)).comap_le
  -- The event `C` that the clock is the same at times `s` and `t` is independent of the past.
  let C : Set Ω := {ω | M t ω = M s ω}
  have hC : MeasurableSet[.comap (fun ω ↦ (M t ω : ℝ) - M s ω) inferInstance] C :=
    ⟨{0}, measurableSet_singleton _, by ext ω; simp [C, sub_eq_zero]⟩
  have hCind := (h.natural _).indep_comap_clock_sub hξ (h.indep_iSup_natural hMξ) hst
  have hCP : P.real C = Real.exp (-(α * (t - s))) := by
    simpa [C, sub_eq_zero] using h.measureReal_sub_eq_zero hst
  have hmono (r u : ℝ≥0) (hru : r ≤ u) : M r ≤ᵐ[P] M u :=
    (h.ae_le hru).mono fun _ ↦ Nat.cast_le.1
  have hCc : Cᶜ =ᵐ[P] {ω | M s ω < M t ω} := (hmono s t hst).mono fun _ hω ↦ hω.lt_iff_ne'.symm
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hfX t)
    (fun _ _ _ ↦ (((hfX s).fun_smul _).add (integrable_const _)).integrableOn) (fun A hA _ ↦ ?_)
    ((hFs.const_smul _).add_const _).aestronglyMeasurable).symm
  have hAm := F.le s A hA
  have hstay : ∫ ω in A ∩ C, f (ξ (M t ω) ω) ∂P =
      Real.exp (-(α * (t - s))) • ∫ ω in A, f (ξ (M s ω) ω) ∂P := by
    calc ∫ ω in A ∩ C, f (ξ (M t ω) ω) ∂P
        = ∫ ω in A ∩ C, f (ξ (M s ω) ω) ∂P :=
          setIntegral_congr_fun (hAm.inter (hcomap _ hC)) fun ω ⟨_, (hω : M t ω = M s ω)⟩ ↦ by
            simp only [hω]
      _ = ∫ ω in C, A.indicator (fun ω ↦ f (ξ (M s ω) ω)) ω ∂P := by
          rw [setIntegral_indicator hAm, inter_comm]
      _ = Real.exp (-(α * (t - s))) • ∫ ω in A, f (ξ (M s ω) ω) ∂P := by
          rw [hCind.setIntegral_eq_smul_of_aestronglyMeasurable hcomap (F.le s) hC
            (hFs.indicator hA).aestronglyMeasurable, integral_indicator hAm, hCP]
  have hmove : ∫ ω in A ∩ Cᶜ, f (ξ (M t ω) ω) ∂P =
      (P.real A * (1 - Real.exp (-(α * (t - s))))) • ∫ x, f x ∂ν := by
    have hPA := congrArg ENNReal.toReal ((Indep_iff _ _ _).1 hCind.symm A Cᶜ hA hC.compl)
    simp only [ENNReal.toReal_mul, ← measureReal_def] at hPA
    have hACc : (A ∩ Cᶜ : Set Ω) =ᵐ[P] (A ∩ {ω | M s ω < M t ω} : Set Ω) := .inter .rfl hCc
    have hν := (hind.hasLaw_restrict_comp_mark hξ hM hMξ hlaw (hmono · s) t hA).integral_comp
      (f := f) hf.aestronglyMeasurable
    simp only [comp_def] at hν
    rw [setIntegral_congr_set hACc, hν, integral_smul_measure, ← measure_congr hACc,
      ← measureReal_def, hPA, probReal_compl_eq_one_sub (hcomap _ hC), hCP]
  simp only [Pi.add_apply]
  rw [← integral_inter_add_sdiff (hcomap _ hC) (hfX t).integrableOn, Set.sdiff_eq, hstay, hmove,
    integral_add ((hfX s).fun_smul _).integrableOn (integrable_const _), integral_smul,
    setIntegral_const, smul_smul]

end TauCeti.Probability.IsFilteredPoissonProcess
