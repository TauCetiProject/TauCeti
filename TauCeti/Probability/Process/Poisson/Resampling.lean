/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Filtration.Measurable
public import TauCeti.Probability.Process.Poisson.Filtered
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Independence.Stopping
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.Process.Filtration.Natural
import TauCeti.Probability.Process.StoppedValue

/-!
# Resampling at the jump times of a Poisson process

Let `M` be a natural-valued Poisson process of rate `α`, and let `ξ 0, ξ 1, …` be independent random
variables, independent of `M`, such that `ξ 1, ξ 2, …` have the same law `ν`. The process
`X t = ξ (M t)` starts from `ξ 0`, whose law is arbitrary, and draws a new value from `ν` at every
jump of `M`. This is the uniformization of the Markov process which jumps at rate `α` from every
state to a random state of law `ν`.

For `s ≤ t`, on the event that `M` jumps in `(s, t]`, the value `X t` has law `ν` and is independent
of the past of `X` up to time `s` (`IsFilteredPoissonProcess.hasLaw_restrict_comp_mark`). Hence, for
every strongly measurable function `f` such that `f (ξ 0)` is integrable and `f` is integrable for
`ν`,

`E[f (X t) | X r, r ≤ s] = exp (-α (t - s)) f (X s) + (1 - exp (-α (t - s))) ∫ f dν`

almost surely (`IsFilteredPoissonProcess.condExp_comp_mark`).

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 4, Section 2.
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TauCeti.Probability.IsFilteredPoissonProcess

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0} {M : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → E} {ν : Measure E}
  {G : Type*} [NormedAddCommGroup G]

/-- The mark selected by the value of a counting process at a fixed time is measurable. -/
theorem measurable_comp_mark (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hξ : ∀ k, Measurable (ξ k)) (t : ℝ≥0) : Measurable fun ω ↦ ξ (M t ω) ω :=
  (measurable_pi_iff.2 hξ).eval_index (h.measurable_eval_nat t)

/-- The information carried by the whole path of the clock and by the marks up to index `k`. -/
private noncomputable def clockMarks (ℱ : Filtration ℝ≥0 mΩ) (hξ : ∀ k, Measurable (ξ k)) :
    Filtration ℕ mΩ :=
  Filtration.const ℕ (⨆ t, ℱ t) (iSup_le ℱ.le) ⊔ Filtration.naturalOfMeasurable ξ hξ

private theorem clockMarks_apply (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    clockMarks ℱ hξ k = (⨆ t, ℱ t) ⊔ ⨆ i ∈ Iic k, .comap (ξ i) inferInstance := by
  simp only [clockMarks, Filtration.coeFn_sup, Pi.sup_apply, Filtration.const_apply,
    Filtration.naturalOfMeasurable_apply, mem_Iic]

private theorem measurable_clock (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hξ : ∀ k, Measurable (ξ k)) (t : ℝ≥0) (k : ℕ) : Measurable[clockMarks ℱ hξ k] (M t) := by
  rw [clockMarks_apply]
  exact (h.adapted_nat t).mono (le_sup_of_le_left (le_iSup (fun t ↦ ℱ t) t)) le_rfl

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

/-- The mark of index `k + 1` is independent of the clock and of the marks up to index `k`. -/
private theorem indep_comap_mark_succ (hξ : ∀ k, Measurable (ξ k))
    (hind : iIndepFun ξ P) (hℱξ : Indep (⨆ t, ℱ t) (⨆ k, .comap (ξ k) inferInstance) P) (k : ℕ) :
    Indep (.comap (ξ (k + 1)) inferInstance) (clockMarks ℱ hξ k) P := by
  have := hind.isProbabilityMeasure
  have hle (i : ℕ) : MeasurableSpace.comap (ξ i) inferInstance ≤ mΩ := (hξ i).comap_le
  have hmarks : Indep (⨆ i ∈ Iic k, .comap (ξ i) inferInstance)
      (.comap (ξ (k + 1)) inferInstance) P := by
    simpa using indep_iSup_of_disjoint hle hind.iIndep (S := Iic k) (T := {k + 1}) (by simp)
  have hclock : Indep (⨆ t, ℱ t)
      ((⨆ i ∈ Iic k, .comap (ξ i) inferInstance) ⊔ .comap (ξ (k + 1)) inferInstance) P :=
    indep_of_indep_of_le_right hℱξ (sup_le (iSup₂_le fun i _ ↦ le_iSup_of_le i le_rfl)
      (le_iSup_of_le (k + 1) le_rfl))
  have hsup := hmarks.sup_left hclock (iSup₂_le fun i _ ↦ hle i) (iSup_le ℱ.le) (hle _)
  rw [clockMarks_apply, sup_comm]
  exact hsup.symm

/-- The past of the process up to time `s` only depends, up to null sets, on the values
`ξ (min (M r) (M s))` for `r ≤ s`. On the event that the clock is at most `k` at time `s`, these
values only depend on the clock and on the marks up to index `k`. -/
private theorem exists_ae_eq_measurableSet_inter_clock_le
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P) (hξ : ∀ k, Measurable (ξ k))
    {s : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[Filtration.naturalOfMeasurable _ (h.measurable_comp_mark hξ) s] A) :
    ∃ A', A =ᵐ[P] A' ∧ ∀ k, MeasurableSet[clockMarks ℱ hξ k] (A' ∩ {ω | M s ω ≤ k}) := by
  let X' (ω : Ω) (r : Iic s) : E := ξ (min (M r ω) (M s ω)) ω
  have hle : Filtration.naturalOfMeasurable _ (h.measurable_comp_mark hξ) s ≤
      eventuallyMeasurableSpace (.comap X' inferInstance) (ae P) := by
    rw [Filtration.naturalOfMeasurable_apply]
    refine iSup₂_le fun r hr ↦ measurable_iff_comap_le.1 ?_
    have hX' : Measurable[.comap X' inferInstance] fun ω ↦ X' ω ⟨r, hr⟩ :=
      (measurable_pi_apply (⟨r, hr⟩ : Iic s)).comp (comap_measurable X')
    refine hX'.eventuallyMeasurable_of_eventuallyEq ?_
    filter_upwards [h.ae_le hr] with ω hω
    simp only [X', min_eq_left (Nat.cast_le.1 hω)]
  obtain ⟨_, ⟨B, hB, rfl⟩, hAB⟩ := hle A hA
  refine ⟨X' ⁻¹' B, hAB, fun k ↦ ?_⟩
  have hset : X' ⁻¹' B ∩ {ω | M s ω ≤ k} =
      (fun ω (r : Iic s) ↦ ξ (min (min (M r ω) (M s ω)) k) ω) ⁻¹' B ∩ {ω | M s ω ≤ k} := by
    ext ω
    refine and_congr_left fun hω ↦ ?_
    have hr (r : Iic s) : min (min (M r ω) (M s ω)) k = min (M r ω) (M s ω) :=
      min_eq_left ((min_le_right _ _).trans hω)
    simp only [mem_preimage, hr, X']
  have hmark (i : ℕ) : Measurable[clockMarks ℱ hξ k] (ξ (min i k)) := by
    rw [measurable_iff_comap_le, clockMarks_apply]
    exact le_sup_of_le_right (le_iSup₂_of_le (min i k) (min_le_right i k) le_rfl)
  have hclock (r : ℝ≥0) := h.measurable_clock hξ r k
  rw [hset]
  let : MeasurableSpace Ω := clockMarks ℱ hξ k
  refine MeasurableSet.inter (measurable_pi_iff.2 (fun r ↦ ?_) hB)
    (measurableSet_le (hclock s) measurable_const)
  exact (measurable_pi_iff.2 hmark).eval_index ((hclock r).min (hclock s))

/-- **Resampling after a jump.** Let `X t = ξ (M t)`, where `M` is a natural-valued Poisson process,
the marks `ξ 0, ξ 1, …` are independent, and independent of `M`, and `ξ 1, ξ 2, …` have law `ν`. On
the event that `M s < M t`, the value `X t` has law `ν` and is independent of the past of `X` up to
time `s`. For `t ≤ s` this event is null and the statement is trivial. -/
theorem hasLaw_restrict_comp_mark
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hξ : ∀ k, Measurable (ξ k)) (hind : iIndepFun ξ P)
    (hMξ : IndepFun (fun ω t ↦ M t ω) (fun ω k ↦ ξ k ω) P)
    (hlaw : ∀ k, HasLaw (ξ (k + 1)) ν P) {s t : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[Filtration.naturalOfMeasurable _ (h.measurable_comp_mark hξ) s] A) :
    HasLaw (fun ω ↦ ξ (M t ω) ω) (P (A ∩ {ω | M s ω < M t ω}) • ν)
      (P.restrict (A ∩ {ω | M s ω < M t ω})) := by
  have := h.isProbabilityMeasure
  have hN := h.natural fun t ↦ (h.measurable t).stronglyMeasurable
  set 𝒩 := Filtration.natural (fun t ω ↦ (M t ω : ℝ)) fun t ↦ (h.measurable t).stronglyMeasurable
  have hclock (r : ℝ≥0) (k : ℕ) := hN.measurable_clock hξ r k
  obtain ⟨A', hAA', hA'⟩ := hN.exists_ae_eq_measurableSet_inter_clock_le hξ hA
  have hae : (A ∩ {ω | M s ω < M t ω} : Set Ω) =ᵐ[P] (A' ∩ {ω | M s ω < M t ω} : Set Ω) :=
    hAA'.inter .rfl
  rw [Measure.restrict_congr_set hae, measure_congr hae]
  -- `M t - 1` is a stopping time for the marks, and `X t` is the mark which follows it.
  have hτ : IsStoppingTime (clockMarks 𝒩 hξ) fun ω ↦ WithTop.some (M t ω - 1) := fun k ↦ by
    have hk := hclock t k
    let : MeasurableSpace Ω := clockMarks 𝒩 hξ k
    simpa only [WithTop.coe_le_coe, comp_apply] using measurableSet_le
      ((measurable_of_countable (fun j : ℕ ↦ j - 1)).comp hk) (measurable_const (a := k))
  have hB : MeasurableSet[hτ.measurableSpace] (A' ∩ {ω | M s ω < M t ω}) := by
    have hk (k : ℕ) : MeasurableSet[clockMarks 𝒩 hξ k] (A' ∩ {ω | M s ω < M t ω} ∩
        {ω | WithTop.some (M t ω - 1) ≤ WithTop.some k}) := by
      have hset : A' ∩ {ω | M s ω < M t ω} ∩ {ω | WithTop.some (M t ω - 1) ≤ WithTop.some k} =
          A' ∩ {ω | M s ω ≤ k} ∩ {ω | M s ω < M t ω} ∩
            {ω | WithTop.some (M t ω - 1) ≤ WithTop.some k} := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, WithTop.coe_le_coe]
        grind
      have hlt : MeasurableSet[clockMarks 𝒩 hξ k] {ω | M s ω < M t ω} := by
        have hs := hclock s k
        have ht := hclock t k
        let : MeasurableSpace Ω := clockMarks 𝒩 hξ k
        exact measurableSet_lt hs ht
      rw [hset]
      exact ((hA' k).inter hlt).inter (hτ k)
    have huniv : ⋃ k : ℕ, {ω | WithTop.some (M t ω - 1) ≤ WithTop.some k} = univ :=
      iUnion_eq_univ_iff.2 fun ω ↦ ⟨M t ω - 1, le_rfl (a := WithTop.some (M t ω - 1))⟩
    refine (hτ.measurableSet _).2 ⟨?_, hk⟩
    rw [← inter_univ (A' ∩ _), ← huniv, inter_iUnion]
    exact .iUnion fun k ↦ le_iSup (fun k ↦ clockMarks 𝒩 hξ k) k _ (hk k)
  have hstop := hτ.hasLaw_restrict_stoppedValue_of_countable_range (to_countable _) hlaw
    (indep_comap_mark_succ hξ hind (h.indep_iSup_natural hMξ)) hB
  have htop : {ω | WithTop.some (M t ω - 1) ≠ ⊤} = univ := by simp
  rw [htop, inter_univ] at hstop
  refine hstop.congr ?_
  filter_upwards [ae_restrict_mem (hτ.measurableSpace_le _ hB)] with ω hω
  simp only [stoppedValue_coe, Nat.sub_add_cancel (Nat.one_le_of_lt hω.2)]

/-- The increment of the clock over `(s, t]` is independent of the past of the process up to time
`s`. -/
private theorem indep_comap_clock_sub
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P) (hξ : ∀ k, Measurable (ξ k))
    (hℱξ : Indep (⨆ t, ℱ t) (⨆ k, .comap (ξ k) inferInstance) P) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (.comap (fun ω ↦ (M t ω : ℝ) - M s ω) inferInstance)
      (Filtration.naturalOfMeasurable _ (h.measurable_comp_mark hξ) s) P := by
  have hle : ⨆ k, MeasurableSpace.comap (ξ k) inferInstance ≤ mΩ := iSup_le fun k ↦ (hξ k).comap_le
  have hN := h.sup_of_indep (𝒢 := Filtration.const ℝ≥0 _ hle) (by simpa using hℱξ)
  refine indep_of_indep_of_le_right (hN.indep_sub hst) ?_
  refine (Filtration.naturalOfMeasurable_le_iff _ _ _).2 (fun r ↦ ?_) s
  let : MeasurableSpace Ω := (ℱ ⊔ Filtration.const ℝ≥0 _ hle) r
  refine Measurable.eval_index (g := fun ω k ↦ ξ k ω) (measurable_pi_iff.2 fun k ↦ ?_)
    (hN.adapted_nat r)
  exact measurable_iff_comap_le.2 ((le_iSup (fun k ↦ MeasurableSpace.comap (ξ k) _) k).trans
    ((le_sup_right : Filtration.const ℝ≥0 _ hle ≤ _) r))

/-- Let the marks `ξ 0, ξ 1, …` be independent of `M`, and let `ξ 1, ξ 2, …` have law `ν`. If
`f (ξ 0)` is integrable and `f` is integrable for `ν`, then `f (ξ (M t))` is integrable for every
`t`. The marks need not be independent of each other. -/
theorem integrable_comp_mark (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hMξ : IndepFun (fun ω t ↦ M t ω) (fun ω k ↦ ξ k ω) P)
    (hlaw : ∀ k, HasLaw (ξ (k + 1)) ν P) {f : E → G} (hf₀ : Integrable (fun ω ↦ f (ξ 0 ω)) P)
    (hfν : Integrable f ν) (t : ℝ≥0) : Integrable (fun ω ↦ f (ξ (M t ω) ω)) P := by
  have := h.isProbabilityMeasure
  let B (k : ℕ) : Set Ω := {ω | M t ω = k}
  have hB (k : ℕ) : MeasurableSet (B k) := h.measurable_eval_nat t (measurableSet_singleton k)
  -- On the event `M t = k + 1`, the mark of index `k + 1` still has law `ν`.
  have hlawB (k : ℕ) : HasLaw (ξ (k + 1)) (P (B (k + 1)) • ν) (P.restrict (B (k + 1))) :=
    ((IndepFun_iff_Indep _ _ _).1
      (hMξ.symm.comp (measurable_pi_apply (k + 1)) (measurable_pi_apply t))).hasLaw_restrict
      (hlaw k) ⟨{k + 1}, measurableSet_singleton _, rfl⟩
  have hcongr (k : ℕ) : EqOn (fun ω ↦ f (ξ (M t ω) ω)) (fun ω ↦ f (ξ k ω)) (B k) :=
    fun ω (hω : M t ω = k) ↦ by simp only [hω]
  have hunion : ⋃ k, B k = univ := iUnion_eq_univ_iff.2 fun ω ↦ ⟨M t ω, rfl⟩
  rw [← integrableOn_univ, ← hunion]
  refine integrableOn_iUnion_of_summable_integral_norm (fun k ↦ ?_) ?_
  · refine IntegrableOn.congr_fun ?_ (hcongr k).symm (hB k)
    cases k with
    | zero => exact hf₀.integrableOn
    | succ k => exact (hlawB k).integrable_comp (hfν.smul_measure (measure_ne_top _ _))
  · rw [← summable_nat_add_iff 1]
    have hint (k : ℕ) : ∫ ω in B (k + 1), ‖f (ξ (M t ω) ω)‖ ∂P =
        P.real (B (k + 1)) * ∫ x, ‖f x‖ ∂ν := by
      rw [setIntegral_congr_fun (hB _) fun ω hω ↦ congrArg norm (hcongr _ hω), measureReal_def,
        ← smul_eq_mul, ← integral_smul_measure]
      exact (hlawB k).integral_comp (hfν.norm.aestronglyMeasurable.smul_measure _)
    simp only [hint]
    refine (summable_measure_toReal (fun k ↦ hB (k + 1)) fun i j hij ↦ ?_).mul_right _
    exact disjoint_left.2 fun ω (hi : M t ω = i + 1) (hj : M t ω = j + 1) ↦ hij (by lia)

/-- **The Markov property of a process resampled at the jumps of a Poisson process.** Let
`X t = ξ (M t)`, where `M` is a natural-valued Poisson process of rate `α`, the marks `ξ 0, ξ 1, …`
are independent, and independent of `M`, and `ξ 1, ξ 2, …` have law `ν`. For `s ≤ t` and `f`
strongly measurable, integrable for `ν` and such that `f (ξ 0)` is integrable, the conditional
expectation of `f (X t)` given the past of `X` up to time `s` is almost surely
`exp (-α (t - s)) f (X s) + (1 - exp (-α (t - s))) ∫ f dν`. -/
theorem condExp_comp_mark [NormedSpace ℝ G] [CompleteSpace G]
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hξ : ∀ k, Measurable (ξ k)) (hind : iIndepFun ξ P)
    (hMξ : IndepFun (fun ω t ↦ M t ω) (fun ω k ↦ ξ k ω) P)
    (hlaw : ∀ k, HasLaw (ξ (k + 1)) ν P) {f : E → G} (hf : StronglyMeasurable f)
    (hf₀ : Integrable (fun ω ↦ f (ξ 0 ω)) P) (hfν : Integrable f ν) {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ f (ξ (M t ω) ω) |
      Filtration.naturalOfMeasurable _ (h.measurable_comp_mark hξ) s] =ᵐ[P] fun ω ↦
      Real.exp (-(α * (t - s))) • f (ξ (M s ω) ω) +
        (1 - Real.exp (-(α * (t - s)))) • ∫ x, f x ∂ν := by
  have := h.isProbabilityMeasure
  have hX := h.measurable_comp_mark hξ
  set F := Filtration.naturalOfMeasurable _ hX
  have hFs : StronglyMeasurable[F s] fun ω ↦ f (ξ (M s ω) ω) :=
    hf.comp_measurable ((Filtration.naturalOfMeasurable_le_iff _ hX F).1 le_rfl s)
  have hfX := h.integrable_comp_mark hMξ hlaw hf₀ hfν
  have hcomap : MeasurableSpace.comap (fun ω ↦ (M t ω : ℝ) - M s ω) inferInstance ≤ mΩ :=
    ((h.measurable t).sub (h.measurable s)).comap_le
  -- The event `C` that the clock does not jump is independent of the past.
  let C : Set Ω := {ω | M t ω = M s ω}
  have hC : MeasurableSet[.comap (fun ω ↦ (M t ω : ℝ) - M s ω) inferInstance] C :=
    ⟨{0}, measurableSet_singleton _, by ext ω; simp [C, sub_eq_zero]⟩
  have hCind := (h.natural _).indep_comap_clock_sub hξ (h.indep_iSup_natural hMξ) hst
  have hCP : P.real C = Real.exp (-(α * (t - s))) := by
    simpa [C, sub_eq_zero] using h.measureReal_sub_eq_zero hst
  have hCc : Cᶜ =ᵐ[P] {ω | M s ω < M t ω} := by
    filter_upwards [h.ae_le hst] with ω hω
    exact (Nat.cast_le.1 hω).lt_iff_ne'.symm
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
    have hPA : P.real (A ∩ Cᶜ) = P.real A * (1 - Real.exp (-(α * (t - s)))) := by
      rw [measureReal_def, (Indep_iff _ _ _).1 hCind.symm A Cᶜ hA hC.compl, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def, probReal_compl_eq_one_sub (hcomap _ hC), hCP]
    have hACc : (A ∩ Cᶜ : Set Ω) =ᵐ[P] (A ∩ {ω | M s ω < M t ω} : Set Ω) := .inter .rfl hCc
    have hν := (h.hasLaw_restrict_comp_mark hξ hind hMξ hlaw (t := t) hA).integral_comp
      (f := f) hf.aestronglyMeasurable
    simp only [comp_def] at hν
    rw [setIntegral_congr_set hACc, hν, integral_smul_measure, ← measure_congr hACc,
      ← measureReal_def, hPA]
  simp only [Pi.add_apply]
  rw [← integral_inter_add_sdiff (hcomap _ hC) (hfX t).integrableOn, Set.sdiff_eq, hstay, hmove,
    integral_add ((hfX s).fun_smul _).integrableOn (integrable_const _), integral_smul,
    setIntegral_const, smul_smul]

end TauCeti.Probability.IsFilteredPoissonProcess
