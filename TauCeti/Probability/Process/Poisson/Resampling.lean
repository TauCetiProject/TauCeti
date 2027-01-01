/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.MeasurableSpace.Eval
public import TauCeti.Probability.Process.Filtration.Measurable
public import TauCeti.Probability.Process.Poisson.Filtered
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Process.Filtration.Natural
import TauCeti.Probability.Process.Resampling

/-!
# Resampling at the increments of a Poisson process

Let `M` be a Poisson process of rate `α` with values in `ℕ`, and let `ξ 0, ξ 1, …` be independent
random variables, the *marks*, independent of `M` and such that `ξ 1, ξ 2, …` have the same law `ν`.
The process `X t = ξ (M t)` takes the value of a new mark whenever `M` increases. The results on
such processes which hold for any clock `M` are in `TauCeti.Probability.Process.Resampling`.

For `s ≤ t`, the event `M s = M t` has probability `exp (-α (t - s))`. Hence, for every strongly
measurable function `f` with values in a real Banach space such that `f (ξ 0)` is integrable and `f`
is integrable for `ν`,

`E[f (X t) | X r, r ≤ s] = exp (-α (t - s)) f (X s) + (1 - exp (-α (t - s))) ∫ f dν`

almost surely (`TauCeti.Probability.IsFilteredPoissonProcess.condExp_comp_eval_index`). This is the
uniformization of a Markov process which is resampled from `ν` at rate `α` in every state. The new
value may be equal to the old one, so `α` is the rate of the resamplings and not of the changes of
state.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 4, Section 2.
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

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
theorem condExp_comp_eval_index {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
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
    hf₀.comp_eval_index hfν (hM t).aemeasurable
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
    have hν := (hind.hasLaw_restrict_eval_index hξ hM hMξ hlaw (hmono · s) t hA).integral_comp
      (f := f) hf.aestronglyMeasurable
    simp only [comp_def] at hν
    rw [setIntegral_congr_set hACc, hν, integral_smul_measure, ← measure_congr hACc,
      ← measureReal_def, hPA, probReal_compl_eq_one_sub (hcomap _ hC), hCP]
  simp only [Pi.add_apply]
  rw [← integral_inter_add_sdiff (hcomap _ hC) (hfX t).integrableOn, Set.sdiff_eq, hstay, hmove,
    integral_add ((hfX s).fun_smul _).integrableOn (integrable_const _), integral_smul,
    setIntegral_const, smul_smul]

end TauCeti.Probability.IsFilteredPoissonProcess
