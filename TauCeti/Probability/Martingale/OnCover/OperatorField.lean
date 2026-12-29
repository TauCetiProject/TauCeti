/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Apply
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField

/-!
# Pairing martingales on a cover with operator fields

Pairing a martingale on a cover (`TauCeti.MartingaleOnCover`) with an operator field whose orbits
are measurable at an earlier level gives the same integral at both levels, and increments are
orthogonal to such fields (`TauCeti.MartingaleOnCover.integral_clm_apply_eq`,
`TauCeti.MartingaleOnCover.integral_clm_apply_sub_eq_zero`). Only the pairing has to be
integrable. Both rest on pulling such a field through a relative conditional expectation
(`TauCeti.IsRelativeCondExp.clm_apply_of_forall`). The same pull-out shows that applying
predictable, essentially bounded operator fields to the increments of a martingale on a cover
indexed by `ℤ` gives the increments of another martingale on a cover
(`TauCeti.MartingaleOnCover.sum_Ioc_clm_apply_sub`). In particular, summing the increments of a
martingale on a cover over predictable events gives a martingale on a cover
(`TauCeti.MartingaleOnCover.sum_Ioc_indicator_sub`). For a constant field, the image of a
martingale on a cover under a continuous linear map is a martingale on a cover
(`TauCeti.MartingaleOnCover.continuousLinearMap_comp`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, §3.1.
-/

public section

open MeasureTheory

namespace TauCeti

namespace MartingaleOnCover

variable {Ω E F ι : Type*} [Preorder ι] {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ℱ : Filtration ι m} {f : ι → Ω → E} {i j : ι} {V : Ω → E →L[ℝ] F}

/-- The image of a martingale on a cover under a continuous linear map is a martingale on a
cover. -/
theorem continuousLinearMap_comp (hf : MartingaleOnCover f ℱ μ) (L : E →L[ℝ] F) :
    MartingaleOnCover (fun i ω ↦ L (f i ω)) ℱ μ where
  stronglyAdapted i := L.continuous.comp_stronglyMeasurable (hf.stronglyAdapted i)
  sigmaIntegrable _ _ hij := by
    simpa only [ContinuousLinearMap.id_apply] using
      (hf.sigmaIntegrable hij).bilin_of_aestronglyMeasurable_left (ℱ.le _)
        (.id ℝ (E →L[ℝ] F)) (aestronglyMeasurable_const (b := L))
  isRelativeCondExp _ _ hij := (hf.isRelativeCondExp hij).clm_apply_of_forall
    (hf.sigmaIntegrable hij) fun _ ↦ stronglyMeasurable_const

/-- **Testing against an earlier-measurable operator field.** If the orbits `ω ↦ V ω x` are
strongly measurable at level `i ≤ j` and `ω ↦ V ω (f j ω)` is integrable, then pairing `V` with
the levels `i` and `j` gives the same integral. The field need not be bounded or measurable for
the operator norm, and the levels need not be integrable. -/
theorem integral_clm_apply_eq (hf : MartingaleOnCover f ℱ μ) (hij : i ≤ j)
    (hV : ∀ x, StronglyMeasurable[ℱ i] fun ω ↦ V ω x)
    (hVf : Integrable (fun ω ↦ V ω (f j ω)) μ) :
    ∫ ω, V ω (f i ω) ∂μ = ∫ ω, V ω (f j ω) ∂μ := by
  by_cases hF : CompleteSpace F
  swap
  · simp only [integral_of_not_completeSpace hF]
  simpa only [setIntegral_univ] using
    ((hf.isRelativeCondExp hij).clm_apply_of_forall (hf.sigmaIntegrable hij) hV
      ).setIntegral_eq_of_integrableOn MeasurableSet.univ hVf.integrableOn

/-- **Orthogonality of increments to earlier-measurable operator fields.** If the orbits
`ω ↦ V ω x` are strongly measurable at level `i ≤ j` and `ω ↦ V ω (f j ω - f i ω)` is
integrable, then its integral vanishes. Neither level needs to be integrable. -/
theorem integral_clm_apply_sub_eq_zero (hf : MartingaleOnCover f ℱ μ) (hij : i ≤ j)
    (hV : ∀ x, StronglyMeasurable[ℱ i] fun ω ↦ V ω x)
    (hVf : Integrable (fun ω ↦ V ω (f j ω - f i ω)) μ) :
    ∫ ω, V ω (f j ω - f i ω) ∂μ = 0 := by
  by_cases hF : CompleteSpace F
  swap
  · simp only [integral_of_not_completeSpace hF]
  have h := ((hf.isRelativeCondExp_sub hij).clm_apply_of_forall
    ((hf.sigmaIntegrable hij).sub (hf.sigmaIntegrable le_rfl)) hV).setIntegral_eq_of_integrableOn
      MeasurableSet.univ hVf.integrableOn
  simpa only [setIntegral_univ, Pi.zero_apply, map_zero, integral_zero, Pi.sub_apply] using h.symm

/-- **Transforms by predictable operator fields.** Let `f` be a martingale on a cover indexed by
`ℤ` and let `k : ℤ`. If for each `j > k` the orbits `ω ↦ v j ω x` are strongly
`ℱ (j - 1)`-measurable and almost everywhere bounded by `L ‖x‖`, the sums
`∑_{k < j ≤ n} v j (f j - f (j - 1))`, started at time `k`, form a martingale on a cover. -/
theorem sum_Ioc_clm_apply_sub [CompleteSpace F] {ℱ : Filtration ℤ m} {f : ℤ → Ω → E}
    (hf : MartingaleOnCover f ℱ μ) (k : ℤ) {v : ℤ → Ω → E →L[ℝ] F}
    (hv : ∀ j, k < j → ∀ x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x) {L : ℝ}
    (hvL : ∀ j, k < j → ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ L * ‖x‖) :
    MartingaleOnCover (fun n ω ↦ ∑ j ∈ Finset.Ioc k n, v j ω (f j ω - f (j - 1) ω)) ℱ μ := by
  refine of_succ_sub (fun n ↦ ?_) (fun i n _ ↦ ?_) fun i ↦ ?_
  · refine Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_
    rw [Finset.mem_Ioc] at hj
    exact ((((hf.stronglyAdapted j).sub ((hf.stronglyAdapted (j - 1)).mono (ℱ.mono (by omega))))
      ).clm_apply_of_forall fun x ↦ (hv j hj.1 x).mono (ℱ.mono (by omega))).mono (ℱ.mono hj.2)
  · rw [← Finset.sum_fn]
    refine Finset.sum_induction _ (fun u ↦ SigmaIntegrable (ℱ i) u μ) (fun _ _ ↦ .add)
      ((integrable_zero Ω F μ).sigmaIntegrable) fun j hj ↦ ?_
    -- The cover on which the increment is integrable also works for its image.
    obtain ⟨A, hA, hAU, hAi⟩ := sigmaIntegrable_def.1
      ((sigmaIntegrable_of_forall_le hf.sigmaIntegrable i j).sub
        (sigmaIntegrable_of_forall_le hf.sigmaIntegrable i (j - 1)))
    have hkj := (Finset.mem_Ioc.1 hj).1
    exact sigmaIntegrable_def.2 ⟨A, hA, hAU, fun n ↦ memLp_one_iff_integrable.1 <|
      (memLp_one_iff_integrable.2 (hAi n)).clm_apply_of_forall
        (fun x ↦ ((hv j hkj x).mono (ℱ.le _)).aestronglyMeasurable.restrict)
        fun x ↦ ae_restrict_of_ae (hvL j hkj x)⟩
  · rw [Order.succ_eq_add_one]
    rcases lt_or_ge i k with hik | hki
    · -- Before time `k` the process vanishes.
      rw [Finset.Ioc_eq_empty (by omega), Finset.Ioc_eq_empty (by omega)]
      simp
    · rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hki]
      simp only [Finset.sum_insert (by simp : i + 1 ∉ Finset.Ioc k i), add_sub_cancel_right]
      have hvi (x : E) : StronglyMeasurable[ℱ i] fun ω ↦ v (i + 1) ω x := by
        have h := hv (i + 1) (by omega) x
        rwa [add_sub_cancel_right] at h
      have h := (hf.isRelativeCondExp_sub (Order.le_succ i)).clm_apply_of_forall
        ((hf.sigmaIntegrable (Order.le_succ i)).sub (hf.sigmaIntegrable le_rfl)) hvi
      convert h using 1 <;> ext ω <;> simp [Order.succ_eq_add_one]

/-- **Transform by predictable events.** Let `f` be a martingale on a cover indexed by `ℤ` and let
`k : ℤ`. If each event `C j` with `k < j` is `ℱ (j - 1)`-measurable, the sums
`∑_{k < j ≤ n} 1_{C j} (f j - f (j - 1))` of the increments of `f` over these events, started at
time `k`, form a martingale on a cover. Stopping and starting `f` at stopping times are special
cases. -/
theorem sum_Ioc_indicator_sub {ℱ : Filtration ℤ m} {f : ℤ → Ω → E}
    (hf : MartingaleOnCover f ℱ μ) (k : ℤ) {C : ℤ → Set Ω}
    (hC : ∀ j, k < j → MeasurableSet[ℱ (j - 1)] (C j)) :
    MartingaleOnCover (fun n ↦ ∑ j ∈ Finset.Ioc k n, (C j).indicator (f j - f (j - 1))) ℱ μ := by
  -- The indicator of `C j` acts as the operator field equal to the identity on `C j`.
  have h := hf.sum_Ioc_clm_apply_sub k
    (v := fun j ↦ (C j).indicator fun _ ↦ ContinuousLinearMap.id ℝ E) (L := 1)
    (fun j hj x ↦ by
      convert (stronglyMeasurable_const (b := x)).indicator (hC j hj) using 1
      ext ω
      by_cases hω : ω ∈ C j <;> simp [hω])
    fun j _ x ↦ .of_forall fun ω ↦ by by_cases hω : ω ∈ C j <;> simp [hω]
  convert h using 1
  ext n ω
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hω : ω ∈ C j <;> simp [hω]

end MartingaleOnCover

end TauCeti
