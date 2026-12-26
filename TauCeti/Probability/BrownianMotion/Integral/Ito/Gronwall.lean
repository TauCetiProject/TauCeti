/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.BrownianMotion.Integral.Energy.Localization
import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
import TauCeti.Probability.BrownianMotion.Integral.Ito.Stopping
import TauCeti.Probability.Process.ContinuousAE
import TauCeti.Probability.Process.Gronwall
import TauCeti.Probability.Process.Version

/-!
# A Grönwall lemma for Itô processes

Let `Z t = ∫₀ᵗ β s ds + J t` almost surely for all `t`, where `J` is an Itô integral of `K` against
a filtered pre-Brownian motion. If on every horizon `|β| ≤ L |Z|` and `|K| ≤ L |Z|` almost
everywhere, then `Z` is indistinguishable from zero. The difference of two solutions of a stochastic
differential equation with Lipschitz coefficients is a process of this kind.

The process `Z` need not be adapted, continuous or have moments. Along each path, Grönwall's
inequality bounds `|Z t|` by `|J t| + C ∫₀ᵗ |J s| ds`, so the integrand `K` is controlled by its own
Itô integral. Stopping at the first time the square energy `∫₀ᵗ K² ds` reaches an integer level
makes the Itô isometry available. The second moment `E t` of the stopped integral then satisfies
`E t ≤ C * ∫₀ᵗ E s ds` on a fixed horizon, and Grönwall's inequality yields `E = 0`.

## Main results

* `TauCeti.Probability.IsItoIntegral.indist_zero_of_abs_le`: against a filtered pre-Brownian motion,
  an Itô process whose drift and integrand are dominated by the process itself is indistinguishable
  from zero.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.2.B, Theorem 2.5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W K J Z β : ℝ≥0 → Ω → ℝ}

/-- The squared form of the pathwise Grönwall bound, with a constant valid for all `t ≤ T`. -/
private theorem eNorm_sq_le_add_mul_lintegral {z j β : ℝ≥0 → ℝ}
    (heq : ∀ t, z t = (∫ s, β s ∂timeMeasure t) + j t) {L t T : ℝ≥0} (htT : t ≤ T)
    (hβ : ∀ᵐ s ∂timeMeasure t, |β s| ≤ L * |z s|) :
    ‖z t‖ₑ ^ 2 ≤ 2 * ‖j t‖ₑ ^ 2 +
      (2 * T * ((Real.exp (L * T)).toNNReal * L) ^ 2 : ℝ≥0) *
        ∫⁻ s, ‖j s‖ₑ ^ 2 ∂timeMeasure t := by
  set c : ℝ≥0 := (Real.exp (L * T)).toNNReal * L with hc
  have hz : ‖z t‖ₑ ≤ ‖j t‖ₑ + c * ∫⁻ s, ‖j s‖ₑ ∂timeMeasure t := by
    refine (eNorm_le_add_mul_lintegral_timeMeasure (fun s _ ↦ heq s) hβ).trans ?_
    rw [hc, ENNReal.coe_mul, mul_assoc, ENNReal.ofNNReal_toNNReal]
    gcongr
  have hcs : (∫⁻ s, ‖j s‖ₑ ∂timeMeasure t) ^ 2 ≤ (∫⁻ s, ‖j s‖ₑ ^ 2 ∂timeMeasure t) * T := by
    have h := rpow_lintegral_le_measure_univ_rpow_mul (μ := timeMeasure t) (u := fun s ↦ ‖j s‖ₑ)
      one_le_two
    norm_num at h
    rw [mul_comm]
    exact le_trans (by exact_mod_cast h) (by gcongr)
  calc ‖z t‖ₑ ^ 2 ≤ (‖j t‖ₑ + c * ∫⁻ s, ‖j s‖ₑ ∂timeMeasure t) ^ 2 := by gcongr
    _ ≤ 2 * (‖j t‖ₑ ^ 2 + (c * ∫⁻ s, ‖j s‖ₑ ∂timeMeasure t) ^ 2) := by
        have := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖j t‖ₑ
          (c * ∫⁻ s, ‖j s‖ₑ ∂timeMeasure t) one_le_two
        norm_num at this
        exact_mod_cast this
    _ ≤ 2 * (‖j t‖ₑ ^ 2 + c ^ 2 * ((∫⁻ s, ‖j s‖ₑ ^ 2 ∂timeMeasure t) * T)) := by
        rw [mul_pow]
        gcongr
    _ = _ := by push_cast; ring

/-- Against a filtered pre-Brownian motion, an Itô integral `J` of `K`, stopped at the time `σ` at
which the square energy of `K` reaches a level, vanishes at time `T` if the integrand
`1_{[0, σ]} K` is bounded on `(0, T]`, in square, by the stopped integral and its running square
energy. -/
private theorem stoppedProcess_energyLocalizer_ae_eq_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hJ : IsItoIntegral ℱ P W K J) {C C₁ C₂ T : ℝ≥0}
    (h : ∀ᵐ p ∂(timeMeasure T).prod P,
      ‖if (p.1 : WithTop ℝ≥0) ≤ nnvolume.energyLocalizer K C p.2 then K p.1 p.2 else 0‖ₑ ^ 2 ≤
        C₁ * ‖stoppedProcess J (nnvolume.energyLocalizer K C) p.1 p.2‖ₑ ^ 2 +
          C₂ * ∫⁻ r, ‖stoppedProcess J (nnvolume.energyLocalizer K C) r p.2‖ₑ ^ 2
            ∂timeMeasure p.1) :
    stoppedProcess J (nnvolume.energyLocalizer K C) T =ᵐ[P] 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hV := hJ.locallyBrownianIntegrable.brownianIntegrable_ite_le_energyLocalizer C
  have hM := hJ.stoppedProcess hW
    (hJ.isStronglyPredictable.isStoppingTime_energyLocalizer nnvolume C)
  set M := stoppedProcess J (nnvolume.energyLocalizer K C)
  set V : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if (t : WithTop ℝ≥0) ≤ nnvolume.energyLocalizer K C ω then K t ω else 0
  let E : ℝ≥0 → ℝ≥0∞ := fun t ↦ ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P
  have hVs := hV.isStronglyPredictable.mono ℱ.predictable_le_prod
  have hVm : Measurable fun p : ℝ≥0 × Ω ↦ ‖V p.1 p.2‖ₑ ^ 2 := hVs.measurable.eNorm.pow_const 2
  have hEV (t : ℝ≥0) : E t = ∫⁻ p, ‖V p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P := by
    calc E t = eLpNorm (M t) 2 P ^ 2 :=
          (eLpNorm_two_sq_eq_lintegral (hM.memLp hW hV t).aestronglyMeasurable).symm
      _ = eLpNorm (Function.uncurry V) 2 ((timeMeasure t).prod P) ^ 2 := by
          rw [hM.eLpNorm_eq hW hV t]
      _ = _ := eLpNorm_two_sq_eq_lintegral hVs.aestronglyMeasurable
  have hE : Monotone E := fun s t hst ↦ by
    rw [hEV, hEV]
    exact lintegral_mono' (Measure.prod_mono (timeMeasure_mono hst) le_rfl) le_rfl
  have hbound : ∀ᵐ s ∂timeMeasure T, ∫⁻ ω, ‖V s ω‖ₑ ^ 2 ∂P ≤ (C₁ + C₂ * T : ℝ≥0) * E s := by
    filter_upwards [Measure.ae_ae_of_ae_prod h, ae_mem_Ioc_timeMeasure T] with s hs hsT
    have hm : AEMeasurable (fun p : Ω × ℝ≥0 ↦ ‖M p.2 p.1‖ₑ ^ 2) (P.prod (timeMeasure s)) :=
      (aestronglyMeasurable_uncurry_of_ae_continuous (hM.aestronglyMeasurable hW.adapted)
        hM.ae_continuous _).prod_swap.eNorm.pow_const 2
    calc ∫⁻ ω, ‖V s ω‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, (C₁ * ‖M s ω‖ₑ ^ 2 + C₂ * ∫⁻ r, ‖M r ω‖ₑ ^ 2 ∂timeMeasure s) ∂P :=
          lintegral_mono_ae hs
      _ = C₁ * E s + C₂ * ∫⁻ r, E r ∂timeMeasure s := by
          rw [lintegral_add_right' _ (hm.lintegral_prod_right'.const_mul _),
            lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            lintegral_lintegral_swap hm]
      _ ≤ C₁ * E s + C₂ * (E s * T) := by
          gcongr
          refine (lintegral_mono_ae ((ae_mem_Ioc_timeMeasure s).mono fun r hr ↦ hE hr.2)).trans ?_
          rw [lintegral_const, timeMeasure_univ]
          gcongr
          exact hsT.2
      _ = _ := by push_cast; ring
  have hE0 : E T = 0 := by
    refine eq_zero_of_le_mul_lintegral_timeMeasure hE
      ((hM.memLp hW hV T).aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1
        (hM.memLp hW hV T)).ne (C := C₁ + C₂ * T) fun t ht ↦ ?_
    rw [hEV, lintegral_prod _ hVm.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact lintegral_mono_ae (ae_mono (timeMeasure_mono ht) hbound)
  filter_upwards [(lintegral_eq_zero_iff'
    ((hM.memLp hW hV T).aestronglyMeasurable.eNorm.pow_const 2)).1 hE0] with ω hω
  simpa using hω

/-- Under the hypotheses of the Grönwall lemma on the horizon `T`, the stopped integral part
vanishes at time `T`. -/
private theorem stoppedProcess_ae_eq_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hJ : IsItoIntegral ℱ P W K J)
    (heq : ∀ᵐ ω ∂P, ∀ t, Z t ω = (∫ s, β s ω ∂timeMeasure t) + J t ω) {T L₁ L₂ : ℝ≥0}
    (h₁ : ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasure T, |β s ω| ≤ L₁ * |Z s ω|)
    (h₂ : ∀ᵐ p ∂(timeMeasure T).prod P, |K p.1 p.2| ≤ L₂ * |Z p.1 p.2|)
    (c : ℝ≥0) : stoppedProcess J (nnvolume.energyLocalizer K c) T =ᵐ[P] 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  set C : ℝ≥0 := 2 * T * ((Real.exp (L₁ * T)).toNNReal * L₁) ^ 2
  refine stoppedProcess_energyLocalizer_ae_eq_zero hW hJ (C₁ := L₂ ^ 2 * 2) (C₂ := L₂ ^ 2 * C) ?_
  filter_upwards [h₂, ae_mem_Ioc_timeMeasure_prod P T,
    Measure.quasiMeasurePreserving_snd.ae (heq.and h₁)] with p hKp hpT ⟨hp, hβp⟩
  split_ifs with hpσ
  swap
  · simp
  have hstop : ∀ᵐ r ∂timeMeasure p.1,
      ‖stoppedProcess J (nnvolume.energyLocalizer K c) r p.2‖ₑ ^ 2 = ‖J r p.2‖ₑ ^ 2 :=
    (ae_mem_Ioc_timeMeasure p.1).mono fun r hr ↦ by
      rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 hr.2).trans hpσ)]
  rw [stoppedProcess_eq_of_le hpσ, lintegral_congr_ae hstop]
  calc ‖K p.1 p.2‖ₑ ^ 2 ≤ (L₂ * ‖Z p.1 p.2‖ₑ) ^ 2 := by
        gcongr
        simpa [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ← NNReal.coe_le_coe] using hKp
    _ ≤ L₂ ^ 2 * (2 * ‖J p.1 p.2‖ₑ ^ 2 + C * ∫⁻ r, ‖J r p.2‖ₑ ^ 2 ∂timeMeasure p.1) := by
        rw [mul_pow]
        gcongr
        exact eNorm_sq_le_add_mul_lintegral hp hpT.2 (ae_mono (timeMeasure_mono hpT.2) hβp)
    _ = _ := by push_cast; ring

/-- **Grönwall's lemma for Itô processes.** Suppose that almost surely `Z t = ∫₀ᵗ β s ds + J t` for
all `t`, where `J` is an Itô integral of `K` against a filtered pre-Brownian motion. If for every
horizon `T` there is a constant `L` with `|β| ≤ L |Z|` and `|K| ≤ L |Z|` almost everywhere on
`(0, T]`, then `Z` is indistinguishable from zero. Neither adaptedness, path continuity nor
integrability of `Z` is assumed. -/
theorem IsItoIntegral.indist_zero_of_abs_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hJ : IsItoIntegral ℱ P W K J)
    (heq : ∀ᵐ ω ∂P, ∀ t, Z t ω = (∫ s, β s ω ∂timeMeasure t) + J t ω)
    (hβ : ∀ T : ℝ≥0, ∃ L : ℝ≥0, ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasure T, |β s ω| ≤ L * |Z s ω|)
    (hK : ∀ T : ℝ≥0, ∃ L : ℝ≥0, ∀ᵐ p ∂(timeMeasure T).prod P, |K p.1 p.2| ≤ L * |Z p.1 p.2|) :
    Z ≡ᵐ[P] 0 := by
  have hloc := hJ.locallyBrownianIntegrable.isLocalizingSequence_energyLocalizer
  have hJT (T : ℝ≥0) : J T =ᵐ[P] 0 := by
    obtain ⟨L₁, h₁⟩ := hβ T
    obtain ⟨L₂, h₂⟩ := hK T
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦
      stoppedProcess_ae_eq_zero hW hJ heq h₁ h₂ ((n : ℝ≥0) + 1), hloc.tendsto_top] with ω hω hlim
    obtain ⟨n, hn⟩ := ((WithTop.tendsto_nhds_top_iff _).1 hlim T).exists
    simpa only [stoppedProcess_eq_of_le hn.le] using hω n
  have hJ0 : ∀ᵐ ω ∂P, ∀ t, J t ω = 0 :=
    indist_of_forall_ae_eq hJ.ae_continuous (.of_forall fun _ ↦ continuous_const) hJT
  choose L hL using fun n : ℕ ↦ hβ n
  filter_upwards [heq, hJ0, ae_all_iff.2 hL] with ω hω h0 hβω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  simpa [h0] using eNorm_le_add_mul_lintegral_timeMeasure (fun s _ ↦ hω s)
    (ae_mono (timeMeasure_mono hn) (hβω n))

end TauCeti.Probability
