/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.MeasureTheory.Integral.Prod.Norm
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.BrownianMotion.Integral.Energy.Localization
import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
import TauCeti.Probability.BrownianMotion.Integral.Ito.Stopping
import TauCeti.Probability.Process.Gronwall
import TauCeti.Probability.Process.StochasticInterval

/-!
# A Grönwall lemma for Itô processes

Let `Z t = ζ + ∫₀ᵗ β s ds + J t` almost surely for all `t ≤ T`, where `J` is an Itô integral of `K`
against a filtered pre-Brownian motion and `β` is jointly measurable. If `|β| ≤ L₁ |Z|` and
`|K| ≤ L₂ |Z|` almost everywhere on `(0, T]`, then
`E sup_(t ≤ T) |Z t|² ≤ 3 E|ζ|² exp ((3 T L₁² + 12 L₂²) T)`. The difference of two solutions of a
stochastic differential equation with Lipschitz coefficients is a process of this kind.

No moment of `Z`, `β` or `K` is assumed to be finite. The proof stops `J` when the square energy
`∫₀ᵗ K² ds` reaches an integer level. If `E|ζ|² < ∞`, as one may assume because the bound is
otherwise infinite, Grönwall's inequality along each path then shows that the second moments of the
stopped process are finite, and Grönwall's inequality for these moments gives a bound which does not
depend on the level.

## Main results

* `TauCeti.Probability.IsItoIntegral.lintegral_iSup_eNorm_sq_le_of_abs_le`: the estimate above.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.2.B, Theorem 2.5 and Problem 2.7.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W K J Z β : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ} {T L₁ L₂ : ℝ≥0}

/-- If the initial value and the integrand have finite energy, then so has the drift. -/
private theorem lintegral_drift_ne_top
    (hW : IsFilteredPreBrownianReal ℱ W P) (hJ : IsItoIntegral ℱ P W K J)
    (heq : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = ζ ω + (∫ s, β s ω ∂timeMeasure t) + J t ω)
    (hβ : ∀ᵐ p ∂(timeMeasure T).prod P, |β p.1 p.2| ≤ L₁ * |Z p.1 p.2|)
    (hKT : ∫⁻ p, ‖K p.1 p.2‖ₑ ^ 2 ∂(timeMeasure T).prod P ≠ ∞)
    (hζ : ∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P ≠ ∞) :
    ∫⁻ p, ‖β p.1 p.2‖ₑ ^ 2 ∂(timeMeasure T).prod P ≠ ∞ := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  set c : ℝ≥0∞ := 1 + ENNReal.ofReal (Real.exp (L₁ * T)) * (L₁ * T)
  have hsup : ∫⁻ ω, (⨆ s ≤ T, ‖ζ ω + J s ω‖ₑ) ^ 2 ∂P ≤
      3 * (∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P + 4 * ∫⁻ p, ‖K p.1 p.2‖ₑ ^ 2 ∂(timeMeasure T).prod P) := by
    simpa using hJ.lintegral_iSup_eNorm_add_integral_add_sq_le (ζ := ζ) (β := 0) hW T
      aemeasurable_const
  have hZc (t : ℝ≥0) (ht : t ≤ T) : ∫⁻ ω, ‖Z t ω‖ₑ ^ 2 ∂P ≤
      c ^ 2 * ∫⁻ ω, (⨆ s ≤ T, ‖ζ ω + J s ω‖ₑ) ^ 2 ∂P := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono_ae ?_
    filter_upwards [heq, Measure.ae_ae_snd_of_ae_prod _ _ hβ] with ω hω hβω
    rw [← mul_pow]
    gcongr
    exact eNorm_le_mul_iSup_eNorm_timeMeasure (j := fun s ↦ ζ ω + J s ω)
      (fun s hs ↦ by rw [hω s hs]; ring) hβω ht
  refine ne_top_of_le_ne_top ?_ ((lintegral_prod_eNorm_sq_le_of_norm_le_mul hβ).trans
    (mul_le_mul_right (lintegral_mono_ae ((ae_mem_Ioc_timeMeasure T).mono fun s hs ↦
      (hZc s hs.2).trans (mul_le_mul_right hsup _))) _))
  rw [lintegral_const, timeMeasure_univ]
  finiteness

/-- The maximal energy estimate for `Z` on `[0, t]`, with the constant of the horizon `T`. -/
private theorem lintegral_iSup_eNorm_sq_le_three_mul
    (hW : IsFilteredPreBrownianReal ℱ W P) (hJ : IsItoIntegral ℱ P W K J)
    (heq : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = ζ ω + (∫ s, β s ω ∂timeMeasure t) + J t ω)
    (hβm : AEMeasurable (Function.uncurry β) ((timeMeasure T).prod P)) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, (⨆ s ≤ t, ‖Z s ω‖ₑ) ^ 2 ∂P ≤
      3 * (∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P + T * ∫⁻ p, ‖β p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P +
        4 * ∫⁻ p, ‖K p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  calc ∫⁻ ω, (⨆ s ≤ t, ‖Z s ω‖ₑ) ^ 2 ∂P
      = ∫⁻ ω, (⨆ s ≤ t, ‖ζ ω + (∫ r, β r ω ∂timeMeasure s) + J s ω‖ₑ) ^ 2 ∂P := by
        refine lintegral_congr_ae (heq.mono fun ω hω ↦ ?_)
        exact congrArg (· ^ 2) (biSup_congr fun s hs ↦ by rw [hω s (hs.trans ht)])
    _ ≤ _ := hJ.lintegral_iSup_eNorm_add_integral_add_sq_le hW t
        (hβm.mono_measure (Measure.prod_mono (timeMeasure_mono ht) le_rfl))
    _ ≤ _ := by gcongr

/-- The Grönwall lemma for an integrand of finite energy. -/
private theorem lintegral_iSup_eNorm_sq_le_of_energy_ne_top
    (hW : IsFilteredPreBrownianReal ℱ W P) (hJ : IsItoIntegral ℱ P W K J)
    (heq : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = ζ ω + (∫ s, β s ω ∂timeMeasure t) + J t ω)
    (hβm : AEMeasurable (Function.uncurry β) ((timeMeasure T).prod P))
    (hβ : ∀ᵐ p ∂(timeMeasure T).prod P, |β p.1 p.2| ≤ L₁ * |Z p.1 p.2|)
    (hK : ∀ᵐ p ∂(timeMeasure T).prod P, |K p.1 p.2| ≤ L₂ * |Z p.1 p.2|)
    (hKT : ∫⁻ p, ‖K p.1 p.2‖ₑ ^ 2 ∂(timeMeasure T).prod P ≠ ∞) :
    ∫⁻ ω, (⨆ t ≤ T, ‖Z t ω‖ₑ) ^ 2 ∂P ≤ 3 * (∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P) *
      ENNReal.ofReal (Real.exp ((3 * T * L₁ ^ 2 + 12 * L₂ ^ 2) * T)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  set A := ∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P
  rcases eq_or_ne A ∞ with hA | hA
  · simp [hA, Real.exp_pos]
  have hmono {t : ℝ≥0} (ht : t ≤ T) : (timeMeasure t).prod P ≤ (timeMeasure T).prod P :=
    Measure.prod_mono (timeMeasure_mono ht) le_rfl
  -- The bound `φ t` for `E sup_(s ≤ t) |Z s|²` satisfies a Grönwall inequality.
  let φ : ℝ≥0 → ℝ≥0∞ := fun t ↦
    3 * (A + T * ∫⁻ p, ‖β p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P +
      4 * ∫⁻ p, ‖K p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P)
  have hφ : Monotone φ := fun s t hst ↦ by
    have := Measure.prod_mono (timeMeasure_mono hst) (le_refl P)
    dsimp only [φ]
    gcongr
  have hsup {t : ℝ≥0} (ht : t ≤ T) : ∫⁻ ω, (⨆ s ≤ t, ‖Z s ω‖ₑ) ^ 2 ∂P ≤ φ t :=
    lintegral_iSup_eNorm_sq_le_three_mul hW hJ heq hβm ht
  have hZ {t : ℝ≥0} (ht : t ≤ T) : ∫⁻ ω, ‖Z t ω‖ₑ ^ 2 ∂P ≤ φ t := by
    refine (lintegral_mono fun ω ↦ ?_).trans (hsup ht)
    gcongr
    exact le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖Z s ω‖ₑ) t le_rfl
  have hint {t : ℝ≥0} (ht : t ≤ T) : ∫⁻ s, ∫⁻ ω, ‖Z s ω‖ₑ ^ 2 ∂P ∂timeMeasure t ≤
      ∫⁻ s, φ s ∂timeMeasure t :=
    lintegral_mono_ae ((ae_mem_Ioc_timeMeasure t).mono fun s hs ↦ hZ (hs.2.trans ht))
  have hφT : φ T ≠ ∞ := by
    have hB := lintegral_drift_ne_top hW hJ heq hβ hKT hA
    dsimp only [φ]
    finiteness
  have hstep (t : ℝ≥0) (ht : t ≤ T) :
      φ t ≤ 3 * A + (3 * T * L₁ ^ 2 + 12 * L₂ ^ 2 : ℝ≥0) * ∫⁻ s, φ s ∂timeMeasure t := by
    calc φ t ≤ 3 * (A + T * (L₁ ^ 2 * ∫⁻ s, φ s ∂timeMeasure t) +
          4 * (L₂ ^ 2 * ∫⁻ s, φ s ∂timeMeasure t)) := by
          dsimp only [φ]
          gcongr
          · exact (lintegral_prod_eNorm_sq_le_of_norm_le_mul (f := β) (g := Z)
              (ae_mono (hmono ht) hβ)).trans
              (mul_le_mul_right (hint ht) _)
          · exact (lintegral_prod_eNorm_sq_le_of_norm_le_mul (f := K) (g := Z)
              (ae_mono (hmono ht) hK)).trans
              (mul_le_mul_right (hint ht) _)
      _ = _ := by push_cast; ring
  simpa using (hsup le_rfl).trans
    ((hφ.monotoneOn _).le_mul_exp_of_le_add_mul_lintegral_timeMeasure hφT hstep)

/-- The Grönwall lemma on the event that the energy of `K` has not reached the level `c` by
time `T`. -/
private theorem setLIntegral_iSup_eNorm_sq_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hJ : IsItoIntegral ℱ P W K J)
    (heq : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = ζ ω + (∫ s, β s ω ∂timeMeasure t) + J t ω)
    (hβm : AEMeasurable (Function.uncurry β) ((timeMeasure T).prod P))
    (hβ : ∀ᵐ p ∂(timeMeasure T).prod P, |β p.1 p.2| ≤ L₁ * |Z p.1 p.2|)
    (hK : ∀ᵐ p ∂(timeMeasure T).prod P, |K p.1 p.2| ≤ L₂ * |Z p.1 p.2|) (c : ℝ≥0) :
    ∫⁻ ω in {ω | (T : WithTop ℝ≥0) ≤ nnvolume.energyLocalizer K c ω},
        (⨆ t ≤ T, ‖Z t ω‖ₑ) ^ 2 ∂P ≤
      3 * (∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P) *
        ENNReal.ofReal (Real.exp ((3 * T * L₁ ^ 2 + 12 * L₂ ^ 2) * T)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hσ := hJ.isStronglyPredictable.isStoppingTime_energyLocalizer nnvolume c
  set σ := nnvolume.energyLocalizer K c
  have hV : BrownianIntegrable ℱ P fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then K t ω else 0 :=
    hJ.locallyBrownianIntegrable.brownianIntegrable_ite_le_energyLocalizer _
  have hM := hJ.stoppedProcess hW hσ
  set β' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then β t ω else 0
  set Z' : ℝ≥0 → Ω → ℝ := fun t ω ↦
    ζ ω + (∫ s, β' s ω ∂timeMeasure t) + MeasureTheory.stoppedProcess J σ t ω
  have hZ' : ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) ≤ σ ω → Z' t ω = Z t ω := by
    filter_upwards [heq] with ω hω t ht hσt
    have : ∫ s, β' s ω ∂timeMeasure t = ∫ s, β s ω ∂timeMeasure t :=
      integral_congr_ae ((ae_mem_Ioc_timeMeasure t).mono fun s hs ↦
        ite_eq_left ((WithTop.coe_le_coe.2 hs.2).trans hσt))
    simp only [Z', this, stoppedProcess_eq_of_le hσt, hω t ht]
  have hcut {f : ℝ≥0 → Ω → ℝ} {L : ℝ≥0}
      (hf : ∀ᵐ p ∂(timeMeasure T).prod P, |f p.1 p.2| ≤ L * |Z p.1 p.2|) :
      ∀ᵐ p ∂(timeMeasure T).prod P,
        |if (p.1 : WithTop ℝ≥0) ≤ σ p.2 then f p.1 p.2 else 0| ≤ L * |Z' p.1 p.2| := by
    filter_upwards [hf, ae_mem_Ioc_timeMeasure_prod P T,
      Measure.quasiMeasurePreserving_snd.ae hZ'] with p hp hpT hpZ
    split_ifs with hσt
    · rwa [hpZ p.1 hpT.2 hσt]
    · simp only [abs_zero]
      positivity
  have hset : MeasurableSet {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ σ p.2} :=
    ℱ.predictable_le_prod _ hσ.measurableSet_predictable_ge
  have hβ'm : AEMeasurable (Function.uncurry β') ((timeMeasure T).prod P) :=
    (hβm.indicator hset).congr (.of_forall fun p ↦ by
      simp only [β', indicator, Function.uncurry, mem_ofPred_eq]
      congr)
  refine le_trans ?_ (lintegral_iSup_eNorm_sq_le_of_energy_ne_top (Z := Z') (β := β') hW hM
    (.of_forall fun _ _ _ ↦ rfl) hβ'm (hcut hβ) (hcut hK) ?_)
  · refine (setLIntegral_mono_ae' ?_ ?_).trans (setLIntegral_le_lintegral _ _)
    · exact ℱ.le T _ (hσ.measurableSet_ge T)
    · filter_upwards [hZ'] with ω hω hσt
      exact (congrArg (· ^ 2) (biSup_congr fun t ht ↦ by
        rw [hω t ht ((WithTop.coe_le_coe.2 ht).trans hσt)])).ge
  · have h := hV.memLp_timeMeasure T
    exact (h.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 h).ne

/-- **Grönwall's lemma for Itô processes.** Suppose that almost surely
`Z t = ζ + ∫₀ᵗ β s ds + J t` for all `t ≤ T`, where `J` is an Itô integral of `K` against a filtered
pre-Brownian motion and `β` is jointly measurable. If `|β| ≤ L₁ |Z|` and `|K| ≤ L₂ |Z|` almost
everywhere on `(0, T]`, then
`E sup_(t ≤ T) |Z t|² ≤ 3 E|ζ|² exp ((3 T L₁² + 12 L₂²) T)`. The right-hand side may be infinite,
and no measurability of `Z` or `ζ` is assumed. -/
theorem IsItoIntegral.lintegral_iSup_eNorm_sq_le_of_abs_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hJ : IsItoIntegral ℱ P W K J)
    (heq : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = ζ ω + (∫ s, β s ω ∂timeMeasure t) + J t ω)
    (hβm : AEMeasurable (Function.uncurry β) ((timeMeasure T).prod P))
    (hβ : ∀ᵐ p ∂(timeMeasure T).prod P, |β p.1 p.2| ≤ L₁ * |Z p.1 p.2|)
    (hK : ∀ᵐ p ∂(timeMeasure T).prod P, |K p.1 p.2| ≤ L₂ * |Z p.1 p.2|) :
    ∫⁻ ω, (⨆ t ≤ T, ‖Z t ω‖ₑ) ^ 2 ∂P ≤ 3 * (∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P) *
      ENNReal.ofReal (Real.exp ((3 * T * L₁ ^ 2 + 12 * L₂ ^ 2) * T)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hloc := hJ.locallyBrownianIntegrable.isLocalizingSequence_energyLocalizer
  set σ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ nnvolume.energyLocalizer K ((n : ℝ≥0) + 1)
  have hU : ∀ᵐ ω ∂P, ω ∈ ⋃ n, {ω | (T : WithTop ℝ≥0) ≤ σ n ω} := by
    filter_upwards [hloc.tendsto_top] with ω hω
    obtain ⟨n, hn⟩ := ((WithTop.tendsto_nhds_top_iff _).1 hω T).exists
    exact mem_iUnion.2 ⟨n, hn.le⟩
  have hd : Directed (· ⊆ ·) fun n ↦ {ω | (T : WithTop ℝ≥0) ≤ σ n ω} :=
    Monotone.directed_le fun m n hmn ω hω ↦ le_trans (α := WithTop ℝ≥0) hω
      (nnvolume.monotone_energyLocalizer K ω (by gcongr))
  calc ∫⁻ ω, (⨆ t ≤ T, ‖Z t ω‖ₑ) ^ 2 ∂P
      = ∫⁻ ω in ⋃ n, {ω | (T : WithTop ℝ≥0) ≤ σ n ω}, (⨆ t ≤ T, ‖Z t ω‖ₑ) ^ 2 ∂P := by
        rw [Measure.restrict_eq_self_of_ae_mem hU]
    _ ≤ _ := by
        rw [setLIntegral_iUnion_of_directed _ hd]
        exact iSup_le fun n ↦ setLIntegral_iSup_eNorm_sq_le hW hJ heq hβm hβ hK _

end TauCeti.Probability
