/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.Martingale.Local.BurkholderDavisGundy
import TauCeti.Probability.Process.Gronwall

/-!
# Moments of the running maximum of an Itô integral

Let `I` be an Itô integral of `H` against a pre-Brownian motion relative to the filtration, and let
`C = 2 ^ ((p + 1) (p + 2) / 2)`. The Burkholder–Davis–Gundy inequality bounds the moments of the
running maximum of `I` by those of the energy of `H`,

`E sup_(s ≤ T) |I s| ^ p ≤ C E (∫₀ᵀ |H s|² ds) ^ (p / 2)` for `p ≥ 0`,

and by Hölder's inequality in time also by `C T ^ (p / 2 - 1) E ∫₀ᵀ |H s| ^ p ds` for `p ≥ 2`. All
expectations may be infinite.

If the integrand grows at most linearly with the running maximum of its own integral,
`|H s| ≤ a + L sup_(r ≤ s) |I r|`, as it does along the solutions of a stochastic differential
equation with coefficients of linear growth, then the moments of order `p ≥ 2` are finite and of the
order `T ^ (p / 2)`:

`E sup_(s ≤ T) |I s| ^ p ≤ C 2 ^ (p - 1) a ^ p T ^ (p / 2) exp (C 2 ^ (p - 1) L ^ p T ^ (p / 2))`.

The same order holds on a fixed interval for an Itô process `Z t = ∫₀ᵗ β s ds + I t` with `|β|` and
`|H|` at most `a + L |Z|`: `E sup_(s ≤ t) |Z s| ^ p ≤ C t ^ (p / 2)` for all `t ≤ T`. This is the
moment estimate for the displacement of a solution of a stochastic differential equation from a
deterministic starting point.

## Main results

* `TauCeti.Probability.IsItoIntegral.lintegral_iSup_eNorm_rpow_le`: the
  Burkholder–Davis–Gundy inequality.
* `TauCeti.Probability.IsItoIntegral.lintegral_iSup_eNorm_rpow_le_lintegral_prod`: the bound by the
  `p`-th moment of the integrand.
* `TauCeti.Probability.IsItoIntegral.lintegral_iSup_eNorm_rpow_le_of_le_add_mul_iSup`: the bound for
  integrands of linear growth.
* `TauCeti.Probability.IsItoIntegral.exists_lintegral_iSup_eNorm_rpow_le_of_le_add_mul`: the bound
  `C t ^ (p / 2)` for Itô processes whose drift and integrand grow at most linearly.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3.D and §5.2.B.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter IV, §4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability.IsItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W H I : ℝ≥0 → Ω → ℝ} {p : ℝ}

/-- **The Burkholder–Davis–Gundy inequality for Itô integrals.** For every Itô integral `I` of an
integrand `H` against a pre-Brownian motion relative to the filtration and every `p ≥ 0`,
`E sup_(s ≤ T) |I s| ^ p ≤ 2 ^ ((p + 1) (p + 2) / 2) E (∫_(0,T] |H s|² ds) ^ (p / 2)`. The
right-hand side may be infinite, and `I` need not be adapted. -/
theorem lintegral_iSup_eNorm_rpow_le (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hp : 0 ≤ p) (T : ℝ≥0) :
    ∫⁻ ω, (⨆ s ≤ T, ‖I s ω‖ₑ) ^ p ∂P ≤
      2 ^ ((p + 1) * (p + 2) / 2) *
        ∫⁻ ω, (∫⁻ s, ‖H s ω‖ₑ ^ 2 ∂timeMeasure T) ^ (p / 2) ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  -- Pass to a predictable version, which is a local martingale with bracket `∫ H²`.
  obtain ⟨V, hVp, hV, hVI⟩ := hI.exists_isStronglyPredictable_indist hW.adapted
  have hloc := hI.locallyBrownianIntegrable
  have h := Locally.lintegral_iSup_eNorm_rpow_le
    (hV.locally_martingale hW hVp.isStronglyProgressive) hV.ae_continuous
    (A := fun t ω ↦ ∫ s, H s ω ^ 2 ∂timeMeasure t)
    (by simpa only [Real.norm_eq_abs, sq_abs] using
      hV.locally_martingale_sq_sub hW hVp.isStronglyProgressive)
    (hloc.ae_monotone_integral_sq_timeMeasure.and hloc.ae_continuous_integral_sq_timeMeasure)
    hV.eval_zero_ae_eq_zero (.of_forall fun _ ↦ by simp) hp T
  refine (lintegral_congr_ae ?_).trans_le (h.trans_eq (congrArg _ (lintegral_congr_ae ?_)))
  · filter_upwards [hVI] with ω hω
    simp only [hω]
  · filter_upwards [hloc.ae_memLp_timeMeasure] with ω hω
    have he : ENNReal.ofReal (∫ s, H s ω ^ 2 ∂timeMeasure T) =
        ∫⁻ s, ‖H s ω‖ₑ ^ 2 ∂timeMeasure T := by
      simpa only [norm_pow, Real.norm_eq_abs, sq_abs, eNorm_pow] using
        ofReal_integral_norm_eq_lintegral_eNorm (hω T).integrable_sq
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num), he, ← ENNReal.rpow_mul]
    ring_nf

/-- For every Itô integral `I` of an integrand `H` against a pre-Brownian motion relative to the
filtration and every `p ≥ 2`,
`E sup_(s ≤ T) |I s| ^ p ≤ 2 ^ ((p + 1) (p + 2) / 2) T ^ (p / 2 - 1) E ∫_(0,T] |H s| ^ p ds`. The
right-hand side may be infinite for `T > 0`. -/
theorem lintegral_iSup_eNorm_rpow_le_lintegral_prod (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hp : 2 ≤ p) (T : ℝ≥0) :
    ∫⁻ ω, (⨆ s ≤ T, ‖I s ω‖ₑ) ^ p ∂P ≤
      2 ^ ((p + 1) * (p + 2) / 2) * ((T : ℝ≥0∞) ^ (p / 2 - 1) *
        ∫⁻ q, ‖H q.1 q.2‖ₑ ^ p ∂(timeMeasure T).prod P) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hm : AEMeasurable (fun q : ℝ≥0 × Ω ↦ ‖H q.1 q.2‖ₑ ^ p) ((timeMeasure T).prod P) :=
    ((hI.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.eNorm.pow_const
      p).aemeasurable
  refine (hI.lintegral_iSup_eNorm_rpow_le hW (by linarith) T).trans (mul_le_mul_right ?_ _)
  rw [lintegral_prod_symm _ hm, ← lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top)]
  refine lintegral_mono fun ω ↦ ?_
  have h := rpow_lintegral_le_measure_univ_rpow_mul (μ := timeMeasure T)
    (u := fun s ↦ ‖H s ω‖ₑ ^ 2) (r := p / 2) (by linarith)
  simpa only [timeMeasure_univ, ← ENNReal.rpow_natCast_mul, Nat.cast_ofNat,
    mul_div_cancel₀ p (two_ne_zero' ℝ)] using h

/-- The `p`-th moment of an integrand of linear growth in terms of the moments of the running
maximum. -/
private theorem lintegral_prod_rpow_le_of_le_add_mul_iSup [IsProbabilityMeasure P] (hp : 1 ≤ p)
    {T a L : ℝ≥0}
    (hH : ∀ᵐ q ∂(timeMeasure T).prod P, ‖H q.1 q.2‖ₑ ≤ a + L * ⨆ r ≤ q.1, ‖I r q.2‖ₑ) :
    ∫⁻ q, ‖H q.1 q.2‖ₑ ^ p ∂(timeMeasure T).prod P ≤
      2 ^ (p - 1) * ((a : ℝ≥0∞) ^ p * T + (L : ℝ≥0∞) ^ p *
        ∫⁻ s, ∫⁻ ω, (⨆ r ≤ s, ‖I r ω‖ₑ) ^ p ∂P ∂timeMeasure T) := by
  have hp0 : 0 ≤ p := by linarith
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hL : (L : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.coe_ne_top
  calc ∫⁻ q, ‖H q.1 q.2‖ₑ ^ p ∂(timeMeasure T).prod P
      ≤ ∫⁻ q, 2 ^ (p - 1) * ((a : ℝ≥0∞) ^ p +
          (L : ℝ≥0∞) ^ p * (⨆ r ≤ q.1, ‖I r q.2‖ₑ) ^ p) ∂(timeMeasure T).prod P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hH] with q hq
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
        exact (ENNReal.rpow_le_rpow hq hp0).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
    _ ≤ ∫⁻ s, ∫⁻ ω, 2 ^ (p - 1) * ((a : ℝ≥0∞) ^ p +
          (L : ℝ≥0∞) ^ p * (⨆ r ≤ s, ‖I r ω‖ₑ) ^ p) ∂P ∂timeMeasure T := lintegral_prod_le _
    _ = _ := by
        simp only [lintegral_const_mul' _ _ h2, lintegral_const_mul' _ _ hL,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          timeMeasure_univ]

/-- The bound for integrands of linear growth when the moment of the running maximum is finite. -/
private theorem lintegral_iSup_eNorm_rpow_le_of_ne_top (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hp : 2 ≤ p) {T a L : ℝ≥0}
    (hH : ∀ᵐ q ∂(timeMeasure T).prod P, ‖H q.1 q.2‖ₑ ≤ a + L * ⨆ r ≤ q.1, ‖I r q.2‖ₑ)
    (hfin : ∫⁻ ω, (⨆ s ≤ T, ‖I s ω‖ₑ) ^ p ∂P ≠ ∞) :
    ∫⁻ ω, (⨆ s ≤ T, ‖I s ω‖ₑ) ^ p ∂P ≤
      (2 ^ ((p + 1) * (p + 2) / 2) * 2 ^ (p - 1) * a ^ p * T ^ (p / 2) : ℝ≥0) *
        ENNReal.ofReal (Real.exp
          (2 ^ ((p + 1) * (p + 2) / 2) * 2 ^ (p - 1) * L ^ p * T ^ (p / 2))) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 ≤ p := by linarith
  -- The moment `φ t` of the running maximum up to `t` satisfies a Grönwall inequality.
  let φ : ℝ≥0 → ℝ≥0∞ := fun t ↦ ∫⁻ ω, (⨆ s ≤ t, ‖I s ω‖ₑ) ^ p ∂P
  have hφ : Monotone φ := fun s t hst ↦ lintegral_mono fun ω ↦
    ENNReal.rpow_le_rpow (biSup_mono fun r hr ↦ hr.trans hst) hp0
  let k : ℝ≥0 := 2 ^ ((p + 1) * (p + 2) / 2) * 2 ^ (p - 1)
  have hstep (t : ℝ≥0) (ht : t ≤ T) :
      φ t ≤ (k * a ^ p * T ^ (p / 2) : ℝ≥0) +
        (k * L ^ p * T ^ (p / 2 - 1) : ℝ≥0) * ∫⁻ s, φ s ∂timeMeasure t := by
    have hTp : (T : ℝ≥0∞) ^ (p / 2) = (T : ℝ≥0∞) ^ (p / 2 - 1) * T := by
      conv_rhs => rw [← ENNReal.rpow_one (T : ℝ≥0∞), ← ENNReal.rpow_mul, one_mul]
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
    calc φ t ≤ 2 ^ ((p + 1) * (p + 2) / 2) * ((t : ℝ≥0∞) ^ (p / 2 - 1) *
          ∫⁻ q, ‖H q.1 q.2‖ₑ ^ p ∂(timeMeasure t).prod P) :=
          hI.lintegral_iSup_eNorm_rpow_le_lintegral_prod hW hp t
      _ ≤ 2 ^ ((p + 1) * (p + 2) / 2) * ((T : ℝ≥0∞) ^ (p / 2 - 1) * (2 ^ (p - 1) *
          ((a : ℝ≥0∞) ^ p * T + (L : ℝ≥0∞) ^ p * ∫⁻ s, φ s ∂timeMeasure t))) := by
          gcongr
          · linarith
          · refine (lintegral_prod_rpow_le_of_le_add_mul_iSup (by linarith)
              (ae_mono (Measure.prod_mono (timeMeasure_mono ht) le_rfl) hH)).trans ?_
            gcongr
      _ = _ := by
          simp only [k, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp0,
            ENNReal.coe_rpow_of_nonneg _ (show 0 ≤ p - 1 by linarith),
            ENNReal.coe_rpow_of_nonneg _ (show 0 ≤ p / 2 - 1 by linarith),
            ENNReal.coe_rpow_of_nonneg _ (show 0 ≤ p / 2 by linarith),
            ENNReal.coe_rpow_of_nonneg _ (show 0 ≤ (p + 1) * (p + 2) / 2 by positivity),
            ENNReal.coe_ofNat, hTp]
          ring
  have h := (hφ.monotoneOn _).le_mul_exp_of_le_add_mul_lintegral_timeMeasure hfin hstep
  have hexp : ((k * L ^ p * T ^ (p / 2 - 1) : ℝ≥0) : ℝ) * T =
      2 ^ ((p + 1) * (p + 2) / 2) * 2 ^ (p - 1) * L ^ p * T ^ (p / 2) := by
    rcases eq_or_ne T 0 with rfl | hT
    · rw [NNReal.coe_zero, Real.zero_rpow (by linarith)]
      simp
    · simp only [k, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat]
      rw [Real.rpow_sub_one (NNReal.coe_ne_zero.2 hT)]
      field_simp [NNReal.coe_ne_zero.2 hT]
  rwa [hexp] at h

/-- The bound for integrands of linear growth on the event that the energy of `H` has not reached
the level `c` by time `T`. -/
private theorem setLIntegral_iSup_eNorm_rpow_le (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hp : 2 ≤ p) {T a L : ℝ≥0}
    (hH : ∀ᵐ q ∂(timeMeasure T).prod P, ‖H q.1 q.2‖ₑ ≤ a + L * ⨆ r ≤ q.1, ‖I r q.2‖ₑ) (c : ℝ≥0) :
    ∫⁻ ω in {ω | (T : WithTop ℝ≥0) ≤ nnvolume.energyLocalizer H c ω},
        (⨆ s ≤ T, ‖I s ω‖ₑ) ^ p ∂P ≤
      (2 ^ ((p + 1) * (p + 2) / 2) * 2 ^ (p - 1) * a ^ p * T ^ (p / 2) : ℝ≥0) *
        ENNReal.ofReal (Real.exp
          (2 ^ ((p + 1) * (p + 2) / 2) * 2 ^ (p - 1) * L ^ p * T ^ (p / 2))) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 ≤ p := by linarith
  have hσ := hI.isStronglyPredictable.isStoppingTime_energyLocalizer nnvolume c
  have hV := hI.stoppedProcess hW hσ
  have hsup {t : ℝ≥0} {ω : Ω} (ht : (t : WithTop ℝ≥0) ≤ nnvolume.energyLocalizer H c ω) :
      ⨆ s ≤ t, ‖MeasureTheory.stoppedProcess I (nnvolume.energyLocalizer H c) s ω‖ₑ =
        ⨆ s ≤ t, ‖I s ω‖ₑ :=
    biSup_congr fun s hs ↦ by
      rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 hs).trans ht)]
  refine le_trans ?_ (hV.lintegral_iSup_eNorm_rpow_le_of_ne_top hW hp (hH.mono fun q hq ↦ ?_) ?_)
  · refine (setLIntegral_mono_ae' (ℱ.le T _ (hσ.measurableSet_ge T))
      (.of_forall fun ω hω ↦ ?_)).trans (setLIntegral_le_lintegral _ _)
    rw [hsup hω]
  · split_ifs with hq'
    · rwa [hsup hq']
    · simp
  · -- The energy of the stopped integrand is at most `c`.
    refine ne_top_of_le_ne_top ?_ (hV.lintegral_iSup_eNorm_rpow_le hW hp0 T)
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp))
      (ne_top_of_le_ne_top (b := ∫⁻ _, (c : ℝ≥0∞) ^ (p / 2) ∂P) ?_ (lintegral_mono_ae ?_))
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top
    · filter_upwards [hI.locallyBrownianIntegrable.ae_accumulatedEnergy_lt_top] with ω hω
      refine ENNReal.rpow_le_rpow ?_ (by linarith)
      simpa only [timeMeasure_eq_nnvolume_restrict, nnvolume.finiteEnergyCutoff_of_lt_top (hω _)]
        using nnvolume.setLIntegral_enorm_sq_ite_le_energyLocalizer_le H c T ω

/-- **Moments of Itô integrals with integrands of linear growth.** Let `I` be an Itô integral of `H`
against a pre-Brownian motion relative to the filtration, and suppose that
`|H s| ≤ a + L sup_(r ≤ s) |I r|` almost everywhere on `(0, T]`. Then for every `p ≥ 2`, with
`C = 2 ^ ((p + 1) (p + 2) / 2) 2 ^ (p - 1)`,
`E sup_(s ≤ T) |I s| ^ p ≤ C a ^ p T ^ (p / 2) exp (C L ^ p T ^ (p / 2))`. No moment of `I` or `H`
is assumed to be finite. -/
theorem lintegral_iSup_eNorm_rpow_le_of_le_add_mul_iSup (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hp : 2 ≤ p) {T a L : ℝ≥0}
    (hH : ∀ᵐ q ∂(timeMeasure T).prod P, ‖H q.1 q.2‖ₑ ≤ a + L * ⨆ r ≤ q.1, ‖I r q.2‖ₑ) :
    ∫⁻ ω, (⨆ s ≤ T, ‖I s ω‖ₑ) ^ p ∂P ≤
      (2 ^ ((p + 1) * (p + 2) / 2) * 2 ^ (p - 1) * a ^ p * T ^ (p / 2) : ℝ≥0) *
        ENNReal.ofReal (Real.exp
          (2 ^ ((p + 1) * (p + 2) / 2) * 2 ^ (p - 1) * L ^ p * T ^ (p / 2))) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [hI.locallyBrownianIntegrable.lintegral_eq_iSup_setLIntegral_energyLocalizer T]
  exact iSup_le fun n ↦ hI.setLIntegral_iSup_eNorm_rpow_le hW hp hH _

/-- The bound for integrands of linear growth with one constant for all times up to `T`. -/
private theorem exists_lintegral_iSup_eNorm_rpow_le (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hp : 2 ≤ p) {T a L : ℝ≥0}
    (hH : ∀ᵐ q ∂(timeMeasure T).prod P, ‖H q.1 q.2‖ₑ ≤ a + L * ⨆ r ≤ q.1, ‖I r q.2‖ₑ) :
    ∃ C : ℝ≥0, ∀ t ≤ T, ∫⁻ ω, (⨆ s ≤ t, ‖I s ω‖ₑ) ^ p ∂P ≤ C * (t : ℝ≥0∞) ^ (p / 2) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let k : ℝ≥0 := 2 ^ ((p + 1) * (p + 2) / 2) * 2 ^ (p - 1)
  refine ⟨k * a ^ p * (Real.exp (k * L ^ p * T ^ (p / 2))).toNNReal, fun t ht ↦ ?_⟩
  refine (hI.lintegral_iSup_eNorm_rpow_le_of_le_add_mul_iSup hW hp
    (ae_mono (Measure.prod_mono (timeMeasure_mono ht) le_rfl) hH)).trans ?_
  calc _ ≤ ((k * a ^ p * t ^ (p / 2) : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (k * L ^ p * T ^ (p / 2))) := by
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
        simp only [k, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat]
        gcongr
    _ = _ := by
        rw [ENNReal.coe_mul _ (t ^ (p / 2)), ENNReal.coe_mul _ (Real.toNNReal _),
          ENNReal.coe_rpow_of_nonneg _ (by linarith), ENNReal.ofReal]
        ring

/-- An Itô process whose drift grows at most linearly is controlled along almost every path by the
running maximum of its stochastic integral. -/
private theorem ae_forall_eNorm_le_mul_iSup_add {Z β : ℝ≥0 → Ω → ℝ} {T a L : ℝ≥0}
    (heq : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = (∫ s, β s ω ∂timeMeasure t) + I t ω)
    (hβ : ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasure T, |β s ω| ≤ a + L * |Z s ω|) :
    ∃ κ : ℝ≥0, ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ s ≤ t,
      ‖Z s ω‖ₑ ≤ κ * ((⨆ r ≤ t, ‖I r ω‖ₑ) + t) := by
  let e : ℝ≥0 := (Real.exp (L * T)).toNNReal
  refine ⟨1 + e * (L * T) + e * a, ?_⟩
  filter_upwards [heq, hβ] with ω hω hβω t ht s hs
  have he : ENNReal.ofReal (Real.exp (L * t)) ≤ e := ENNReal.ofReal_le_ofReal (by gcongr)
  calc ‖Z s ω‖ₑ ≤ (1 + ENNReal.ofReal (Real.exp (L * t)) * (L * t)) * (⨆ r ≤ t, ‖I r ω‖ₑ) +
        ENNReal.ofReal (Real.exp (L * t)) * (a * t) :=
        eNorm_le_mul_iSup_eNorm_timeMeasure (fun r hr ↦ hω r (hr.trans ht))
          (ae_mono (timeMeasure_mono ht) hβω) hs
    _ ≤ (1 + e * (L * T) + e * a) * (⨆ r ≤ t, ‖I r ω‖ₑ) +
        (1 + e * (L * T) + e * a) * t := by
        rw [← mul_assoc _ (a : ℝ≥0∞)]
        gcongr ?_ * _ + ?_ * _
        · exact le_add_right (by gcongr)
        · exact le_add_left (by gcongr)
    _ = _ := by
        simp only [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_mul]
        ring

/-- The bound `C t ^ (p / 2)` for Itô processes of linear growth, for `p ≥ 2`. -/
private theorem exists_lintegral_iSup_eNorm_rpow_le_of_le_add_mul_of_two_le {Z β : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral ℱ P W H I) (hW : IsFilteredPreBrownianReal ℱ W P) (hp : 2 ≤ p)
    {T a L : ℝ≥0} (heq : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = (∫ s, β s ω ∂timeMeasure t) + I t ω)
    (hβ : ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasure T, |β s ω| ≤ a + L * |Z s ω|)
    (hH : ∀ᵐ q ∂(timeMeasure T).prod P, |H q.1 q.2| ≤ a + L * |Z q.1 q.2|) :
    ∃ C : ℝ≥0, ∀ t ≤ T, ∫⁻ ω, (⨆ s ≤ t, ‖Z s ω‖ₑ) ^ p ∂P ≤ C * (t : ℝ≥0∞) ^ (p / 2) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨κ, hZ⟩ := ae_forall_eNorm_le_mul_iSup_add heq hβ
  have hH' : ∀ᵐ q ∂(timeMeasure T).prod P,
      ‖H q.1 q.2‖ₑ ≤ (a + L * κ * T : ℝ≥0) + (L * κ : ℝ≥0) * ⨆ r ≤ q.1, ‖I r q.2‖ₑ := by
    filter_upwards [hH, ae_mem_Ioc_timeMeasure_prod P T,
      Measure.quasiMeasurePreserving_snd.ae hZ] with q hq hqT hqZ
    calc ‖H q.1 q.2‖ₑ ≤ a + L * ‖Z q.1 q.2‖ₑ := by
          simp only [eNorm_eq_nnNorm]
          exact_mod_cast hq
      _ ≤ a + L * (κ * ((⨆ r ≤ q.1, ‖I r q.2‖ₑ) + T)) := by
          gcongr
          refine (hqZ q.1 hqT.2 q.1 le_rfl).trans ?_
          gcongr
          exact hqT.2
      _ = _ := by
          simp only [ENNReal.coe_add, ENNReal.coe_mul]
          ring
  obtain ⟨C, hC⟩ := hI.exists_lintegral_iSup_eNorm_rpow_le hW hp hH'
  refine ⟨2 ^ (p - 1) * κ ^ p * (C + T ^ (p / 2)), fun t ht ↦ ?_⟩
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) * (κ : ℝ≥0∞) ^ p ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
      (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.coe_ne_top)
  calc ∫⁻ ω, (⨆ s ≤ t, ‖Z s ω‖ₑ) ^ p ∂P
      ≤ ∫⁻ ω, 2 ^ (p - 1) * (κ : ℝ≥0∞) ^ p *
          ((⨆ r ≤ t, ‖I r ω‖ₑ) ^ p + (t : ℝ≥0∞) ^ p) ∂P := by
        refine lintegral_mono_ae (hZ.mono fun ω hω ↦ ?_)
        rw [mul_comm (2 ^ (p - 1)), mul_assoc]
        refine (ENNReal.rpow_le_rpow (iSup₂_le (hω t ht)) hp0).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
        gcongr
        exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith)
    _ = 2 ^ (p - 1) * (κ : ℝ≥0∞) ^ p * (∫⁻ ω, (⨆ r ≤ t, ‖I r ω‖ₑ) ^ p ∂P +
          (t : ℝ≥0∞) ^ (p / 2) * (t : ℝ≥0∞) ^ (p / 2)) := by
        rw [lintegral_const_mul' _ _ h2, lintegral_add_right _ measurable_const, lintegral_const,
          measure_univ, mul_one, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith),
          add_halves]
    _ ≤ 2 ^ (p - 1) * (κ : ℝ≥0∞) ^ p * (C * (t : ℝ≥0∞) ^ (p / 2) +
          (T : ℝ≥0∞) ^ (p / 2) * (t : ℝ≥0∞) ^ (p / 2)) := by
        gcongr
        exact hC t ht
    _ = _ := by
        simp only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_rpow_of_nonneg _ hp0,
          ENNReal.coe_rpow_of_nonneg _ (show 0 ≤ p - 1 by linarith),
          ENNReal.coe_rpow_of_nonneg _ (show 0 ≤ p / 2 by linarith), ENNReal.coe_ofNat]
        ring

/-- **Moments of Itô processes with coefficients of linear growth.** Suppose that almost surely
`Z t = ∫₀ᵗ β s ds + I t` for all `t ≤ T`, where `I` is an Itô integral of `H` against a pre-Brownian
motion relative to the filtration, and that `|β| ≤ a + L |Z|` and `|H| ≤ a + L |Z|` almost
everywhere up to `T`. Then for every `p ≥ 0` there is a constant `C` with
`E sup_(s ≤ t) |Z s| ^ p ≤ C t ^ (p / 2)` for all `t ≤ T`. The processes `Z` and `β` need not be
measurable. -/
theorem exists_lintegral_iSup_eNorm_rpow_le_of_le_add_mul {Z β : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral ℱ P W H I) (hW : IsFilteredPreBrownianReal ℱ W P) (hp : 0 ≤ p)
    {T a L : ℝ≥0} (heq : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = (∫ s, β s ω ∂timeMeasure t) + I t ω)
    (hβ : ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasure T, |β s ω| ≤ a + L * |Z s ω|)
    (hH : ∀ᵐ q ∂(timeMeasure T).prod P, |H q.1 q.2| ≤ a + L * |Z q.1 q.2|) :
    ∃ C : ℝ≥0, ∀ t ≤ T, ∫⁻ ω, (⨆ s ≤ t, ‖Z s ω‖ₑ) ^ p ∂P ≤ C * (t : ℝ≥0∞) ^ (p / 2) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases le_total 2 p with hp2 | hp2
  · exact hI.exists_lintegral_iSup_eNorm_rpow_le_of_le_add_mul_of_two_le hW hp2 heq hβ hH
  -- For `p ≤ 2`, use `S ^ p ≤ t ^ (p / 2) (1 + S ^ 2 / t)`.
  obtain ⟨C, hC⟩ :=
    hI.exists_lintegral_iSup_eNorm_rpow_le_of_le_add_mul_of_two_le hW le_rfl heq hβ hH
  refine ⟨1 + C, fun t ht ↦ ?_⟩
  have hp' : 0 ≤ p / 2 := by linarith
  rcases eq_or_ne t 0 with rfl | ht0
  · have h0 : ∀ᵐ ω ∂P, (⨆ s ≤ (0 : ℝ≥0), ‖Z s ω‖ₑ) ^ p = 0 ^ (p / 2) := by
      filter_upwards [heq, hI.eval_zero_ae_eq_zero] with ω hω hIω
      have hZ0 : Z 0 ω = 0 := by simpa [hIω] using hω 0 zero_le
      rcases hp.eq_or_lt with rfl | hp0
      · simp
      · simp [hZ0, hp0, half_pos hp0]
    rw [lintegral_congr_ae h0, lintegral_const, measure_univ, mul_one, ENNReal.coe_zero]
    exact le_mul_of_one_le_left zero_le (by simp)
  have ht0' : (t : ℝ≥0∞) ≠ 0 := by simpa using ht0
  have hpow (S : ℝ≥0∞) : S ^ p ≤ (t : ℝ≥0∞) ^ (p / 2) * (1 + (t : ℝ≥0∞)⁻¹ * S ^ (2 : ℝ)) := by
    calc S ^ p = (t * ((t : ℝ≥0∞)⁻¹ * S ^ (2 : ℝ))) ^ (p / 2) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel ht0' ENNReal.coe_ne_top, one_mul,
            ← ENNReal.rpow_mul, mul_div_cancel₀ _ two_ne_zero]
      _ ≤ _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp']
          gcongr
          rcases le_total ((t : ℝ≥0∞)⁻¹ * S ^ (2 : ℝ)) 1 with h | h
          · exact (ENNReal.rpow_le_one h hp').trans le_self_add
          · refine le_add_left ?_
            simpa using ENNReal.rpow_le_rpow_of_exponent_le h (show p / 2 ≤ 1 by linarith)
  calc ∫⁻ ω, (⨆ s ≤ t, ‖Z s ω‖ₑ) ^ p ∂P
      ≤ ∫⁻ ω, (t : ℝ≥0∞) ^ (p / 2) *
          (1 + (t : ℝ≥0∞)⁻¹ * (⨆ s ≤ t, ‖Z s ω‖ₑ) ^ (2 : ℝ)) ∂P := lintegral_mono fun ω ↦ hpow _
    _ = (t : ℝ≥0∞) ^ (p / 2) *
          (1 + (t : ℝ≥0∞)⁻¹ * ∫⁻ ω, (⨆ s ≤ t, ‖Z s ω‖ₑ) ^ (2 : ℝ) ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp' ENNReal.coe_ne_top),
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 ht0')]
    _ ≤ (t : ℝ≥0∞) ^ (p / 2) * (1 + (t : ℝ≥0∞)⁻¹ * (C * t)) := by
        gcongr
        simpa using hC t ht
    _ = _ := by
        rw [mul_left_comm (t : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel ht0' ENNReal.coe_ne_top, mul_one,
          mul_comm]
        push_cast
        rfl

end TauCeti.Probability.IsItoIntegral
