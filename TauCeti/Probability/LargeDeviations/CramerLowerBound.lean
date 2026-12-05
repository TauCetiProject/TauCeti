/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.LegendreRate
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Moments.Basic

/-!
# The lower bound in Cramér's theorem on the real line

For a probability law `ν` on `ℝ`, let `M_n` be the mean of `n + 1` independent observations
from `ν`, with law `ν.sampleMeanLaw n`. Cramér's lower bound says that for every point `x` and
radius `δ > 0`,
`-legendreRate (logMGF ν) x ≤ liminf (n + 1)⁻¹ log P(|M_n - x| < δ)`,
where `legendreRate (logMGF ν) x = sup_t (t x - log ∫ exp (t y) dν(y))` for `ν univ ≤ 1`.
No integrability assumption on `ν` is needed: the logarithmic moment generating function takes
the value `⊤` where the exponential moment is infinite. Equivalently, every open set `G` has
liminf rate at least `-inf_G legendreRate (logMGF ν)`; this is the lower bound of the large
deviation principle for sample means at speed `n + 1`. The bounds are stated for every finite
measure `ν`, with
`ν.sampleMeanLaw n` of mass `ν(ℝ) ^ (n + 1)`. In these finite-measure forms, `legendreRate` is
the `EReal`-valued Fenchel conjugate clipped below at zero:
`(legendreRate (logMGF ν) x : EReal) = max 0 (sup_t (t x - log ∫ exp (t y) dν(y)))`.
Thus all three bounds use the negative of this clipped rate. The clipping is invisible when
`ν univ ≤ 1`, including probability laws; for mass greater than one the bounds can be weaker
than those expressed using the untruncated `EReal`-valued Fenchel conjugate.

The proof follows Dembo–Zeitouni, Theorem 2.2.3. After centring at `x`, the law is truncated to
`[-M, M]`. When both half-lines carry mass, the truncated cumulant generating function has a
minimiser `η`, and the exponential tilt of the truncated law by `η` has mean zero; Chebyshev's
inequality for the tilted product measure and the change of measure bound the ball probability
from below by the minimum of the truncated cumulant generating function. A compactness argument
lets `M` tend to infinity. When one half-line is null, the atom at zero gives the bound directly.

## Main results

* `MeasureTheory.Measure.neg_legendreRate_logMGF_le_liminf_log_sampleMeanLaw_ball`: Cramér's
  lower bound for balls.
* `MeasureTheory.Measure.neg_legendreRate_logMGF_le_liminf_log_sampleMeanLaw_of_mem_nhds`: the
  same bound for every neighbourhood, at the inverse speed `(n + 1)⁻¹` in `ℝ≥0`.
* `MeasureTheory.Measure.neg_iInf_legendreRate_logMGF_le_liminf_log_sampleMeanLaw`: the lower
  bound of the large deviation principle for sample means, for open sets.

The general facts used on the way are in the files of their notions:
`MeasureTheory.Measure.logMGF_map_sub_const` and its companions in
`TauCeti.Probability.LargeDeviations.LegendreRate`, `ProbabilityTheory.exists_forall_cgf_le` in
`TauCeti.Probability.Moments.Basic`, and `TauCeti.ENNReal.coe_le_liminf_inv_succ_mul_log` in
`TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic`.

## References

* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer
  (1998), Theorem 2.2.3.

The proof is adapted, with AI assistance (Claude), from B. Braams, `lean-CKMA`
(<https://github.com/bjbraams/lean-CKMA>), file
`CKMA/Probability/LargeDeviations/CramerLowerBound.lean`
(`CKMA.neg_iSup_sub_log_lintegral_le_liminf_log_pi`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory.Measure

/-! ### Notation for the proof -/

/-- The empirical mean of `n + 1` real coordinates. -/
private def meanFin (n : ℕ) (y : Fin (n + 1) → ℝ) : ℝ := (n + 1 : ℝ)⁻¹ * ∑ i, y i

/-- The product law of `n + 1` independent draws from `ρ`. -/
private def piLaw (ρ : Measure ℝ) (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi fun _ ↦ ρ

/-- The normalized logarithmic probability that the empirical mean lies in `(-δ, δ)`. -/
private def ballRate (ρ : Measure ℝ) (δ : ℝ) (n : ℕ) : EReal :=
  (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (piLaw ρ n {y | |meanFin n y| < δ})

private lemma measurable_meanFin (n : ℕ) : Measurable (meanFin n) := by
  unfold meanFin
  fun_prop

private lemma measurableSet_meanFin_lt (n : ℕ) (δ : ℝ) :
    MeasurableSet {y : Fin (n + 1) → ℝ | |meanFin n y| < δ} :=
  measurableSet_lt (continuous_abs.measurable.comp (measurable_meanFin n)) measurable_const

private instance isProbabilityMeasure_piLaw (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (n : ℕ) :
    IsProbabilityMeasure (piLaw ρ n) := by
  unfold piLaw
  infer_instance

private lemma inv_succ_nonneg (n : ℕ) : (0 : EReal) ≤ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) :=
  EReal.coe_le_coe_iff.mpr (inv_nonneg.2 (by positivity))

private lemma ballRate_mono (ρ : Measure ℝ) {δ δ' : ℝ} (h : δ' ≤ δ) (n : ℕ) :
    ballRate ρ δ' n ≤ ballRate ρ δ n :=
  mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (measure_mono fun _ hy ↦ lt_of_lt_of_le hy h)) (inv_succ_nonneg n)

/-! ### Truncation and tilting -/

/-- Chebyshev's inequality: the empirical mean of a centred square-integrable law eventually
lies in `(-δ, δ)` with probability at least one half. -/
private lemma half_le_piLaw_meanFin_lt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmem : MemLp id 2 ν) (hmean : ∫ y, y ∂ν = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (1 / 2) ≤ piLaw ν n {y | |meanFin n y| < δ} := by
  set V := Var[id; ν]
  have hV : Tendsto (fun n : ℕ ↦ V / ((n + 1 : ℝ) * δ ^ 2)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * δ ^ 2) atTop atTop :=
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const
        (by positivity)
    exact h.const_div_atTop V
  filter_upwards [hV.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
  set B := {y : Fin (n + 1) → ℝ | |meanFin n y| < δ}
  let S : (Fin (n + 1) → ℝ) → ℝ := ∑ i, fun y ↦ id (y i)
  have hSapp : ∀ y, S y = ∑ i, y i := fun y ↦ by simp [S, Finset.sum_apply]
  have hcoord : ∀ i : Fin (n + 1), MemLp (fun y : Fin (n + 1) → ℝ ↦ id (y i)) 2 (piLaw ν n) :=
    fun i ↦ hmem.comp_measurePreserving (measurePreserving_eval _ i)
  have hmemS : MemLp S 2 (piLaw ν n) := memLp_finsetSum' _ fun i _ ↦ hcoord i
  have hint : (piLaw ν n)[S] = 0 := by
    rw [show S = fun y ↦ ∑ i, id (y i) from funext fun y ↦ by simp [S, Finset.sum_apply],
      integral_finsetSum _ fun i _ ↦ (hcoord i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmap := (measurePreserving_eval (fun _ : Fin (n + 1) ↦ ν) i).map_eq
    calc ∫ a, id (a i) ∂piLaw ν n = ∫ y, id y ∂((piLaw ν n).map (Function.eval i)) :=
          (integral_map (μ := piLaw ν n) (φ := Function.eval i) (f := id)
            (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id).symm
      _ = 0 := by
          rw [piLaw, hmap]
          exact hmean
  have hvar : Var[S; piLaw ν n] = (n + 1 : ℝ) * V := by
    rw [piLaw, variance_sum_pi (fun _ ↦ hmem)]
    simp [V]
  have hsub : Bᶜ ⊆ {y | (n + 1 : ℝ) * δ ≤ |S y - (piLaw ν n)[S]|} := by
    intro y hy
    simp only [B, mem_compl_iff, mem_ofPred_eq, not_lt] at hy
    simp only [mem_ofPred_eq]
    rw [hint, sub_zero, hSapp]
    have hsum : ∑ i, y i = (n + 1 : ℝ) * meanFin n y := by
      simp only [meanFin]
      field_simp
    rw [hsum, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have hcompl : piLaw ν n Bᶜ ≤ ENNReal.ofReal (1 / 2) := by
    refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hmemS (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_))
    rw [hvar]
    calc (n + 1 : ℝ) * V / ((n + 1 : ℝ) * δ) ^ 2 = V / ((n + 1 : ℝ) * δ ^ 2) := by
          field_simp
      _ ≤ 1 / 2 := hn
  have hreal : (piLaw ν n).real Bᶜ ≤ 1 / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) hcompl
  rw [probReal_compl_eq_one_sub (measurableSet_meanFin_lt n δ)] at hreal
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  change 1 / 2 ≤ (piLaw ν n).real B
  linarith

/-- On the ball, the product density of the tilted truncated law is at most
`exp ((n + 1) (|η| δ - L))`, where `L` is the logarithmic normalizer. -/
private lemma prod_density_le {η δ L Z : ℝ} (hZ : Real.exp L = Z) {n : ℕ}
    {y : Fin (n + 1) → ℝ} (hy : |meanFin n y| < δ) :
    ∏ i, Real.exp (η * y i) / Z ≤ Real.exp ((n + 1 : ℝ) * (|η| * δ - L)) := by
  have hprod : ∏ i, Real.exp (η * y i) / Z = Real.exp (η * ∑ i, y i - (n + 1 : ℝ) * L) := by
    rw [← hZ]
    simp_rw [← Real.exp_sub]
    rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.mul_sum]
    simp
  rw [hprod, Real.exp_le_exp]
  have hsum : ∑ i, y i = (n + 1 : ℝ) * meanFin n y := by
    simp only [meanFin]
    field_simp
  have hbound : η * ∑ i, y i ≤ (n + 1 : ℝ) * (|η| * δ) := by
    rw [hsum]
    calc η * ((n + 1 : ℝ) * meanFin n y) ≤ |η * ((n + 1 : ℝ) * meanFin n y)| := le_abs_self _
      _ = (n + 1 : ℝ) * (|η| * |meanFin n y|) := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
          ring
      _ ≤ (n + 1 : ℝ) * (|η| * δ) := by gcongr
  nlinarith

/-- The change of measure: the ball probability of the tilted truncated law is at most
`exp ((n + 1) (|η| δ - L))` times the ball probability of the law. -/
private lemma piLaw_tilted_le (ρ : Measure ℝ) [IsFiniteMeasure ρ] {M η δ : ℝ} (n : ℕ) :
    piLaw ((ρ.restrict (Icc (-M) M)).tilted fun y ↦ η * y) n {y | |meanFin n y| < δ} ≤
      ENNReal.ofReal (Real.exp ((n + 1 : ℝ) *
        (|η| * δ - cgf id (ρ.restrict (Icc (-M) M)) η))) *
        piLaw ρ n {y | |meanFin n y| < δ} := by
  set ν := ρ.restrict (Icc (-M) M)
  -- For the zero truncation the tilted law is zero.
  rcases eq_zero_or_neZero ν with h0 | _
  · have : piLaw (ν.tilted fun y ↦ η * y) n univ = 0 := by simp [piLaw, h0, Measure.pi_univ]
    exact (measure_mono_null (subset_univ _) this).le.trans zero_le
  have hint : Integrable (fun y ↦ Real.exp (η * y)) ν :=
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (η * y)).integrableOn_Icc
  have hZ : Real.exp (cgf id ν η) = mgf id ν η := exp_cgf hint
  set g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (η * y) / mgf id ν η)
  have hg : Measurable g := by fun_prop
  have hν'eq : ν.tilted (fun y ↦ η * y) = ρ.withDensity ((Icc (-M) M).indicator g) := by
    rw [withDensity_indicator measurableSet_Icc]
    rfl
  have : IsProbabilityMeasure (ρ.withDensity ((Icc (-M) M).indicator g)) :=
    hν'eq ▸ isProbabilityMeasure_tilted hint
  have hpi : piLaw (ν.tilted fun y ↦ η * y) n =
      (piLaw ρ n).withDensity fun y ↦ ∏ i, (Icc (-M) M).indicator g (y i) := by
    rw [piLaw, piLaw, hν'eq]
    exact TauCeti.pi_withDensity (fun _ ↦ ρ) fun _ ↦ hg.indicator measurableSet_Icc
  rw [hpi, withDensity_apply _ (measurableSet_meanFin_lt n δ), ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun y hy ↦ ?_
  calc ∏ i, (Icc (-M) M).indicator g (y i) ≤ ∏ i, g (y i) :=
        Finset.prod_le_prod fun i _ ↦ indicator_le_self _ _ _
    _ = ENNReal.ofReal (∏ i, Real.exp (η * y i) / mgf id ν η) :=
        (ENNReal.ofReal_prod_of_nonneg fun i _ ↦
          div_nonneg (Real.exp_pos _).le (hZ ▸ (Real.exp_pos _).le)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (prod_density_le hZ hy)

/-- **Tilting.** At a critical point `η` of the truncated cumulant generating function, the
ball rate is at least the value of that function at `η`, minus `|η| δ`. -/
private lemma tilt_lower_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ] {M η δ : ℝ}
    (hδ : 0 < δ) (hM : ρ (Icc (-M) M) ≠ 0)
    (hη : deriv (cgf id (ρ.restrict (Icc (-M) M))) η = 0) :
    ((cgf id (ρ.restrict (Icc (-M) M)) η - |η| * δ : ℝ) : EReal) ≤
      liminf (ballRate ρ δ) atTop := by
  set ν := ρ.restrict (Icc (-M) M) with hν
  have hν0 : NeZero ν := ⟨by rwa [hν, Ne, Measure.restrict_eq_zero]⟩
  have hint : ∀ t, Integrable (fun y ↦ Real.exp (t * y)) ν := fun t ↦
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (t * y)).integrableOn_Icc
  set L := cgf id ν η
  set ν' := ν.tilted (fun y ↦ η * y)
  have hν'prob : IsProbabilityMeasure ν' := isProbabilityMeasure_tilted (hint η)
  have hmean : ∫ y, y ∂ν' = 0 := by
    have hset : η ∈ interior (integrableExpSet id ν) := by
      rw [show integrableExpSet id ν = univ from eq_univ_of_forall hint, interior_univ]
      exact mem_univ η
    have h := integral_tilted_mul_self hset
    rw [hη] at h
    exact h
  have hsupp : ∀ᵐ y ∂ν', y ∈ Icc (-M) M :=
    (tilted_absolutelyContinuous ν _).ae_le (ae_restrict_mem measurableSet_Icc)
  have hmem : MemLp id 2 ν' :=
    MemLp.of_bound aestronglyMeasurable_id M
      (hsupp.mono fun y hy ↦ by simpa [Real.norm_eq_abs] using abs_le.mpr hy)
  have hfin : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (1 / 2 * Real.exp ((n + 1 : ℝ) * (L - |η| * δ))) ≤
        piLaw ρ n {y | |meanFin n y| < δ} := by
    filter_upwards [half_le_piLaw_meanFin_lt ν' hmem hmean hδ] with n hn
    set E := Real.exp ((n + 1 : ℝ) * (L - |η| * δ))
    have hE : Real.exp ((n + 1 : ℝ) * (|η| * δ - L)) = E⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    have hEpos : 0 < E := Real.exp_pos _
    calc ENNReal.ofReal (1 / 2 * E) = ENNReal.ofReal E * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul hEpos.le, mul_comm]
      _ ≤ ENNReal.ofReal E * (ENNReal.ofReal E⁻¹ * piLaw ρ n {y | |meanFin n y| < δ}) := by
          gcongr
          exact hn.trans (hE ▸ piLaw_tilted_le ρ n)
      _ = piLaw ρ n {y | |meanFin n y| < δ} := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hEpos.le, mul_inv_cancel₀ hEpos.ne',
            ENNReal.ofReal_one, one_mul]
  exact TauCeti.ENNReal.coe_le_liminf_inv_succ_mul_log (by norm_num) hfin

/-- Shrinking the radius removes the `|η| δ` correction in `tilt_lower_bound`. -/
private lemma cgf_le_liminf_ballRate (ρ : Measure ℝ) [IsFiniteMeasure ρ] {M η δ : ℝ}
    (hδ : 0 < δ) (hM : ρ (Icc (-M) M) ≠ 0)
    (hη : deriv (cgf id (ρ.restrict (Icc (-M) M))) η = 0) :
    ((cgf id (ρ.restrict (Icc (-M) M)) η : ℝ) : EReal) ≤ liminf (ballRate ρ δ) atTop := by
  set L := cgf id (ρ.restrict (Icc (-M) M)) η
  have hsmall : Tendsto (fun k : ℕ ↦ δ * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  have hreal : Tendsto (fun k : ℕ ↦ L - |η| * (δ * (1 / ((k : ℝ) + 1)))) atTop (𝓝 L) := by
    simpa using (hsmall.const_mul |η|).const_sub L
  refine le_of_tendsto' ((continuous_coe_real_ereal.tendsto L).comp hreal) fun k ↦ ?_
  have hδk : 0 < δ * (1 / ((k : ℝ) + 1)) := by positivity
  have hle : δ * (1 / ((k : ℝ) + 1)) ≤ δ := by
    have hk : 1 / ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    calc δ * (1 / ((k : ℝ) + 1)) ≤ δ * 1 := by gcongr
      _ = δ := mul_one δ
  exact (tilt_lower_bound ρ hδk hM hη).trans
    (liminf_le_liminf (Eventually.of_forall fun n ↦ ballRate_mono ρ hle n))

/-! ### Both half-lines carry mass -/

/-- Mass on the open positive half-line is seen by an interval `[1 / (k + 1), k + 1]`. -/
private lemma exists_measure_Icc_ne_zero (ρ : Measure ℝ) (h : ρ (Ioi 0) ≠ 0) :
    ∃ k : ℕ, ρ (Icc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1)) ≠ 0 := by
  by_contra! hcon
  apply h
  have hsub : Ioi (0 : ℝ) ⊆ ⋃ k : ℕ, Icc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1) := by
    intro y hy
    obtain ⟨k, hk⟩ := exists_nat_gt (max y (1 / y))
    refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · have h1 : 1 / y < k + 1 := (le_max_right _ _).trans_lt (hk.trans (lt_add_one _))
      have h2 : 1 < (k + 1) * y := (div_lt_iff₀ (mem_Ioi.mp hy)).mp h1
      rw [div_le_iff₀ (by positivity)]
      linarith
    · linarith [le_max_left y (1 / y)]
  exact measure_mono_null hsub (measure_iUnion_null hcon)

/-- Mass on both open half-lines is seen by `[a, b]` and `[-b, -a]` for some `0 < a ≤ b`, also
after truncation to `[-M, M]` for every `M ≥ b`. -/
private lemma exists_Icc_pos (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hpos : ρ (Ioi 0) ≠ 0)
    (hneg : ρ (Iio 0) ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ ∀ M, b ≤ M → 0 < (ρ.restrict (Icc (-M) M)).real (Icc a b) ∧
      0 < (ρ.restrict (Icc (-M) M)).real (Icc (-b) (-a)) := by
  obtain ⟨k₁, hk₁⟩ := exists_measure_Icc_ne_zero ρ hpos
  have hneg' : ρ.map Neg.neg (Ioi 0) ≠ 0 := by
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    convert hneg using 2
    ext y
    simp
  obtain ⟨k₂, hk₂⟩ := exists_measure_Icc_ne_zero _ hneg'
  rw [Measure.map_apply measurable_neg measurableSet_Icc] at hk₂
  set k := max k₁ k₂
  have hsub (j : ℕ) (hj : j ≤ k) :
      Icc (1 / ((j : ℝ) + 1)) ((j : ℝ) + 1) ⊆ Icc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1) := by
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast hj
    exact Icc_subset_Icc (one_div_le_one_div_of_le (by positivity) (by linarith))
      (by linarith)
  have hP : 0 < ρ.real (Icc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (fun h0 ↦ hk₁ (measure_mono_null (hsub k₁ (le_max_left _ _)) h0))
      (measure_ne_top _ _)
  have hN : 0 < ρ.real (Icc (-((k : ℝ) + 1)) (-(1 / ((k : ℝ) + 1)))) := by
    rw [measureReal_def]
    refine ENNReal.toReal_pos (fun h0 ↦ hk₂ (measure_mono_null ?_ h0)) (measure_ne_top _ _)
    intro y hy
    have hy' : -y ∈ Icc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1) := hsub k₂ (le_max_right _ _) hy
    exact ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
  have ha : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨1 / ((k : ℝ) + 1), (k : ℝ) + 1, ha, fun M hM ↦ ?_⟩
  rw [measureReal_restrict_apply measurableSet_Icc, inter_eq_left.mpr
    (Icc_subset_Icc (by linarith) hM), measureReal_restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc (neg_le_neg hM) (by linarith))]
  exact ⟨hP, hN⟩

/-- Truncated cumulant generating functions increase with the truncation level. -/
private lemma cgf_restrict_mono (ρ : Measure ℝ) [IsFiniteMeasure ρ] {M M' : ℝ}
    (hM : ρ (Icc (-M) M) ≠ 0) (h : M ≤ M') (t : ℝ) :
    cgf id (ρ.restrict (Icc (-M) M)) t ≤ cgf id (ρ.restrict (Icc (-M') M')) t := by
  have hν : ρ.restrict (Icc (-M) M) ≠ 0 := by rwa [Ne, Measure.restrict_eq_zero]
  refine Real.log_le_log (mgf_pos' hν
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (t * y)).integrableOn_Icc) ?_
  exact setIntegral_mono_set
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (t * y)).integrableOn_Icc
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (ae_of_all ρ (Icc_subset_Icc (neg_le_neg h) h))

/-- At the origin, a truncated cumulant generating function is at most the logarithm of the
total mass. -/
private lemma cgf_restrict_zero_le (ρ : Measure ℝ) [IsFiniteMeasure ρ] {M : ℝ}
    (hM : ρ (Icc (-M) M) ≠ 0) :
    cgf id (ρ.restrict (Icc (-M) M)) 0 ≤ Real.log (ρ.real univ) := by
  rw [cgf_zero', measureReal_restrict_apply_univ]
  exact Real.log_le_log (ENNReal.toReal_pos hM (measure_ne_top _ _))
    (measureReal_mono (subset_univ _))

/-- Truncated cumulant generating functions converge to the logarithmic moment generating
function. -/
private lemma tendsto_cgf_restrict (ρ : Measure ℝ) [IsFiniteMeasure ρ] {B : ℝ}
    (hM : ∀ m : ℕ, ρ (Icc (-((m : ℝ) + B)) ((m : ℝ) + B)) ≠ 0) (t : ℝ) :
    Tendsto (fun m : ℕ ↦ ((cgf id (ρ.restrict (Icc (-((m : ℝ) + B)) ((m : ℝ) + B))) t : ℝ) :
      EReal)) atTop (𝓝 (ρ.logMGF t)) := by
  set f : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (t * y))
  have hmono : Monotone fun m : ℕ ↦ Icc (-((m : ℝ) + B)) ((m : ℝ) + B) := by
    intro m m' h
    have h' : (m : ℝ) ≤ m' := by exact_mod_cast h
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hunion : (⋃ m : ℕ, Icc (-((m : ℝ) + B)) ((m : ℝ) + B)) = univ := by
    refine eq_univ_of_forall fun y ↦ mem_iUnion.mpr ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (|y| - B)
    exact ⟨m, by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
  have h := tendsto_measure_iUnion_atTop (μ := ρ.withDensity f) hmono
  rw [hunion, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [logMGF_eq_log_lintegral_exp_mul]
  refine ((ENNReal.continuous_log.tendsto _).comp h).congr fun m ↦ ?_
  have : NeZero (ρ.restrict (Icc (-((m : ℝ) + B)) ((m : ℝ) + B))) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero]; exact hM m⟩
  rw [← logMGF_eq_cgf_id (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (t * y)).integrableOn_Icc,
    logMGF_eq_log_lintegral_exp_mul]
  simp only [Function.comp_apply]
  rw [withDensity_apply _ measurableSet_Icc]

/-- **Compactness.** Let `ρ` charge `[a, b]` and `[-b, -a]` after every truncation to `[-M, M]`
with `M ≥ b`, and let `ℓ` bound each truncated cumulant generating function at each of its
critical points. Then `ℓ` bounds the infimum of the logarithmic moment generating function. -/
private lemma iInf_logMGF_le_of_cgf_restrict_le (ρ : Measure ℝ) [IsFiniteMeasure ρ] {a b : ℝ}
    (ha : 0 < a) (hab : ∀ M, b ≤ M → 0 < (ρ.restrict (Icc (-M) M)).real (Icc a b) ∧
      0 < (ρ.restrict (Icc (-M) M)).real (Icc (-b) (-a))) {ℓ : EReal}
    (hℓ : ∀ M, b ≤ M → ∀ η, deriv (cgf id (ρ.restrict (Icc (-M) M))) η = 0 →
      ((cgf id (ρ.restrict (Icc (-M) M)) η : ℝ) : EReal) ≤ ℓ) :
    ⨅ t, ρ.logMGF t ≤ ℓ := by
  set N : ℕ → ℝ := fun m ↦ (m : ℝ) + b
  set L : ℕ → ℝ → ℝ := fun m ↦ cgf id (ρ.restrict (Icc (-N m) (N m)))
  have hbN (m : ℕ) : b ≤ N m := by simp only [N]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hPm (m : ℕ) := (hab (N m) (hbN m)).1
  have hNm (m : ℕ) := (hab (N m) (hbN m)).2
  have hM (m : ℕ) : ρ (Icc (-N m) (N m)) ≠ 0 := fun h0 ↦ by
    have := hPm m
    rw [Measure.restrict_eq_zero.2 h0] at this
    simp at this
  have hint (m : ℕ) (t : ℝ) :
      Integrable (fun y ↦ Real.exp (t * y)) (ρ.restrict (Icc (-N m) (N m))) :=
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (t * y)).integrableOn_Icc
  choose η hη using fun m ↦ exists_forall_cgf_le (hint m) ha (hPm m) (hNm m)
  have hηℓ (m : ℕ) : ((L m (η m) : ℝ) : EReal) ≤ ℓ :=
    hℓ (N m) (hbN m) _ (IsLocalMin.deriv_eq_zero (Eventually.of_forall (hη m)))
  have hmono {m m' : ℕ} (h : m ≤ m') (t : ℝ) : L m t ≤ L m' t :=
    cgf_restrict_mono ρ (hM m) (by
      have h' : (m : ℝ) ≤ m' := by exact_mod_cast h
      simp only [N]
      linarith) t
  set c := min (Real.log ((ρ.restrict (Icc (-N 0) (N 0))).real (Icc a b)))
    (Real.log ((ρ.restrict (Icc (-N 0) (N 0))).real (Icc (-b) (-a))))
  have hbound (m : ℕ) : η m ∈ Icc (-((Real.log (ρ.real univ) - c) / a))
      ((Real.log (ρ.real univ) - c) / a) := by
    have h1 := abs_mul_add_min_log_le_cgf (hint 0 (η m)) (hPm 0) (hNm 0)
    have h4 : L m 0 ≤ Real.log (ρ.real univ) := cgf_restrict_zero_le ρ (hM m)
    have habs : |η m| ≤ (Real.log (ρ.real univ) - c) / a := by
      rw [le_div_iff₀ ha]
      change |η m| * a + c ≤ L 0 (η m) at h1
      linarith [hmono (Nat.zero_le m) (η m), hη m 0]
    exact abs_le.mp habs
  obtain ⟨η₀, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hbound
  have hη₀ (m : ℕ) : ((L m η₀ : ℝ) : EReal) ≤ ℓ := by
    have hT : Tendsto (fun k ↦ ((L m (η (φ k)) : ℝ) : EReal)) atTop (𝓝 ((L m η₀ : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp (((continuous_cgf (hint m)).tendsto η₀).comp hlim)
    refine le_of_tendsto hT (eventually_atTop.2 ⟨m, fun k hk ↦ ?_⟩)
    exact (EReal.coe_le_coe_iff.mpr (hmono (hk.trans (hφ.id_le k)) (η (φ k)))).trans
      (hηℓ (φ k))
  exact (iInf_le _ η₀).trans (le_of_tendsto' (tendsto_cgf_restrict ρ hM η₀) hη₀)

/-- **The Cramér lower bound at the origin.** If one half-line is null, the atom at zero gives the
bound. Otherwise the minima of the truncated cumulant generating functions bound the ball rate,
and a compactness argument passes to the full logarithmic moment generating function. -/
private lemma iInf_logMGF_le_liminf_ballRate (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {δ : ℝ} (hδ : 0 < δ) : ⨅ t, ρ.logMGF t ≤ liminf (ballRate ρ δ) atTop := by
  by_cases h : ρ (Iio 0) = 0 ∨ ρ (Ioi 0) = 0
  · -- The box `{0} ^ (n + 1)` lies in the ball.
    have hball (n : ℕ) : ENNReal.log (ρ {0}) ≤ ballRate ρ δ n := by
      have hsub : (univ.pi fun _ : Fin (n + 1) ↦ ({0} : Set ℝ)) ⊆
          {y : Fin (n + 1) → ℝ | |meanFin n y| < δ} := by
        intro y hy
        have hy0 : ∀ i, y i = 0 := fun i ↦ hy i (mem_univ i)
        simp [meanFin, hy0, hδ]
      have hpi : piLaw ρ n (univ.pi fun _ : Fin (n + 1) ↦ ({0} : Set ℝ)) = ρ {0} ^ (n + 1) := by
        simp [piLaw, Measure.pi_pi]
      have hle : ENNReal.log (ρ {0} ^ (n + 1)) ≤
          ENNReal.log (piLaw ρ n {y | |meanFin n y| < δ}) :=
        ENNReal.log_monotone (hpi ▸ measure_mono hsub)
      have hcast : (((n + 1 : ℕ) : EReal)) = (((n + 1 : ℝ) : ℝ) : EReal) := by norm_cast
      calc ENNReal.log (ρ {0})
          = (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
              ((((n + 1 : ℝ) : ℝ) : EReal) * ENNReal.log (ρ {0})) := by
            rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ (by positivity), EReal.coe_one,
              one_mul]
        _ = (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ρ {0} ^ (n + 1)) := by
            rw [ENNReal.log_pow, hcast]
        _ ≤ ballRate ρ δ n := mul_le_mul_of_nonneg_left hle (inv_succ_nonneg n)
    exact le_liminf_of_le (h := Eventually.of_forall fun n ↦
      (iInf_logMGF_le_log_measure_singleton_zero ρ h).trans (hball n))
  obtain ⟨hneg, hpos⟩ := not_or.mp h
  obtain ⟨a, b, ha, hab⟩ := exists_Icc_pos ρ hpos hneg
  refine iInf_logMGF_le_of_cgf_restrict_le ρ ha hab fun M hM η hη ↦
    cgf_le_liminf_ballRate ρ hδ (fun h0 ↦ ?_) hη
  have := (hab M hM).1
  rw [Measure.restrict_eq_zero.2 h0] at this
  simp at this

/-! ### Centring -/

/-- The law of the sample mean is the image of the product law under the empirical mean. -/
private lemma sampleMeanLaw_eq_map_meanFin (ν : Measure ℝ) (n : ℕ) :
    ν.sampleMeanLaw n = (piLaw ν n).map (meanFin n) := by
  rw [sampleMeanLaw_def, piLaw]
  congr 1
  ext y
  simp [meanFin, smul_eq_mul]

/-! ### Cramér's lower bound -/

/-- **Cramér's lower bound for balls.** For a probability law `ν` on `ℝ`, a point `x` and a
radius `δ > 0`, the mean `M_n` of `n + 1` independent observations from `ν` satisfies
`-legendreRate (logMGF ν) x ≤ liminf (n + 1)⁻¹ log P(|M_n - x| < δ)`. No integrability
assumption on `ν` is needed. The bound holds for every finite measure `ν`, with `legendreRate`
the Fenchel conjugate clipped below at zero; it equals the untruncated supremum when
`ν univ ≤ 1`. -/
theorem neg_legendreRate_logMGF_le_liminf_log_sampleMeanLaw_ball (ν : Measure ℝ)
    [IsFiniteMeasure ν] (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    -(legendreRate (logMGF ν) x : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ν.sampleMeanLaw n (Metric.ball x δ))) atTop := by
  -- Shifting the law by `-x` moves the ball around `x` to the ball around `0`.
  have hrate (n : ℕ) : ballRate (ν.map fun y ↦ y - x) δ n =
      ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ν.sampleMeanLaw n (Metric.ball x δ)) := by
    have hpi : piLaw (ν.map fun y ↦ y - x) n = (piLaw ν n).map fun y i ↦ y i - x := by
      rw [piLaw, piLaw, Measure.pi_map_pi fun _ ↦ (measurable_sub_const x).aemeasurable]
    rw [ballRate, hpi, Measure.map_apply (by fun_prop) (measurableSet_meanFin_lt n δ),
      sampleMeanLaw_eq_map_meanFin, Measure.map_apply (measurable_meanFin n) measurableSet_ball]
    push_cast
    congr 3
    ext y
    have hmean : meanFin n (fun i ↦ y i - x) = meanFin n y - x := by
      simp only [meanFin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    simp only [mem_preimage, mem_ofPred_eq, hmean, Metric.mem_ball, Real.dist_eq]
  have key := iInf_logMGF_le_liminf_ballRate (ν.map fun y ↦ y - x) hδ
  simp only [funext hrate] at key
  refine le_trans (le_iInf fun t ↦ ?_) key
  rw [EReal.neg_le, logMGF_map_sub_const, EReal.neg_sub (Or.inr (EReal.coe_ne_bot _))
    (Or.inr (EReal.coe_ne_top _)), add_comm, ← sub_eq_add_neg, ← Real.inner_apply]
  exact sub_le_coe_legendreRate _ t x

/-- **Cramér's lower bound for neighbourhoods.** For a probability law `ν` on `ℝ` and every
neighbourhood `U` of `x`, the sample means satisfy
`-legendreRate (logMGF ν) x ≤ liminf (n + 1)⁻¹ log P(M_n ∈ U)`; more generally for every finite
measure `ν`, with `legendreRate` the Fenchel conjugate clipped below at zero. It equals the
untruncated supremum when `ν univ ≤ 1`. -/
theorem neg_legendreRate_logMGF_le_liminf_log_sampleMeanLaw_of_mem_nhds (ν : Measure ℝ)
    [IsFiniteMeasure ν] {x : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    -(legendreRate (logMGF ν) x : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ν.sampleMeanLaw n U)) atTop := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine (neg_legendreRate_logMGF_le_liminf_log_sampleMeanLaw_ball ν x hδ).trans ?_
  have h := TauCeti.ENNReal.liminf_coe_mul_log_mono (l := atTop)
    (ε := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹)
    (Eventually.of_forall fun n ↦ measure_mono (μ := ν.sampleMeanLaw n) hball)
  simpa only [NNReal.coe_inv, NNReal.coe_natCast] using h

/-- **The lower bound of Cramér's large deviation principle on `ℝ`.** For a probability law `ν`
on `ℝ` and every open set `G`, the sample means satisfy
`-inf_G legendreRate (logMGF ν) ≤ liminf (n + 1)⁻¹ log P(M_n ∈ G)`: this is the lower bound
field of `TauCeti.Probability.HasLDP` at the inverse speed `(n + 1)⁻¹`. The bound holds for every
finite measure `ν`, with `legendreRate` the Fenchel conjugate clipped below at zero before
taking the infimum over `G`. It equals the untruncated supremum when `ν univ ≤ 1`. -/
theorem neg_iInf_legendreRate_logMGF_le_liminf_log_sampleMeanLaw (ν : Measure ℝ)
    [IsFiniteMeasure ν] {G : Set ℝ} (hG : IsOpen G) :
    -((⨅ x ∈ G, legendreRate (logMGF ν) x : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ν.sampleMeanLaw n G)) atTop :=
  TauCeti.EReal.neg_coe_ennreal_biInf_le_iff.2 fun _ hx ↦
    neg_legendreRate_logMGF_le_liminf_log_sampleMeanLaw_of_mem_nhds ν (hG.mem_nhds hx)

end MeasureTheory.Measure
