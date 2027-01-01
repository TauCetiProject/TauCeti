/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.CriticalPGF
public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.Moments.IntegrableExpMul
public import TauCeti.Probability.GeneratingFunction.Defect
/-!
# The generating-function defect
The basic defect `D u = f (1 - u) - (1 - u)` with `f = pgf id ν` and its elementary shape properties
live in `TauCeti.Probability.GeneratingFunction.Defect`. For an offspring law this module gives
nonnegativity and monotonicity under `ν.offspringMean ≤ 1` (with positivity on `(0, 1]` when
moreover `ν ≠ δ₁`), interval integrability of its reciprocal, the small-argument limits
`D u / u → 1 - m` for finite mean and `D u < 0` near `0⁺` when `m > 1`, the critical Laplace
expansion, and the strict decrease of the survival probabilities. -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace MeasureTheory.Measure
/-- For an offspring law of mean at most one, the defect is nonnegative on `[0, 1]`. -/
theorem pgfDefect_nonneg (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean ≤ 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ pgfDefect ν u := by
  have hle := self_le_pgf_of_offspringMean_le_one hmean (s := 1 - u)
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [pgfDefect_def]; linarith
/-- For an offspring law of mean at most one, the defect is nondecreasing on `[0, 1]`. -/
theorem monotoneOn_pgfDefect (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean ≤ 1) : MonotoneOn (pgfDefect ν) (Icc (0 : ℝ) 1) := by
  intro u hu v hv huv; rcases eq_or_lt_of_le huv with hEq | hlt
  · subst hEq; exact le_rfl
  · rcases eq_or_lt_of_le hu.1 with hu0 | hu0
    · subst u
      simpa only [pgfDefect_zero] using pgfDefect_nonneg ν hmean hv
    · exact (convexOn_pgfDefect ν).le_right_of_left_le'' (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
        hv hu0 hlt.le (by simpa only [pgfDefect_zero] using pgfDefect_nonneg ν hmean hu)
/-- For mean at most one and `ν ≠ δ₁`, the defect is positive on `(0, 1]`. -/
theorem pgfDefect_pos (ν : Measure ℕ) [IsProbabilityMeasure ν] (hmean : ν.offspringMean ≤ 1)
    (h1 : ν {1} ≠ 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : 0 < pgfDefect ν u := by
  have hs0 : 0 ≤ 1 - u := by linarith [hu.2]
  have hs1 : 1 - u < 1 := sub_lt_self 1 hu.1
  have hle : 1 - u ≤ pgf id ν (1 - u) :=
    self_le_pgf_of_offspringMean_le_one hmean ⟨by linarith, hs1.le⟩
  rcases hle.lt_or_eq with hlt | heq
  · simpa only [pgfDefect_def] using sub_pos.mpr hlt
  · have hfix := Measure.eq_extinctionProb_of_pgf_eq_self (ν := ν) h1 hs0 hs1 heq.symm
    have hext : ν.extinctionProb = 1 := Measure.extinctionProb_eq_one_iff.2 ⟨hmean, h1⟩
    rw [hext] at hfix; linarith
/-- For an offspring law with mean at most one, the reciprocal defect is interval
integrable on `[a, b] ⊆ (0, 1]`. -/
theorem intervalIntegrable_inv_pgfDefect {ν : Measure ℕ} [IsProbabilityMeasure ν] (hmean :
  ν.offspringMean ≤ 1) {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) (hab : a ≤ b) :
  IntervalIntegrable (fun u : ℝ => (ν.pgfDefect u)⁻¹) volume a b := by
  by_cases h1 : ν {1} = 1
  · have hD : ∀ u, ν.pgfDefect u = 0 := fun u => by
      rw [pgfDefect_def, pgf_apply_eq_self_of_measure_singleton_eq_one h1]; simp
    simp only [hD, inv_zero]; exact intervalIntegrable_const
  · have hcont : ContinuousOn (fun u : ℝ => (ν.pgfDefect u)⁻¹) (uIcc a b) := by
      rw [uIcc_of_le hab]; refine ((ν.continuousOn_pgfDefect).mono ?_).inv₀ ?_
      · intro u hu; exact ⟨le_trans ha.le hu.1, le_trans hu.2 hb⟩
      · intro u hu
        exact (ν.pgfDefect_pos hmean h1 ⟨ha.trans_le hu.1, le_trans hu.2 hb⟩).ne'
    exact hcont.intervalIntegrable
private theorem integral_exp_neg_sub_one_eq_exp_mul_pgf {ν : Measure ℕ} (t : ℝ) : ∫ k : ℕ, Real.exp
  ((-t) * ((k : ℝ) - 1)) ∂ν = Real.exp t * pgf id ν (Real.exp (-t)) := by
  have hsub := ProbabilityTheory.mgf_sub_const (μ := ν) (X := fun k : ℕ => (k : ℝ)) (t := -t) 1
  calc ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν
      = ProbabilityTheory.mgf (fun k : ℕ => (k : ℝ) - 1) ν (-t) := by simp [ProbabilityTheory.mgf]
    _ = Real.exp t * ProbabilityTheory.mgf (fun k : ℕ => (k : ℝ)) ν (-t) := by
          rw [hsub]; simp [mul_one]
    _ = Real.exp t * pgf id ν (Real.exp (-t)) := by
          congr 1; simpa only [id_eq] using (pgf_exp id ν (-t)).symm
/-- Critical `ν`, `0 < u < 1`: `D u = (1 - u) * ∫ k, expNegRemainder (-log (1 - u)) (k - 1) ∂ν`. -/
theorem pgfDefect_eq_mul_integral (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    pgfDefect ν u = (1 - u) * ∫ k, Real.expNegRemainder (-Real.log (1 - u)) ((k : ℝ) - 1) ∂ν := by
  -- Stage 1: change variable to `t = -log (1 - u)` and record integrability.
  set t : ℝ := -Real.log (1 - u) with ht_def
  have h1u : 0 < 1 - u := by linarith
  have htu : Real.exp (-t) = 1 - u := by rw [ht_def, neg_neg, Real.exp_log h1u]
  have hintk : Integrable (fun k : ℕ => (k : ℝ)) ν :=
    MeasureTheory.Measure.integrable_natCast_of_offspringMean_eq_one hcrit
  have hint_lin : Integrable (fun k : ℕ => (k : ℝ) - 1) ν := hintk.sub (integrable_const (1 : ℝ))
  have hlin0 : ∫ k : ℕ, t * ((k : ℝ) - 1) ∂ν = 0 := by
    rw [integral_const_mul, integral_sub hintk (integrable_const (1 : ℝ))]
    rw [MeasureTheory.Measure.integral_natCast_eq_one_of_offspringMean_eq_one hcrit]
    rw [integral_const, probReal_univ, one_smul]; norm_num
  have htpos : 0 < t := by rw [ht_def]; exact neg_pos.mpr (Real.log_neg h1u (by linarith))
  have hXmeas : AEMeasurable (fun k : ℕ => (k : ℝ) - 1) ν := AEMeasurable.of_discrete
  have hint_exp : Integrable (fun k : ℕ => Real.exp ((-t) * ((k : ℝ) - 1))) ν :=
    TauCeti.integrable_exp_mul_of_ge (-t) (-1) (by linarith) hXmeas
      (ae_of_all _ fun k => by linarith [Nat.cast_nonneg (α := ℝ) k])
  -- Stage 2: identify the exponential integral with the generating function at `1 - u`.
  have hmgf_exp : ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν = Real.exp t * pgf id ν (1 - u) := by
    rw [integral_exp_neg_sub_one_eq_exp_mul_pgf t, ← htu]
  -- Stage 3: rewrite the defect using the exponential integral.
  have hdef : pgfDefect ν u = (1 - u) * (∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν - 1) := by
    rw [pgfDefect_def]
    calc pgf id ν (1 - u) - (1 - u)
        = Real.exp (-t) * (Real.exp t * pgf id ν (1 - u)) - (1 - u) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-t) * (∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν) - Real.exp (-t) := by
            rw [hmgf_exp, ← htu]
      _ = (1 - u) * (∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν - 1) := by rw [← htu]; ring
  -- Stage 4: subtract the critical linear term, whose integral vanishes, to obtain the remainder.
  have hint_exp1 : Integrable (fun k : ℕ => Real.exp ((-t) * ((k : ℝ) - 1)) - 1) ν :=
    hint_exp.sub (integrable_const (1 : ℝ))
  have hint_tlin : Integrable (fun k : ℕ => t * ((k : ℝ) - 1)) ν := hint_lin.const_mul t
  have hleft : ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν - 1 =
      ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) - 1 ∂ν := by
    rw [integral_sub hint_exp (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul]
  have hright : ∫ k : ℕ, (Real.exp ((-t) * ((k : ℝ) - 1)) - 1 + t * ((k : ℝ) - 1)) ∂ν =
      ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) - 1 ∂ν := by
    rw [integral_add hint_exp1 hint_tlin, hlin0, add_zero]
  rw [hdef]; congr 1; simp only [Real.expNegRemainder_def]; rw [hleft, hright]
/-- If the offspring mean is finite, then `D u / u → 1 - m` as `u → 0⁺`. -/
theorem tendsto_pgfDefect_div_nhdsGT_zero {ν : Measure ℕ} [IsProbabilityMeasure ν] (hfin :
  ν.offspringMean ≠ ∞) : Tendsto (fun u : ℝ => ν.pgfDefect u / u) (𝓝[>] (0 : ℝ)) (𝓝 (1 -
  ν.offspringMean.toReal)) := by
  have hderiv : HasDerivWithinAt (pgf id ν) ν.offspringMean.toReal (Iio (1 : ℝ)) 1 :=
    (TauCeti.Probability.hasDerivWithinAt_pgf_one_iff ν ν.offspringMean.toReal).2
      ⟨ENNReal.toReal_nonneg, by rw [ENNReal.ofReal_toReal hfin, Measure.offspringMean_def]⟩
  have hsec : Tendsto (fun s : ℝ => (pgf id ν 1 - pgf id ν s) / (1 - s))
      (𝓝[<] (1 : ℝ)) (𝓝 ν.offspringMean.toReal) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (1 : ℝ) ∉ Iio 1)).1 hderiv
    have hfun : slope (pgf id ν) 1 = fun s : ℝ => (pgf id ν 1 - pgf id ν s) / (1 - s) := by
      ext s
      rw [slope_def_field, ← neg_sub (pgf id ν 1), ← neg_sub (1 : ℝ), neg_div_neg_eq]
    rwa [hfun] at h
  have hmap : Tendsto (fun u : ℝ => 1 - u) (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hid : Tendsto (fun u : ℝ => u) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        (tendsto_id : Tendsto (fun u : ℝ => u) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ))).mono_right
          nhdsWithin_le_nhds
      simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact sub_lt_self 1 hu
  have hcomp : Tendsto (fun u : ℝ => 1 - (pgf id ν 1 - pgf id ν (1 - u)) / (1 - (1 - u)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 - ν.offspringMean.toReal)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub (hsec.comp hmap)
  refine hcomp.congr' ?_; filter_upwards [self_mem_nhdsWithin] with u hu
  have h1 : pgf id ν 1 = 1 := by rw [pgf_one, probReal_univ]
  rw [MeasureTheory.Measure.pgfDefect_def, h1]; field_simp [ne_of_gt hu]; ring
/-- If the offspring mean is strictly above one, then the defect is negative near `0⁺`. -/
theorem eventually_pgfDefect_neg_of_one_lt_offspringMean {ν : Measure ℕ} [IsProbabilityMeasure ν]
  (hm : 1 < ν.offspringMean) : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), ν.pgfDefect u < 0 := by
  obtain ⟨t, _, ht1, hft⟩ := exists_pgf_lt_self_of_one_lt_offspringMean (ν := ν) hm
  have hDt : ν.pgfDefect (1 - t) < 0 := by
    rw [MeasureTheory.Measure.pgfDefect_def, sub_sub_cancel]; linarith
  have hpos : 0 < 1 - t := sub_pos.mpr ht1
  have hmem : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨hpos, by linarith⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hpos)] with u hu hu_lt
  have hu_pos : 0 < u := hu
  have hu_mem : u ∈ Ioc (0 : ℝ) 1 := ⟨hu_pos, by linarith [hu_lt]⟩
  have hmono := ν.monotoneOn_pgfDefect_div hu_mem hmem hu_lt.le
  have hdivneg : ν.pgfDefect (1 - t) / (1 - t) < 0 := div_neg_of_neg_of_pos hDt hpos
  calc ν.pgfDefect u = u * (ν.pgfDefect u / u) := by field_simp [hu_pos.ne']
    _ < u * 0 := mul_lt_mul_of_pos_left (lt_of_le_of_lt hmono hdivneg) hu_pos
    _ = 0 := by ring
end MeasureTheory.Measure
namespace TauCeti.Probability
/-- For an offspring law of nonzero mean at most one, other than the point mass at one, the
survival probabilities `s j = 1 - f^[j] 0` strictly decrease. -/
theorem one_sub_iterate_pgf_zero_succ_lt {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hm0 : ν.offspringMean ≠ 0) (hm : ν.offspringMean ≤ 1) (h1 : ν {1} ≠ 1) (j : ℕ) :
    1 - (pgf id ν)^[j + 1] 0 < 1 - (pgf id ν)^[j] 0 := by
  have hDpos := ν.pgfDefect_pos hm h1
    ⟨one_sub_iterate_pgf_zero_pos (ν := ν) hm0 j, one_sub_iterate_pgf_zero_le_one j⟩
  rw [ν.one_sub_iterate_pgf_zero_succ j]; linarith
end TauCeti.Probability
