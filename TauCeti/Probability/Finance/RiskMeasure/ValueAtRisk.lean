/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Quantile.Map

/-!
# Value at Risk

For a law `μ` on `ℝ` and a level `t`, the **Value at Risk** `valueAtRisk μ t` is minus the upper
`t`-quantile of `μ`. Applied to the law `P.map X` of a position `X : Ω → ℝ` (a discounted payoff,
larger is better) under a probability measure `P`, it is the least amount of cash that, added to
`X`, brings the probability of a loss down to at most `t`.

## Main definitions

* `TauCeti.Finance.valueAtRisk μ t`: minus the upper `t`-quantile of the law `μ`.

## Main results

* `TauCeti.Finance.valueAtRisk_le_iff`, `TauCeti.Finance.lt_valueAtRisk_iff`: for a probability
  law and a level `0 < t < 1`, `VaR_t(μ) ≤ m` exactly when `μ (-∞, -m) ≤ t`;
  `TauCeti.Finance.valueAtRisk_of_neg` and `TauCeti.Finance.valueAtRisk_of_one_le` give the junk
  value `0` at levels `t < 0` and `t ≥ 1`.
* `TauCeti.Finance.integrableOn_valueAtRisk_Ioo_zero`: if the negative part of the law is
  integrable, Value at Risk is integrable over the levels `0 < s < t` for every `t < 1`.
* `TauCeti.Finance.valueAtRisk_monotone_cash_homogeneous`: for a probability measure `P` and a
  level `0 < t < 1`, Value at Risk of the law of an almost everywhere measurable position is
  antitone for almost sure order, cash invariant and positively homogeneous; the three parts are
  also `TauCeti.Finance.valueAtRisk_map_le_of_ae_le`, `TauCeti.Finance.valueAtRisk_map_add_const`
  and `TauCeti.Finance.valueAtRisk_map_smul`, the first and the last for every level `t > 0`.
* `TauCeti.Finance.valueAtRisk_map_eq_sInf`: at every level `t > 0`, `valueAtRisk (P.map X) t`
  is the least `m` with `P[X + m < 0] ≤ t`.
* `TauCeti.Finance.exists_valueAtRisk_add_gt`: Value at Risk is not subadditive. At every level
  `0 < t < 1` two independent defaults on a four-point space have
  `VaR_t(X) + VaR_t(Y) < VaR_t(X + Y)`.

The upper quantile is the junk value `0` at levels `t < 0` and `t ≥ 1`, and at `t = 0` for a law
whose support is unbounded below, so the monetary properties are stated at the levels
`0 < t < 1`. For a position that is
not almost everywhere measurable, `P.map X` is a junk Dirac measure, so the statements assume
`AEMeasurable X P`.

## References

* P. Artzner, F. Delbaen, J.-M. Eber, D. Heath, *Coherent measures of risk*, Math. Finance 9
  (1999), 203–228, Definition 3.3 and §3.3.
* C. Acerbi, D. Tasche, *On the coherence of expected shortfall*, J. Banking Finance 26 (2002),
  1487–1503, Definitions 2.1 and 2.2.
* H. Föllmer, A. Schied, *Convex and coherent risk measures*, in Encyclopedia of Quantitative
  Finance, Wiley, 2010, p. 3.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Finance

/-- **Value at Risk** at level `t` of a law `μ` on `ℝ`: minus the upper `t`-quantile of `μ`.
It is the junk value `0` at levels `t < 0` and `t ≥ 1`. -/
noncomputable def valueAtRisk (μ : Measure ℝ) (t : ℝ) : ℝ :=
  -μ.upperQuantile t

/-- Unfolding `valueAtRisk`. -/
theorem valueAtRisk_def (μ : Measure ℝ) (t : ℝ) : valueAtRisk μ t = -μ.upperQuantile t := by
  rw [valueAtRisk]

/-- Value at Risk is the junk value `0` at levels `t < 0`. -/
theorem valueAtRisk_of_neg (μ : Measure ℝ) {t : ℝ} (ht : t < 0) : valueAtRisk μ t = 0 := by
  rw [valueAtRisk_def, Measure.upperQuantile_of_neg μ ht, neg_zero]

/-- Value at Risk is the junk value `0` at levels `t ≥ 1`. -/
theorem valueAtRisk_of_one_le (μ : Measure ℝ) {t : ℝ} (ht : 1 ≤ t) : valueAtRisk μ t = 0 := by
  rw [valueAtRisk_def, Measure.upperQuantile_of_one_le μ ht, neg_zero]

/-- For a probability law `μ` and a level `0 < t < 1`, `VaR_t(μ) ≤ m` exactly when
`μ (-∞, -m) ≤ t`. -/
theorem valueAtRisk_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) {m : ℝ} : valueAtRisk μ t ≤ m ↔ μ.real (Iio (-m)) ≤ t := by
  rw [valueAtRisk_def, neg_le, Measure.le_upperQuantile_iff μ h0 h1]

/-- For a probability law `μ` and a level `0 < t < 1`, `m < VaR_t(μ)` exactly when
`t < μ (-∞, -m)`. -/
theorem lt_valueAtRisk_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) {m : ℝ} : m < valueAtRisk μ t ↔ t < μ.real (Iio (-m)) := by
  rw [valueAtRisk_def, lt_neg, Measure.upperQuantile_lt_iff μ h0 h1]

/-- Value at Risk is antitone in the level on `(0, 1)`. -/
theorem antitoneOn_valueAtRisk (μ : Measure ℝ) : AntitoneOn (valueAtRisk μ) (Ioo 0 1) := by
  rw [funext (valueAtRisk_def μ)]
  exact (Measure.monotoneOn_upperQuantile μ).neg

/-- Value at Risk is measurable as a function of the level. -/
@[fun_prop]
theorem measurable_valueAtRisk (μ : Measure ℝ) : Measurable (valueAtRisk μ) := by
  rw [funext (valueAtRisk_def μ)]
  exact (Measure.measurable_upperQuantile μ).neg

/-- If the negative part of a probability law is integrable, Value at Risk is integrable over the
levels `0 < s < t` for every `t < 1`. -/
theorem integrableOn_valueAtRisk_Ioo_zero (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] {t : ℝ}
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) (h1 : t < 1) :
    IntegrableOn (valueAtRisk μ) (Ioo 0 t) := by
  have hae := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right h1.le)
    (Measure.upperQuantile_ae_eq_quantile μ)
  refine (Measure.integrableOn_quantile_Ioo_zero μ hμ h1).neg.congr ?_
  filter_upwards [hae] with s hs
  rw [Pi.neg_apply, valueAtRisk_def, hs]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {t : ℝ} {X Y : Ω → ℝ}

/-- Value at Risk is antitone for almost sure order: if `X ≤ Y` almost surely, then
`VaR_t(Y) ≤ VaR_t(X)` at every level `t > 0` (at `t ≥ 1` both sides are the junk value `0`). -/
theorem valueAtRisk_map_le_of_ae_le [IsZeroOrProbabilityMeasure P] (h0 : 0 < t)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (h : X ≤ᵐ[P] Y) :
    valueAtRisk (P.map Y) t ≤ valueAtRisk (P.map X) t := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | hP
  · simp
  rcases lt_or_ge t 1 with h1 | h1
  swap
  · rw [valueAtRisk_of_one_le _ h1, valueAtRisk_of_one_le _ h1]
  rw [valueAtRisk_le_iff _ h0 h1, valueAtRisk_def, neg_neg]
  refine le_trans ?_ (Measure.measureReal_Iio_upperQuantile_le (P.map X) h0)
  rw [map_measureReal_apply_of_aemeasurable hY measurableSet_Iio,
    map_measureReal_apply_of_aemeasurable hX measurableSet_Iio, measureReal_def, measureReal_def]
  -- `Y ω < x` implies `X ω < x` wherever `X ω ≤ Y ω`
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (h.mono fun ω hω hy => lt_of_le_of_lt hω hy))

/-- Value at Risk is cash invariant: `VaR_t(X + m) = VaR_t(X) - m` at every level `0 < t < 1`. -/
theorem valueAtRisk_map_add_const [IsProbabilityMeasure P] (h0 : 0 < t) (h1 : t < 1)
    (hX : AEMeasurable X P) (m : ℝ) :
    valueAtRisk (P.map (X + Function.const Ω m)) t = valueAtRisk (P.map X) t - m := by
  have hmap : P.map (X + Function.const Ω m) = (P.map X).map (· + m) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_add_const m).aemeasurable hX).symm
  rw [valueAtRisk_def, valueAtRisk_def, hmap, Measure.upperQuantile_map_of_monotone
    (fun _ _ h ↦ add_le_add_left h m) (continuous_add_const m) h0 h1]
  ring

/-- Value at Risk is positively homogeneous: `VaR_t(c X) = c VaR_t(X)` for `c ≥ 0` at every level
`t > 0` (at `t ≥ 1` both sides are the junk value `0`). -/
theorem valueAtRisk_map_smul [IsProbabilityMeasure P] (h0 : 0 < t) (hX : AEMeasurable X P)
    {c : ℝ} (hc : 0 ≤ c) : valueAtRisk (P.map (c • X)) t = c * valueAtRisk (P.map X) t := by
  rcases lt_or_ge t 1 with h1 | h1
  swap
  · rw [valueAtRisk_of_one_le _ h1, valueAtRisk_of_one_le _ h1, mul_zero]
  have hmap : P.map (c • X) = (P.map X).map (c * ·) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_const_mul c).aemeasurable hX).symm
  rw [valueAtRisk_def, valueAtRisk_def, hmap, Measure.upperQuantile_map_const_mul hc h0 h1,
    mul_neg]

/-- On any probability space and at every level `0 < t < 1`, Value at Risk of the law of an
almost everywhere measurable position is antitone for almost sure order, cash invariant and
positively homogeneous. -/
theorem valueAtRisk_monotone_cash_homogeneous (P : Measure Ω) [IsProbabilityMeasure P]
    (h0 : 0 < t) (h1 : t < 1) :
    (∀ X Y : Ω → ℝ, AEMeasurable X P → AEMeasurable Y P → X ≤ᵐ[P] Y →
        valueAtRisk (P.map Y) t ≤ valueAtRisk (P.map X) t) ∧
      (∀ X : Ω → ℝ, AEMeasurable X P → ∀ m : ℝ,
        valueAtRisk (P.map (X + Function.const Ω m)) t = valueAtRisk (P.map X) t - m) ∧
      (∀ X : Ω → ℝ, AEMeasurable X P → ∀ c : ℝ, 0 ≤ c →
        valueAtRisk (P.map (c • X)) t = c * valueAtRisk (P.map X) t) :=
  ⟨fun _ _ hX hY h ↦ valueAtRisk_map_le_of_ae_le h0 hX hY h,
    fun _ hX m ↦ valueAtRisk_map_add_const h0 h1 hX m,
    fun _ hX _ hc ↦ valueAtRisk_map_smul h0 hX hc⟩

/-- At every level `t > 0`, Value at Risk of the law of an almost everywhere measurable position
`X` is the least constant `m` with `P[X + m < 0] ≤ t` (at `t ≥ 1` both sides are the junk
value `0`). -/
theorem valueAtRisk_map_eq_sInf [IsProbabilityMeasure P] (h0 : 0 < t) (hX : AEMeasurable X P) :
    valueAtRisk (P.map X) t = sInf {m : ℝ | P.real {ω | X ω + m < 0} ≤ t} := by
  rcases lt_or_ge t 1 with h1 | h1
  swap
  · have huniv : {m : ℝ | P.real {ω | X ω + m < 0} ≤ t} = univ :=
      eq_univ_of_forall fun m => measureReal_le_one.trans h1
    rw [huniv, Real.sInf_univ, valueAtRisk_of_one_le _ h1]
  have hset : {m : ℝ | P.real {ω | X ω + m < 0} ≤ t} = Ici (valueAtRisk (P.map X) t) := by
    ext m
    have hpre : {ω | X ω + m < 0} = X ⁻¹' Iio (-m) := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_Iio, lt_neg_iff_add_neg]
    rw [mem_ofPred_eq, hpre, ← map_measureReal_apply_of_aemeasurable hX measurableSet_Iio,
      mem_Ici, valueAtRisk_le_iff _ h0 h1]
  rw [hset, csInf_Ici]

/-! ### Value at Risk is not subadditive -/

/-- **Value at Risk is not subadditive**: at every level `0 < t < 1` there are a probability
measure on a four-point space and two positions whose sum has larger Value at Risk than the sum
of their Values at Risk. The positions are two independent defaults, each losing `1` with
probability `t`: each alone has Value at Risk `0`, and their sum has Value at Risk `1`. -/
theorem exists_valueAtRisk_add_gt {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ (P : Measure (Fin 2 × Fin 2)) (_ : IsProbabilityMeasure P) (X Y : Fin 2 × Fin 2 → ℝ),
      valueAtRisk (P.map X) t + valueAtRisk (P.map Y) t < valueAtRisk (P.map (X + Y)) t := by
  -- each coordinate is `1` (default) with probability `t`
  set B := bernoulliMeasure (1 : Fin 2) 0 ⟨t, h0.le, h1.le⟩
  have hB1 : B.real {1} = t :=
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by decide)
  have hB0 : B.real {0} = 1 - t :=
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by decide) rfl
  set P := B.prod B
  let X : Fin 2 × Fin 2 → ℝ := fun ω ↦ if ω.1 = 1 then -1 else 0
  let Y : Fin 2 × Fin 2 → ℝ := fun ω ↦ if ω.2 = 1 then -1 else 0
  refine ⟨P, inferInstance, X, Y, ?_⟩
  have hX : X ⁻¹' Iio 0 = {1} ×ˢ univ := by
    ext ⟨a, b⟩; fin_cases a <;> simp [X]
  have hY : Y ⁻¹' Iio 0 = univ ×ˢ {1} := by
    ext ⟨a, b⟩; fin_cases b <;> simp [Y]
  have hXY : (X + Y) ⁻¹' Iic (-1) = ({0} ×ˢ {0})ᶜ := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> norm_num [X, Y]
  have hVX : valueAtRisk (P.map X) t ≤ 0 := by
    rw [valueAtRisk_le_iff _ h0 h1, neg_zero,
      map_measureReal_apply (measurable_of_finite X) measurableSet_Iio, hX,
      measureReal_prod_prod, hB1, probReal_univ, mul_one]
  have hVY : valueAtRisk (P.map Y) t ≤ 0 := by
    rw [valueAtRisk_le_iff _ h0 h1, neg_zero,
      map_measureReal_apply (measurable_of_finite Y) measurableSet_Iio, hY,
      measureReal_prod_prod, hB1, probReal_univ, one_mul]
  have hVXY : 1 ≤ valueAtRisk (P.map (X + Y)) t := by
    rw [valueAtRisk_def, le_neg]
    refine Measure.upperQuantile_le_of_lt_cdf _ h0 ?_
    rw [cdf_eq_real, map_measureReal_apply (measurable_of_finite _) measurableSet_Iic, hXY,
      measureReal_compl (measurableSet_singleton _ |>.prod (measurableSet_singleton _)),
      probReal_univ, measureReal_prod_prod, hB0]
    nlinarith
  linarith

end TauCeti.Finance
