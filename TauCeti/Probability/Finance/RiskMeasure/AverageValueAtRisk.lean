/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.Finance.RiskMeasure.ValueAtRisk
import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Average Value at Risk: the Rockafellar–Uryasev formula and the dual representation

The **Average Value at Risk** of a law `μ` on `ℝ` at level `t` is the average of Value at Risk
over the levels below `t`,

`AVaR_t(μ) = t⁻¹ ∫_(0, t) VaR_s(μ) ds`.

For a probability law whose negative part is integrable and a level `0 < t < 1`, it is the least
value of the convex function `g(z) = z + t⁻¹ ∫ max(-x - z, 0) dμ(x)`, and the minimizers of `g` are
exactly the points of the interval `[VaR_t(μ), -q⁻(t)]`, where `q⁻` is the lower quantile
(the **Rockafellar–Uryasev formula**). In particular `VaR_t(μ) ≤ AVaR_t(μ)`.

The proof compares values of `g` directly. For all `z`, `z'`, the increment `g z - g z'` lies
between `(z - z') (1 - t⁻¹ μ(-∞, -z'))` and `(z - z') (1 - t⁻¹ μ(-∞, -z])`
(`MeasureTheory.Integrable.integral_max_neg_sub_sub_le_mul_measureReal_Iio` and
`MeasureTheory.Integrable.mul_measureReal_Iic_le_integral_max_neg_sub_sub`), which identifies the
minimizers through the Galois characterizations of the two quantiles. At the minimizer
`z = VaR_t(μ) = -q⁺(t)`, inverse transform sampling writes the integral as an integral over the
levels in `(0, t)`. The upper and lower quantiles agree at almost every level
(`MeasureTheory.Measure.upperQuantile_ae_eq_quantile`), which also gives `AVaR_1(μ) = -∫ x dμ`.

For an integrable position `X` on a probability space `(Ω, P)` and `0 < t ≤ 1`, Average Value at
Risk of the law of `X` is also the greatest expected loss `E_Q[-X]` over the probability measures
`Q` with `t • Q ≤ P`, the **dual representation**. Every such `Q` has
`E_Q[-X] ≤ z + t⁻¹ E_P[(-X - z)⁺]` for all `z`, which bounds `E_Q[-X]` by the Rockafellar–Uryasev
minimum. For `t < 1` the bound is attained by the measure with density
`t⁻¹ (1_{X < q} + κ 1_{X = q})`, where `q` is the upper `t`-quantile of the law and `κ ∈ [0, 1]`
makes the total mass one; at `t = 1` the only such `Q` is `P`.

## Main definitions

* `TauCeti.Finance.averageValueAtRisk μ t`: the Average Value at Risk at level `t`.

## Main results

* `TauCeti.Finance.averageValueAtRisk_eq_neg_setIntegral_quantile`: Average Value at Risk is minus
  the average of the lower quantile over the levels below `t`.
* `TauCeti.Finance.averageValueAtRisk_one`: `AVaR_1(μ) = -∫ x dμ`.
* `TauCeti.Finance.isLeast_averageValueAtRisk`: the Rockafellar–Uryasev formula and the interval
  of minimizers.
* `TauCeti.Finance.valueAtRisk_le_averageValueAtRisk`: `VaR_t(μ) ≤ AVaR_t(μ)`.
* `TauCeti.Finance.integral_neg_le_averageValueAtRisk`: `E_Q[-X] ≤ AVaR_t(P.map X)` whenever
  `t • Q ≤ P`.
* `TauCeti.Finance.isGreatest_integral_averageValueAtRisk`: the dual representation, with the
  maximum attained.

## References

* C. Acerbi, D. Tasche, *On the coherence of expected shortfall*, J. Banking Finance 26 (2002),
  1487–1503, Definitions 2.5 and 2.6, Proposition 4.2 and Corollary 4.3.
* R. T. Rockafellar, S. Uryasev, *Conditional value-at-risk for general loss distributions*,
  J. Banking Finance 26 (2002), 1443–1471, Theorem 10.
* H. Föllmer, A. Schied, *Convex and coherent risk measures*, in Encyclopedia of Quantitative
  Finance, Wiley, 2010, equation (2.1), p. 3, and equation (5.5), p. 6, the dual representation
  for bounded positions.
* R. Coelho, *formal-mathfin* (Lean 4), release v1.11.0, November 2026, states the dual of
  expected shortfall over bounded densities in the loss convention; it is a prior formalization,
  and nothing here is taken from it.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Finance

/-- **Average Value at Risk** at level `t` of a law `μ` on `ℝ`: the average
`t⁻¹ ∫_(0, t) VaR_s(μ) ds` of Value at Risk over the levels `0 < s < t`. -/
noncomputable def averageValueAtRisk (μ : Measure ℝ) (t : ℝ) : ℝ :=
  t⁻¹ * ∫ s in Ioo 0 t, valueAtRisk μ s

/-- The defining formula of Average Value at Risk. -/
theorem averageValueAtRisk_def (μ : Measure ℝ) (t : ℝ) :
    averageValueAtRisk μ t = t⁻¹ * ∫ s in Ioo 0 t, valueAtRisk μ s :=
  (rfl)

variable {μ : Measure ℝ} {t : ℝ}

/-- At nonpositive levels the averaging interval is empty, so Average Value at Risk is zero. -/
@[simp]
theorem averageValueAtRisk_of_nonpos (μ : Measure ℝ) (ht : t ≤ 0) :
    averageValueAtRisk μ t = 0 := by
  simp [averageValueAtRisk_def, Ioo_eq_empty ht.not_gt]

/-- Average Value at Risk is minus the average of the lower quantile over the levels `0 < s < t`:
the upper quantile in the definition may be replaced by the lower one. Above the level `1` both
quantiles are the junk value `0`. -/
theorem averageValueAtRisk_eq_neg_setIntegral_quantile (μ : Measure ℝ) (t : ℝ) :
    averageValueAtRisk μ t = -(t⁻¹ * ∫ s in Ioo 0 t, μ.quantile s) := by
  have hae := Measure.upperQuantile_ae_eq_quantile μ
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
  rw [averageValueAtRisk_def, ← mul_neg, ← integral_neg]
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [hae, (countable_singleton (1 : ℝ)).ae_notMem volume] with s hs hs1 hst
  rcases lt_or_gt_of_ne (mem_singleton_iff.not.1 hs1) with h | h
  · rw [valueAtRisk_def, hs ⟨hst.1, h⟩]
  · rw [valueAtRisk_of_one_le μ h.le, Measure.quantile_of_one_lt μ h, neg_zero]

/-- **Average Value at Risk at level one** is minus the mean: `AVaR_1(μ) = -∫ x dμ`. Both sides are
the junk value `0` when the law has no finite first moment. -/
@[simp]
theorem averageValueAtRisk_one (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] :
    averageValueAtRisk μ 1 = -∫ x, x ∂μ := by
  rw [averageValueAtRisk_eq_neg_setIntegral_quantile μ 1, inv_one, one_mul,
    Measure.setIntegral_quantile_eq_integral]

/-- Bounds for the increments of the Rockafellar–Uryasev function
`g z = z + t⁻¹ ∫ max (-x - z) 0 dμ`: for `t > 0`, the increment `g z - g z'` lies
between `(z - z') (1 - t⁻¹ μ (-∞, -z'))` and `(z - z') (1 - t⁻¹ μ (-∞, -z])`. -/
private theorem increment_bounds [IsFiniteMeasure μ] (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ)
    (h0 : 0 < t) (z z' : ℝ) :
    (z - z') * (1 - t⁻¹ * μ.real (Iio (-z'))) ≤
        (z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ) - (z' + t⁻¹ * ∫ x, max (-x - z') 0 ∂μ) ∧
      (z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ) - (z' + t⁻¹ * ∫ x, max (-x - z') 0 ∂μ) ≤
        (z - z') * (1 - t⁻¹ * μ.real (Iic (-z))) := by
  have ht : 0 < t⁻¹ := inv_pos.2 h0
  have h₁ := mul_le_mul_of_nonneg_left
    (hμ.mul_measureReal_Iic_le_integral_max_neg_sub_sub z z') ht.le
  have h₂ := mul_le_mul_of_nonneg_left
    (hμ.integral_max_neg_sub_sub_le_mul_measureReal_Iio z z') ht.le
  constructor <;> nlinarith

/-- The value of the Rockafellar–Uryasev function at `z = VaR_t(μ) = -q⁺(t)` is
`-t⁻¹ ∫_(0, t) q⁻(s) ds`, by inverse transform sampling. -/
private theorem value_at_valueAtRisk [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) (h0 : 0 < t) (h1 : t < 1) :
    valueAtRisk μ t + t⁻¹ * ∫ x, max (-x - valueAtRisk μ t) 0 ∂μ = averageValueAtRisk μ t := by
  set Q := μ.upperQuantile t
  set φ : ℝ → ℝ := fun s ↦ max (-μ.quantile s - -Q) 0
  -- Inverse transform sampling turns the integral into an integral over levels.
  have hmap := Measure.measurePreserving_quantile μ
  have hμQ : Integrable (fun x : ℝ ↦ max (-x - -Q) 0) μ := (integrable_max_neg_sub_iff _).2 hμ
  have hint : IntegrableOn φ (Ioo 0 1) :=
    hmap.integrable_comp_of_integrable hμQ
  have htrans : ∫ x, max (-x - -Q) 0 ∂μ = ∫ s in Ioo 0 1, φ s :=
    (hmap.hasLaw.integral_comp hμQ.aestronglyMeasurable).symm
  -- Below the level `t` the integrand is `Q - q⁻(s)`, above it `0`.
  have hbelow : ∀ s ∈ Ioo 0 t, φ s = Q - μ.quantile s := fun s hs ↦ by
    have := (Measure.monotoneOn_quantile μ ⟨hs.1, hs.2.trans h1⟩ ⟨h0, h1⟩ hs.2.le).trans
      (Measure.quantile_le_upperQuantile μ h0 h1)
    simp only [φ]
    rw [max_eq_left (by linarith)]
    ring
  have habove : ∀ s ∈ Ioo t 1, φ s = 0 := fun s hs ↦
    max_eq_right (by linarith [Measure.upperQuantile_le_quantile μ h0 hs.1 hs.2])
  have hsplit : ∫ s in Ioo 0 1, φ s = (∫ s in Ioc 0 t, φ s) + ∫ s in Ioo t 1, φ s := by
    rw [← Ioc_union_Ioo_eq_Ioo h0.le h1]
    exact setIntegral_union (Ioc_disjoint_Ioi_same.mono_right Ioo_subset_Ioi_self)
      measurableSet_Ioo (hint.mono_set (Ioc_subset_Ioo_right h1))
      (hint.mono_set (Ioo_subset_Ioo_left h0.le))
  have hupper : ∫ s in Ioo t 1, φ s = 0 := setIntegral_eq_zero_of_forall_eq_zero habove
  have hlower : ∫ s in Ioc 0 t, φ s = t * Q - ∫ s in Ioo 0 t, μ.quantile s := by
    rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hbelow,
      integral_sub (integrableOn_const (by simp)) (Measure.integrableOn_quantile_Ioo_zero μ hμ h1)]
    simp [Real.volume_real_Ioo_of_le h0.le]
  rw [averageValueAtRisk_eq_neg_setIntegral_quantile μ t, valueAtRisk_def, htrans, hsplit,
    hupper, add_zero, hlower]
  field_simp
  ring

/-- The points of `[VaR_t(μ), -q⁻(t)]` minimize the Rockafellar–Uryasev function: there
`μ (-∞, -z₀) ≤ t ≤ μ (-∞, -z₀]`. -/
private theorem le_of_mem_Icc [IsProbabilityMeasure μ] (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ)
    (h0 : 0 < t) (h1 : t < 1) {z₀ : ℝ} (hz₀ : z₀ ∈ Icc (valueAtRisk μ t) (-μ.quantile t)) (z : ℝ) :
    z₀ + t⁻¹ * ∫ x, max (-x - z₀) 0 ∂μ ≤ z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ := by
  have hQ := (valueAtRisk_le_iff μ h0 h1).1 hz₀.1
  have hq : t ≤ μ.real (Iic (-z₀)) := by
    rw [← cdf_eq_real, ← Measure.quantile_le_iff μ h0 h1]
    linarith [hz₀.2]
  rcases le_total z₀ z with hz | hz
  · have := (increment_bounds hμ h0 z z₀).1
    have : t⁻¹ * μ.real (Iio (-z₀)) ≤ 1 := by
      rw [inv_mul_le_iff₀ h0]
      linarith
    nlinarith
  · have := (increment_bounds hμ h0 z₀ z).2
    have : 1 ≤ t⁻¹ * μ.real (Iic (-z₀)) := by
      rw [le_inv_mul_iff₀ h0]
      linarith
    nlinarith

/-- Value at Risk belongs to the interval of minimizers. -/
private theorem valueAtRisk_mem_Icc (μ : Measure ℝ) (h0 : 0 < t) (h1 : t < 1) :
    valueAtRisk μ t ∈ Icc (valueAtRisk μ t) (-μ.quantile t) := by
  rw [valueAtRisk_def]
  exact ⟨le_rfl, neg_le_neg (Measure.quantile_le_upperQuantile μ h0 h1)⟩

/-- The points outside `[VaR_t(μ), -q⁻(t)]` do not minimize the Rockafellar–Uryasev function: its
value there exceeds its value at `VaR_t(μ)`. -/
private theorem lt_of_notMem_Icc [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) (h0 : 0 < t) (h1 : t < 1) {z : ℝ}
    (hz : z ∉ Icc (valueAtRisk μ t) (-μ.quantile t)) :
    valueAtRisk μ t + t⁻¹ * ∫ x, max (-x - valueAtRisk μ t) 0 ∂μ <
      z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ := by
  have hle : ∀ y, μ.real (Iio y) ≤ μ.real (Iic y) := fun y ↦ measureReal_mono Iio_subset_Iic_self
  have hV := valueAtRisk_mem_Icc μ h0 h1
  rcases not_and_or.1 hz with hz | hz <;> push Not at hz
  · -- Left of `VaR_t`: the function decreases on `[z, z₁]` with `z₁` halfway to `VaR_t`.
    set z₁ := (z + valueAtRisk μ t) / 2 with hz₁
    have hlt : t < μ.real (Iio (-z₁)) :=
      (lt_valueAtRisk_iff μ h0 h1).1 (by rw [hz₁]; linarith)
    have := (increment_bounds hμ h0 z₁ z).2
    have : 1 < t⁻¹ * μ.real (Iic (-z₁)) := by
      rw [lt_inv_mul_iff₀ h0]
      linarith [hle (-z₁)]
    have hzz : 0 < z₁ - z := by rw [hz₁]; linarith
    linarith [le_of_mem_Icc hμ h0 h1 hV z₁, mul_neg_of_pos_of_neg hzz (by linarith : 1 - t⁻¹ *
      μ.real (Iic (-z₁)) < 0)]
  · -- Right of `-q⁻(t)`: the function increases on `[z₁, z]` with `z₁` halfway to `-q⁻(t)`.
    set z₁ := (z + -μ.quantile t) / 2 with hz₁
    have hlt : μ.real (Iic (-z₁)) < t := by
      rw [← cdf_eq_real, ← not_le, ← Measure.quantile_le_iff μ h0 h1, hz₁]
      exact not_le.2 (by linarith)
    have := (increment_bounds hμ h0 z z₁).1
    have : t⁻¹ * μ.real (Iio (-z₁)) < 1 := by
      rw [inv_mul_lt_iff₀ h0]
      linarith [hle (-z₁)]
    have hzz : 0 < z - z₁ := by rw [hz₁]; linarith
    linarith [le_of_mem_Icc hμ h0 h1 hV z₁,
      mul_pos hzz (by linarith : 0 < 1 - t⁻¹ * μ.real (Iio (-z₁)))]

/-- **The Rockafellar–Uryasev formula.** For a probability law `μ` on `ℝ` whose negative part is
integrable and a level `0 < t < 1`, Average Value at Risk is the least value of
`z ↦ z + t⁻¹ ∫ max (-x - z) 0 dμ`, and the points where this least value is attained are exactly
those of the interval from `VaR_t(μ)` to minus the lower quantile `-q⁻(t)`. -/
theorem isLeast_averageValueAtRisk (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    IsLeast (range fun z : ℝ ↦ z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ) (averageValueAtRisk μ t) ∧
      {z : ℝ | z + t⁻¹ * ∫ x, max (-x - z) 0 ∂μ = averageValueAtRisk μ t} =
        Icc (valueAtRisk μ t) (-μ.quantile t) := by
  have hV := valueAtRisk_mem_Icc μ h0 h1
  rw [← value_at_valueAtRisk hμ h0 h1]
  refine ⟨⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact le_of_mem_Icc hμ h0 h1 hV z
  · ext z
    refine ⟨fun hz ↦ by_contra fun h ↦ (lt_of_notMem_Icc hμ h0 h1 h).ne' hz, fun hz ↦ ?_⟩
    exact le_antisymm (le_of_mem_Icc hμ h0 h1 hz _) (le_of_mem_Icc hμ h0 h1 hV z)

/-- **Value at Risk is at most Average Value at Risk.** For a probability law with integrable
negative part and a level `0 < t < 1`, `VaR_t(μ) ≤ AVaR_t(μ)`. For the zero measure both sides are
the junk value `0`. -/
theorem valueAtRisk_le_averageValueAtRisk (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) (h0 : 0 < t) (h1 : t < 1) :
    valueAtRisk μ t ≤ averageValueAtRisk μ t := by
  have hmono := setIntegral_mono_on (integrableOn_const (C := valueAtRisk μ t) (by simp))
    (integrableOn_valueAtRisk_Ioo_zero μ hμ h1) measurableSet_Ioo
    fun s hs ↦ antitoneOn_valueAtRisk μ ⟨hs.1, hs.2.trans h1⟩ ⟨h0, h1⟩ hs.2.le
  rw [setIntegral_const, Real.volume_real_Ioo_of_le h0.le, sub_zero, smul_eq_mul] at hmono
  rwa [averageValueAtRisk_def, le_inv_mul_iff₀ h0]

/-! ### The dual representation -/

section Dual

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- An integrable function under `P` is integrable under every `Q` with `t • Q ≤ P`, `t > 0`. -/
private theorem integrable_of_ofReal_smul_le {Q : Measure Ω} {f : Ω → ℝ} (h0 : 0 < t)
    (hQ : ENNReal.ofReal t • Q ≤ P) (hf : Integrable f P) : Integrable f Q :=
  (integrable_smul_measure (ENNReal.ofReal_pos.2 h0).ne' ENNReal.ofReal_ne_top).1
    (hf.mono_measure hQ)

/-- Average Value at Risk at level one of the law of `X` is the expected loss `E_P[-X]`. -/
private theorem averageValueAtRisk_map_one [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    averageValueAtRisk (P.map X) 1 = ∫ ω, -X ω ∂P := by
  have := (Measure.isProbabilityMeasure_map_iff hX).2 ‹_›
  rw [averageValueAtRisk_one,
    integral_map hX (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _), integral_neg]

/-- The Rockafellar–Uryasev formula `isLeast_averageValueAtRisk` for the law of an integrable
position `X`, with the integrals pulled back to `Ω`. -/
private theorem isLeast_averageValueAtRisk_map [IsProbabilityMeasure P] (hX : Integrable X P)
    (h0 : 0 < t) (h1 : t < 1) :
    IsLeast (range fun z : ℝ ↦ z + t⁻¹ * ∫ ω, max (-X ω - z) 0 ∂P)
        (averageValueAtRisk (P.map X) t) ∧
      {z : ℝ | z + t⁻¹ * ∫ ω, max (-X ω - z) 0 ∂P = averageValueAtRisk (P.map X) t} =
        Icc (valueAtRisk (P.map X) t) (-(P.map X).quantile t) := by
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 ‹_›
  have e (z : ℝ) : ∫ x, max (-x - z) 0 ∂(P.map X) = ∫ ω, max (-X ω - z) 0 ∂P :=
    integral_map hX.aemeasurable (by fun_prop)
  simpa only [e] using isLeast_averageValueAtRisk _
    ((integrable_map_measure (by fun_prop) hX.aemeasurable).2 hX.neg.pos_part) h0 h1

/-- The weak duality bound: if `t • Q ≤ P` for a probability measure `Q` and a level `t > 0`,
then `E_Q[-X] ≤ z + t⁻¹ E_P[(-X - z)⁺]` for every `z`. -/
private theorem integral_neg_le_add_integral_max [IsFiniteMeasure P] (hX : Integrable X P)
    (h0 : 0 < t) {Q : Measure Ω} [IsProbabilityMeasure Q] (hQ : ENNReal.ofReal t • Q ≤ P) (z : ℝ) :
    ∫ ω, -X ω ∂Q ≤ z + t⁻¹ * ∫ ω, max (-X ω - z) 0 ∂P := by
  have hXQ : Integrable X Q := integrable_of_ofReal_smul_le h0 hQ hX
  -- `E_Q[(-X - z)⁺] ≤ t⁻¹ E_P[(-X - z)⁺]`, since `t • Q ≤ P`.
  have hmono := integral_mono_measure hQ (ae_of_all _ fun ω ↦ le_max_right (-X ω - z) 0)
    (hX.neg.sub (integrable_const z)).pos_part
  rw [integral_smul_measure, ENNReal.toReal_ofReal h0.le, smul_eq_mul, ← le_inv_mul_iff₀ h0]
    at hmono
  have hsub : ∫ ω, -X ω ∂Q = z + ∫ ω, (-X ω - z) ∂Q := by
    have h := integral_sub hXQ.neg (integrable_const z)
    simp only [Pi.neg_apply] at h
    rw [h]
    simp
  rw [hsub]
  gcongr
  exact (integral_mono (hXQ.neg.sub (integrable_const z))
    (hXQ.neg.sub (integrable_const z)).pos_part fun ω ↦ le_max_left _ _).trans hmono

/-- **Weak duality for Average Value at Risk.** For a probability measure `P`, an integrable
position `X`, a level `t > 0` and a probability measure `Q` with `t • Q ≤ P`, the expected loss
under `Q` is at most Average Value at Risk: `E_Q[-X] ≤ AVaR_t(P.map X)`. Such a `Q` exists only
for `t ≤ 1`. -/
theorem integral_neg_le_averageValueAtRisk [IsProbabilityMeasure P] (hX : Integrable X P)
    (h0 : 0 < t) {Q : Measure Ω} [IsProbabilityMeasure Q] (hQ : ENNReal.ofReal t • Q ≤ P) :
    ∫ ω, -X ω ∂Q ≤ averageValueAtRisk (P.map X) t := by
  rcases lt_or_ge t 1 with h1 | h1
  · obtain ⟨z, hz⟩ := (isLeast_averageValueAtRisk_map hX h0 h1).1.1
    rw [← hz]
    exact integral_neg_le_add_integral_max hX h0 hQ z
  · -- The mass of `t • Q` gives `t ≤ 1`, so `t = 1` and `Q ≤ P` forces `Q = P`.
    obtain rfl : t = 1 := le_antisymm (by simpa using hQ univ) h1
    rw [ENNReal.ofReal_one, one_smul] at hQ
    rw [Measure.eq_of_le_of_isProbabilityMeasure hQ, averageValueAtRisk_map_one hX.aemeasurable]

/-- If `a ≤ t ≤ a + b` with `0 ≤ b`, then `a + κ b = t` for some `κ ∈ [0, 1]`. -/
private theorem exists_mem_Icc_add_mul_eq {a b : ℝ} (hb : 0 ≤ b) (ha : a ≤ t) (hab : t ≤ a + b) :
    ∃ κ ∈ Icc (0 : ℝ) 1, a + κ * b = t := by
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
  · refine ⟨(t - a) / b, ⟨div_nonneg (by linarith) hb.le, div_le_one_of_le₀ (by linarith) hb.le⟩,
      ?_⟩
    field_simp
    ring

/-- **The maximizing measure.** Let `Y` be measurable and integrable, `t > 0`, and `q` a point
with `P(Y < q) ≤ t ≤ P(Y ≤ q)`. The probability measure `Q` with density
`t⁻¹ (1_{Y < q} + κ 1_{Y = q})` with respect to `P`, for a suitable `κ ∈ [0, 1]`, satisfies
`t • Q ≤ P` and `E_Q[q - Y] = t⁻¹ E_P[(q - Y)⁺]`. -/
private theorem exists_smul_le_integral_sub_eq [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hYi : Integrable Y P) (h0 : 0 < t) {q : ℝ} (ha : P.real (Y ⁻¹' Iio q) ≤ t)
    (hab : t ≤ P.real (Y ⁻¹' Iio q) + P.real (Y ⁻¹' {q})) :
    ∃ Q : ProbabilityMeasure Ω, ENNReal.ofReal t • (Q : Measure Ω) ≤ P ∧
      ∫ ω, (q - Y ω) ∂(Q : Measure Ω) = t⁻¹ * ∫ ω, max (q - Y ω) 0 ∂P := by
  set A := Y ⁻¹' Iio q
  set B := Y ⁻¹' {q}
  have hA : MeasurableSet A := hY measurableSet_Iio
  have hB : MeasurableSet B := hY (measurableSet_singleton q)
  have hAB : Disjoint A B := (disjoint_singleton_right.2 (lt_irrefl q)).preimage Y
  obtain ⟨κ, ⟨hκ0, hκ1⟩, hκ⟩ := exists_mem_Icc_add_mul_eq measureReal_nonneg ha hab
  -- The measure `ν = t • Q = P|_A + κ P|_B`.
  set ν := P.restrict A + ENNReal.ofReal κ • P.restrict B
  have hν : ν ≤ P := fun s ↦ calc
    ν s = P.restrict A s + ENNReal.ofReal κ * P.restrict B s := by
      rw [add_apply, smul_apply, smul_eq_mul]
    _ ≤ P.restrict A s + P.restrict B s := by
      gcongr
      exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 hκ1)
    _ = P.restrict (A ∪ B) s := by rw [Measure.restrict_union hAB hB, add_apply]
    _ ≤ P s := Measure.restrict_le_self s
  have hνuniv : ν univ = ENNReal.ofReal t := by
    simp only [ν, add_apply, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    rw [← hκ, ENNReal.ofReal_add measureReal_nonneg (mul_nonneg hκ0 measureReal_nonneg),
      ENNReal.ofReal_mul hκ0, ofReal_measureReal, ofReal_measureReal]
  have hc0 : ENNReal.ofReal t ≠ 0 := by simpa using h0
  have hQ : IsProbabilityMeasure ((ENNReal.ofReal t)⁻¹ • ν) :=
    ⟨by rw [smul_apply, hνuniv, smul_eq_mul, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top]⟩
  refine ⟨⟨_, hQ⟩, ?_, ?_⟩
  · rwa [ProbabilityMeasure.coe_mk, smul_smul, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top,
      one_smul]
  -- The atom `B` does not contribute, since `q - Y = 0` there.
  have hf : Integrable (fun ω ↦ q - Y ω) P := (integrable_const q).sub hYi
  have hB0 : ∫ ω in B, (q - Y ω) ∂P = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
      simp [Set.mem_singleton_iff.1 (Set.mem_preimage.1 hω)]
  have hA' : ∫ ω in A, (q - Y ω) ∂P = ∫ ω, max (q - Y ω) 0 ∂P := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    by_cases h : Y ω < q
    · rw [indicator_of_mem (Set.mem_preimage.2 h), max_eq_left (sub_nonneg.2 h.le)]
    · rw [indicator_of_notMem (fun hA ↦ h (Set.mem_preimage.1 hA)),
        max_eq_right (sub_nonpos.2 (not_lt.1 h))]
  rw [ProbabilityMeasure.coe_mk, integral_smul_measure, integral_add_measure hf.restrict
    (hf.restrict.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, hB0, hA',
    ENNReal.toReal_inv, ENNReal.toReal_ofReal h0.le]
  simp

/-- **The maximizer of the dual problem.** For `0 < t < 1`, let `q` be the upper `t`-quantile of
the law of `X`. The probability measure `Q` with density `t⁻¹ (1_{X < q} + κ 1_{X = q})` with
respect to `P`, where `κ ∈ [0, 1]` is chosen so that `Q` has mass one, satisfies `t • Q ≤ P` and
`E_Q[-X] = AVaR_t(P.map X)`. -/
private theorem exists_integral_neg_eq_averageValueAtRisk [IsProbabilityMeasure P]
    (hX : Integrable X P) (h0 : 0 < t) (h1 : t < 1) :
    ∃ Q : ProbabilityMeasure Ω, ENNReal.ofReal t • (Q : Measure Ω) ≤ P ∧
      ∫ ω, -X ω ∂(Q : Measure Ω) = averageValueAtRisk (P.map X) t := by
  -- Replace `X` by a measurable version `Y`; it has the same law.
  set Y := hX.aemeasurable.mk X
  have hY : Measurable Y := hX.aemeasurable.measurable_mk
  have hXY : X =ᵐ[P] Y := hX.aemeasurable.ae_eq_mk
  have hYi : Integrable Y P := hX.congr hXY
  rw [Measure.map_congr hXY]
  have := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 ‹_›
  -- The upper quantile `q` has `P(Y < q) ≤ t ≤ P(Y ≤ q)`.
  set q := (P.map Y).upperQuantile t
  have ha : P.real (Y ⁻¹' Iio q) ≤ t := by
    rw [← map_measureReal_apply hY measurableSet_Iio]
    exact Measure.measureReal_Iio_upperQuantile_le _ h0
  have hab : t ≤ P.real (Y ⁻¹' Iio q) + P.real (Y ⁻¹' {q}) := by
    rw [← map_measureReal_apply hY measurableSet_Iio,
      ← map_measureReal_apply hY (measurableSet_singleton q),
      ← measureReal_union (disjoint_singleton_right.2 (lt_irrefl q)) (measurableSet_singleton q),
      Iio_union_right, ← cdf_eq_real]
    exact Measure.le_cdf_upperQuantile _ h1
  obtain ⟨Q, hQ, hQint⟩ := exists_smul_le_integral_sub_eq hY hYi h0 ha hab
  refine ⟨Q, hQ, ?_⟩
  have hQP : (Q : Measure Ω) ≪ P :=
    (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.2 h0).ne').trans
      (Measure.absolutelyContinuous_of_le hQ)
  have hYQ : Integrable Y Q := integrable_of_ofReal_smul_le h0 hQ hYi
  -- At `z = VaR_t = -q` the Rockafellar–Uryasev function takes the value `AVaR_t`.
  have hV := valueAtRisk_mem_Icc (P.map Y) h0 h1
  rw [← (isLeast_averageValueAtRisk_map hYi h0 h1).2, mem_ofPred_eq, valueAtRisk_def] at hV
  simp only [neg_sub_neg] at hV
  have hXQ : ∫ ω, -X ω ∂(Q : Measure Ω) = ∫ ω, -Y ω ∂(Q : Measure Ω) := by
    refine integral_congr_ae ?_
    filter_upwards [hQP.ae_eq hXY] with ω hω
    rw [hω]
  rw [hXQ, ← hV, ← hQint, integral_sub (integrable_const q) hYQ, integral_neg]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- **The dual representation of Average Value at Risk.** For a probability measure `P`, an
integrable position `X` and a level `0 < t ≤ 1`, `AVaR_t(P.map X)` is the greatest expected loss
`E_Q[-X]` over the probability measures `Q` with `t • Q ≤ P`. At `t = 1` the only such `Q` is `P`
itself. -/
theorem isGreatest_integral_averageValueAtRisk [IsProbabilityMeasure P] (hX : Integrable X P)
    (h0 : 0 < t) (h1 : t ≤ 1) :
    IsGreatest ((fun Q : ProbabilityMeasure Ω ↦ ∫ ω, -X ω ∂(Q : Measure Ω)) ''
      {Q | ENNReal.ofReal t • (Q : Measure Ω) ≤ P}) (averageValueAtRisk (P.map X) t) := by
  refine ⟨?_, ?_⟩
  · rcases h1.lt_or_eq with h1 | rfl
    · exact exists_integral_neg_eq_averageValueAtRisk hX h0 h1
    · have hP : ENNReal.ofReal 1 • ((⟨P, ‹_›⟩ : ProbabilityMeasure Ω) : Measure Ω) ≤ P := by simp
      refine ⟨⟨P, ‹_›⟩, hP, ?_⟩
      exact (averageValueAtRisk_map_one hX.aemeasurable).symm
  · rintro _ ⟨Q, hQ, rfl⟩
    exact integral_neg_le_averageValueAtRisk hX h0 hQ

end Dual

end TauCeti.Finance
