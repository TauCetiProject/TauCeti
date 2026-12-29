/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Moments.Determinacy
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Gamma laws of homogeneous weights

A normalized density on `(Fin n → E)` consisting of an exponential one-particle weight and a
product of pairwise weights has a Gamma-distributed total one-particle potential whenever both
families of weights are homogeneous. Haar dilation computes its moment-generating function, and
MGF determinacy identifies the law. The shape is the sum of the configuration-space dimension and
the total degree of the pairwise interaction, divided by the degree of the one-particle potential.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, Section 2.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace TauCeti

private lemma homogeneousWeight_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V W : E → ℝ} {a b q : ℝ} (hq : 0 < q)
    (hV : ∀ (t : ℝ) (x : E), 0 < t → V (t • x) = t ^ a * V x)
    (hW : ∀ (t : ℝ) (x : E), 0 < t → W (t • x) = t ^ b * W x)
    {n : ℕ} (x : Fin n → E) :
    Real.exp (-∑ i, V ((q • x) i)) *
        ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W ((q • x) p.val.1 - (q • x) p.val.2) =
      q ^ (n.choose 2 * b) *
        (Real.exp (-(q ^ a * ∑ i, V (x i))) *
          ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2)) := by
  simp only [Pi.smul_apply, ← smul_sub, hV q _ hq, hW q _ hq]
  have hcard : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
    rw [Fintype.card_subtype]
    simpa using (Fintype.card_product_filter_lt (α := Fin n))
  rw [Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard,
    mul_left_comm (Real.exp (-∑ x_1, q ^ a * V (x x_1))) ((q ^ b) ^ n.choose 2)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
  congr 1
  ring

private lemma integral_homogeneousWeight_scale {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ₀ : Measure E) [μ₀.IsAddHaarMeasure] {V W : E → ℝ} {a b : ℝ} (ha : 0 < a)
    (hVhom : ∀ (t : ℝ) (x : E), 0 < t → V (t • x) = t ^ a * V x)
    (hWhom : ∀ (t : ℝ) (x : E), 0 < t → W (t • x) = t ^ b * W x)
    {n : ℕ} {t : ℝ} (ht : t < 1) :
    let μ : Measure (Fin n → E) := Measure.pi fun _ ↦ μ₀
    let D : (Fin n → E) → ℝ := fun x ↦ Real.exp (-∑ i, V (x i)) *
      ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2)
    let S : (Fin n → E) → ℝ := fun x ↦ ∑ i, V (x i)
    let A : ℝ := (n : ℝ) * Module.finrank ℝ E + (n.choose 2 : ℝ) * b
    (∫ x, Real.exp (-(1 - t) * S x) *
      ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2) ∂μ) =
      ((1 - t) ^ (1 / a)) ^ (-A) * ∫ x, D x ∂μ := by
  have h1 : 0 < 1 - t := by linarith
  let q : ℝ := (1 - t) ^ (1 / a)
  have hq : 0 < q := Real.rpow_pos_of_pos h1 _
  have hqa : q ^ a = 1 - t := by
    dsimp [q]
    rw [← Real.rpow_mul h1.le]
    field_simp
    exact Real.rpow_one _
  have hdim : Module.finrank ℝ (Fin n → E) = n * Module.finrank ℝ E := by
    rw [Module.finrank_pi_fintype ℝ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_cast
  let μ : Measure (Fin n → E) := Measure.pi fun _ ↦ μ₀
  let D : (Fin n → E) → ℝ := fun x ↦ Real.exp (-∑ i, V (x i)) *
    ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2)
  let S : (Fin n → E) → ℝ := fun x ↦ ∑ i, V (x i)
  let A : ℝ := (n : ℝ) * Module.finrank ℝ E + (n.choose 2 : ℝ) * b
  let _ : μ.IsAddHaarMeasure := by
    dsimp [μ]
    infer_instance
  have hDscale (x) : D (q • x) = q ^ (n.choose 2 * b) *
      (Real.exp (-(1 - t) * S x) *
        ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2)) := by
    simpa only [D, S, Pi.smul_apply, smul_sub, hqa, neg_mul] using
      (homogeneousWeight_scale hq hVhom hWhom x)
  have hleft : ∫ x, D (q • x) ∂μ = q ^ (n.choose 2 * b) *
      ∫ x, Real.exp (-(1 - t) * S x) *
        ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2) ∂μ := by
    simp_rw [hDscale]
    rw [integral_const_mul]
  have hscale := Measure.integral_comp_smul μ D q
  have hqj : |(q ^ Module.finrank ℝ (Fin n → E))⁻¹| =
      q ^ (-((n : ℝ) * Module.finrank ℝ E)) := by
    rw [abs_inv, abs_pow, abs_of_pos hq, ← Real.rpow_natCast,
      ← Real.rpow_neg hq.le, hdim]
    congr 1
    push_cast
    ring
  dsimp only
  calc
    _ = (q ^ (n.choose 2 * b))⁻¹ * ∫ x, D (q • x) ∂μ := by
      rw [hleft, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hq _).ne']
    _ = (q ^ (n.choose 2 * b))⁻¹ * (q ^ (-((n : ℝ) * Module.finrank ℝ E)) *
        ∫ x, D x ∂μ) := by rw [hscale, hqj, smul_eq_mul]
    _ = q ^ (-A) * ∫ x, D x ∂μ := by
      rw [← Real.rpow_neg hq.le, ← mul_assoc, ← Real.rpow_add hq]
      congr 2
      dsimp [A]
      ring

private lemma mgf_homogeneousWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ₀ : Measure E) [μ₀.IsAddHaarMeasure] {V W : E → ℝ} {a b : ℝ} (ha : 0 < a)
    (hVhom : ∀ (t : ℝ) (x : E), 0 < t → V (t • x) = t ^ a * V x)
    (hWhom : ∀ (t : ℝ) (x : E), 0 < t → W (t • x) = t ^ b * W x)
    {n : ℕ} {t : ℝ} (ht : t < 1) :
    let μ : Measure (Fin n → E) := Measure.pi fun _ ↦ μ₀
    let D : (Fin n → E) → ℝ := fun x ↦ Real.exp (-∑ i, V (x i)) *
      ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2)
    let S : (Fin n → E) → ℝ := fun x ↦ ∑ i, V (x i)
    let Z : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (D x) ∂μ
    let P : Measure (Fin n → E) := Z⁻¹ • μ.withDensity (fun x ↦ ENNReal.ofReal (D x))
    let A : ℝ := (n : ℝ) * Module.finrank ℝ E + (n.choose 2 : ℝ) * b
    Measurable D → (∀ x, 0 ≤ D x) → 0 < (∫ x, D x ∂μ) →
      Z.toReal = (∫ x, D x ∂μ) → mgf S P t = (1 - t) ^ (-A / a) := by
  intro μ D S Z P A hDm hD0 hZreal hZtoReal
  have hJ := integral_homogeneousWeight_scale μ₀ ha hVhom hWhom (n := n) ht
  dsimp only at hJ
  have htilde (x) : D x * Real.exp (t * S x) = Real.exp (-(1 - t) * S x) *
      ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2) := by
    calc
      _ = Real.exp (-S x) * Real.exp (t * S x) *
          ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2) := by
        dsimp [D]
        ring
      _ = _ := by
        rw [← Real.exp_add]
        congr 2
        ring_nf
  have hrepr : mgf S P t = Z.toReal⁻¹ * ∫ x, D x * Real.exp (t * S x) ∂μ := by
    simp only [P, mgf]
    rw [integral_smul_measure,
      integral_withDensity_eq_integral_toReal_smul hDm.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (hD0 _), smul_eq_mul]
  calc
    mgf S P t = Z.toReal⁻¹ * ∫ x, Real.exp (-(1 - t) * S x) *
        ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2) ∂μ := by
      rw [hrepr]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      exact htilde x
    _ = (∫ x, D x ∂μ)⁻¹ * (((1 - t) ^ (1 / a)) ^ (-A) * ∫ x, D x ∂μ) := by
      rw [hJ, hZtoReal]
    _ = ((1 - t) ^ (1 / a)) ^ (-A) := by field_simp
    _ = (1 - t) ^ (-A / a) := by
      rw [← Real.rpow_mul (by linarith : 0 ≤ 1 - t)]
      congr 1
      field_simp

/-- **Gamma law of a homogeneous exponential pair weight.** Under the normalized density
`exp (-∑ i, V (x i)) ∏_{i<j} W (x i - x j)`, the sum `∑ i, V (x i)` has Gamma law of rate one.
Its shape is the configuration-space dimension plus the total interaction degree, divided by the
degree of `V`. -/
theorem map_sum_eq_gammaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ₀ : Measure E) [μ₀.IsAddHaarMeasure] {V W : E → ℝ}
    (hVm : Measurable V) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hVhom : ∀ (t : ℝ) (x : E), 0 < t → V (t • x) = t ^ a * V x)
    (hWhom : ∀ (t : ℝ) (x : E), 0 < t → W (t • x) = t ^ b * W x) (n : ℕ)
    (hn : 0 < n) (hE : 0 < Module.finrank ℝ E)
    (hZ0 : ∫⁻ x, ENNReal.ofReal (Real.exp (-∑ i, V (x i)) *
      ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2))
      ∂(Measure.pi fun _ : Fin n ↦ μ₀) ≠ 0)
    (hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-∑ i, V (x i)) *
      ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2))
      ∂(Measure.pi fun _ : Fin n ↦ μ₀) ≠ ∞) :
    ((∫⁻ x, ENNReal.ofReal (Real.exp (-∑ i, V (x i)) *
      ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2))
      ∂(Measure.pi fun _ : Fin n ↦ μ₀))⁻¹ •
        (Measure.pi fun _ : Fin n ↦ μ₀).withDensity (fun x ↦
          ENNReal.ofReal (Real.exp (-∑ i, V (x i)) *
            ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2)))).map
      (fun x ↦ ∑ i, V (x i)) =
        gammaMeasure (((n : ℝ) * Module.finrank ℝ E + (n.choose 2 : ℝ) * b) / a) 1 := by
  let μ : Measure (Fin n → E) := Measure.pi fun _ ↦ μ₀
  let D : (Fin n → E) → ℝ := fun x ↦ Real.exp (-∑ i, V (x i)) *
    ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2)
  let S : (Fin n → E) → ℝ := fun x ↦ ∑ i, V (x i)
  let Z : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (D x) ∂μ
  let P : Measure (Fin n → E) := Z⁻¹ • μ.withDensity (fun x ↦ ENNReal.ofReal (D x))
  let A : ℝ := (n : ℝ) * Module.finrank ℝ E + (n.choose 2 : ℝ) * b
  have hA : 0 < A / a := by positivity
  have hDm : Measurable D := by
    dsimp [D]
    fun_prop
  have hD0 (x) : 0 ≤ D x := by
    dsimp [D]
    exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ hW0 _)
  let _ : μ.IsAddHaarMeasure := by
    dsimp [μ]
    infer_instance
  have hDint : Integrable D μ := by
    refine ⟨hDm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ?_).2 ?_⟩
    · exact ae_of_all _ hD0
    · exact lt_top_iff_ne_top.2 hZ
  have hZreal : 0 < ∫ x, D x ∂μ := by
    have hof := ofReal_integral_eq_lintegral_ofReal hDint (ae_of_all _ hD0)
    apply ENNReal.ofReal_pos.1
    rw [hof]
    exact pos_iff_ne_zero.2 hZ0
  have hZtoReal : Z.toReal = ∫ x, D x ∂μ := by
    have hof := ofReal_integral_eq_lintegral_ofReal hDint (ae_of_all _ hD0)
    simp only [Z]
    rw [← hof, ENNReal.toReal_ofReal hZreal.le]
  let _ : IsProbabilityMeasure P := ⟨by
    simp only [P, smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hZ0 hZ⟩
  have hSm : Measurable S := by
    dsimp [S]
    fun_prop
  have hmgf {t : ℝ} (ht : t < 1) : mgf S P t = (1 - t) ^ (-A / a) := by
    exact mgf_homogeneousWeight μ₀ ha hVhom hWhom ht hDm hD0 hZreal hZtoReal
  symm
  apply TauCeti.Measure.ext_of_mgf
  · rw [TauCeti.Probability.integrableExpSet_id_gammaMeasure hA one_pos]
    simp
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [mgf_id_map hSm.aemeasurable, hmgf ht,
      TauCeti.Probability.mgf_id_gammaMeasure hA one_pos ht]
    simp only [div_one, neg_div]

end TauCeti
