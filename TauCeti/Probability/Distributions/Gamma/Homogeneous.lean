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

private lemma integral_homogeneousWeight_scale {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ₀ : Measure E) [μ₀.IsAddHaarMeasure] {n : ℕ} {S H : (Fin n → E) → ℝ} {a B : ℝ} (ha : 0 < a)
    (hS : ∀ (q : ℝ) (x : Fin n → E), 0 < q → S (q • x) = q ^ a * S x)
    (hH : ∀ (q : ℝ) (x : Fin n → E), 0 < q → H (q • x) = q ^ B * H x)
    {t : ℝ} (ht : t < 1) :
    let μ : Measure (Fin n → E) := Measure.pi fun _ ↦ μ₀
    let D : (Fin n → E) → ℝ := fun x ↦ Real.exp (-S x) * H x
    let A : ℝ := (n : ℝ) * Module.finrank ℝ E + B
    (∫ x, Real.exp (-(1 - t) * S x) * H x ∂μ) =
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
  let D : (Fin n → E) → ℝ := fun x ↦ Real.exp (-S x) * H x
  let A : ℝ := (n : ℝ) * Module.finrank ℝ E + B
  let _ : μ.IsAddHaarMeasure := by
    dsimp [μ]
    infer_instance
  have hDscale (x) : D (q • x) = q ^ B *
      (Real.exp (-(1 - t) * S x) * H x) := by
    simp only [D, hS q x hq, hH q x hq, hqa, neg_mul]
    ring
  have hleft : ∫ x, D (q • x) ∂μ = q ^ B *
      ∫ x, Real.exp (-(1 - t) * S x) * H x ∂μ := by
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
    _ = (q ^ B)⁻¹ * ∫ x, D (q • x) ∂μ := by
      rw [hleft, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hq _).ne']
    _ = (q ^ B)⁻¹ * (q ^ (-((n : ℝ) * Module.finrank ℝ E)) *
        ∫ x, D x ∂μ) := by rw [hscale, hqj, smul_eq_mul]
    _ = q ^ (-A) * ∫ x, D x ∂μ := by
      rw [← Real.rpow_neg hq.le, ← mul_assoc, ← Real.rpow_add hq]
      congr 2
      dsimp [A]
      ring

private lemma mgf_homogeneousWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ₀ : Measure E) [μ₀.IsAddHaarMeasure] {n : ℕ} {S H : (Fin n → E) → ℝ} {a B : ℝ} (ha : 0 < a)
    (hS : ∀ (q : ℝ) (x : Fin n → E), 0 < q → S (q • x) = q ^ a * S x)
    (hH : ∀ (q : ℝ) (x : Fin n → E), 0 < q → H (q • x) = q ^ B * H x)
    {t : ℝ} (ht : t < 1) :
    let μ : Measure (Fin n → E) := Measure.pi fun _ ↦ μ₀
    let D : (Fin n → E) → ℝ := fun x ↦ Real.exp (-S x) * H x
    let Z : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (D x) ∂μ
    let P : Measure (Fin n → E) := Z⁻¹ • μ.withDensity (fun x ↦ ENNReal.ofReal (D x))
    let A : ℝ := (n : ℝ) * Module.finrank ℝ E + B
    Measurable D → (∀ x, 0 ≤ D x) → 0 < (∫ x, D x ∂μ) →
      Z.toReal = (∫ x, D x ∂μ) → mgf S P t = (1 - t) ^ (-A / a) := by
  intro μ D Z P A hDm hD0 hZreal hZtoReal
  have hJ := integral_homogeneousWeight_scale μ₀ ha hS hH (n := n) ht
  dsimp only at hJ
  have htilde (x) : D x * Real.exp (t * S x) = Real.exp (-(1 - t) * S x) * H x := by
    calc
      _ = Real.exp (-S x) * Real.exp (t * S x) * H x := by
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
    mgf S P t = Z.toReal⁻¹ * ∫ x, Real.exp (-(1 - t) * S x) * H x ∂μ := by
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

private lemma map_homogeneousWeight_eq_gammaMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ₀ : Measure E) [μ₀.IsAddHaarMeasure] {n : ℕ} {S H : (Fin n → E) → ℝ}
    (hSm : Measurable S) (hHm : Measurable H) (hH0 : ∀ x, 0 ≤ H x)
    {a B : ℝ} (ha : 0 < a) (hA : 0 < (n : ℝ) * Module.finrank ℝ E + B)
    (hS : ∀ (q : ℝ) (x : Fin n → E), 0 < q → S (q • x) = q ^ a * S x)
    (hH : ∀ (q : ℝ) (x : Fin n → E), 0 < q → H (q • x) = q ^ B * H x)
    (hZ0 : ∫⁻ x, ENNReal.ofReal (Real.exp (-S x) * H x)
      ∂(Measure.pi fun _ : Fin n ↦ μ₀) ≠ 0)
    (hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-S x) * H x)
      ∂(Measure.pi fun _ : Fin n ↦ μ₀) ≠ ∞) :
    ((∫⁻ x, ENNReal.ofReal (Real.exp (-S x) * H x)
      ∂(Measure.pi fun _ : Fin n ↦ μ₀))⁻¹ •
      (Measure.pi fun _ : Fin n ↦ μ₀).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-S x) * H x))).map S =
      gammaMeasure (((n : ℝ) * Module.finrank ℝ E + B) / a) 1 := by
  let μ : Measure (Fin n → E) := Measure.pi fun _ ↦ μ₀
  let D : (Fin n → E) → ℝ := fun x ↦ Real.exp (-S x) * H x
  let Z : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (D x) ∂μ
  let P : Measure (Fin n → E) := Z⁻¹ • μ.withDensity (fun x ↦ ENNReal.ofReal (D x))
  let A : ℝ := (n : ℝ) * Module.finrank ℝ E + B
  have hA : 0 < A / a := div_pos hA ha
  have hDm : Measurable D := hSm.neg.exp.mul hHm
  have hD0 (x) : 0 ≤ D x := by
    exact mul_nonneg (Real.exp_pos _).le (hH0 _)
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
  have hmgf {t : ℝ} (ht : t < 1) : mgf S P t = (1 - t) ^ (-A / a) := by
    exact mgf_homogeneousWeight μ₀ ha hS hH ht hDm hD0 hZreal hZtoReal
  symm
  apply TauCeti.Measure.ext_of_mgf
  · rw [TauCeti.Probability.integrableExpSet_id_gammaMeasure hA one_pos]
    simp
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [mgf_id_map hSm.aemeasurable, hmgf ht,
      TauCeti.Probability.mgf_id_gammaMeasure hA one_pos ht]
    simp only [div_one, neg_div]

private lemma homogeneousPair_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V W : E → ℝ≥0∞} {a b q : ℝ} (hq : 0 < q)
    (hV : ∀ (t : ℝ) (x : E), 0 < t → V (t • x) = ENNReal.ofReal (t ^ a) * V x)
    (hW : ∀ (t : ℝ) (x : E), 0 < t → W (t • x) = ENNReal.ofReal (t ^ b) * W x)
    {n : ℕ} (x : Fin n → E) :
    (∑ i, V ((q • x) i)) = ENNReal.ofReal (q ^ a) * ∑ i, V (x i) ∧
      (∏ p : {p : Fin n × Fin n // p.1 < p.2}, W ((q • x) p.val.1 - (q • x) p.val.2)) =
        ENNReal.ofReal (q ^ (n.choose 2 * b)) *
          ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2) := by
  simp only [Pi.smul_apply, ← smul_sub, hV q _ hq, hW q _ hq, Finset.mul_sum]
  refine ⟨trivial, ?_⟩
  have hcard : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
    rw [Fintype.card_subtype]
    simpa using (Fintype.card_product_filter_lt (α := Fin n))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard,
    ← ENNReal.ofReal_pow (Real.rpow_nonneg hq.le _), ← Real.rpow_natCast,
    ← Real.rpow_mul hq.le]
  congr 3
  ring

/-- **Gamma law of a homogeneous exponential pair weight.** Under the normalized density
`exp (-∑ i, V (x i)) ∏_{i<j} W (x i - x j)`, the total potential has Gamma law of rate one.
Both weights may be infinite: the density is zero where the potential sum is infinite, so the
sum is almost surely finite and is pushed forward using `ENNReal.toReal`. Its shape is the
configuration-space dimension plus the total interaction degree, divided by the degree of `V`. -/
theorem map_sum_eq_gammaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ₀ : Measure E) [μ₀.IsAddHaarMeasure] {V W : E → ℝ≥0∞}
    (hVm : Measurable V) (hWm : Measurable W) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hVhom : ∀ (t : ℝ) (x : E), 0 < t → V (t • x) = ENNReal.ofReal (t ^ a) * V x)
    (hWhom : ∀ (t : ℝ) (x : E), 0 < t → W (t • x) = ENNReal.ofReal (t ^ b) * W x)
    (n : ℕ) (hn : 0 < n) (hE : 0 < Module.finrank ℝ E) :
    let μ : Measure (Fin n → E) := Measure.pi fun _ ↦ μ₀
    let S : (Fin n → E) → ℝ≥0∞ := fun x ↦ ∑ i, V (x i)
    let D : (Fin n → E) → ℝ≥0∞ := fun x ↦ if S x = ∞ then 0 else
      ENNReal.ofReal (Real.exp (-(S x).toReal)) *
        ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2)
    let Z : ℝ≥0∞ := ∫⁻ x, D x ∂μ
    let P : Measure (Fin n → E) := Z⁻¹ • μ.withDensity D
    Z ≠ 0 → Z ≠ ∞ → P.map (fun x ↦ (S x).toReal) =
      gammaMeasure (((n : ℝ) * Module.finrank ℝ E + (n.choose 2 : ℝ) * b) / a) 1 := by
  intro μ S D Z _ hZ0 hZ
  let H : (Fin n → E) → ℝ := fun x ↦ if S x = ∞ then 0 else
    (∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2)).toReal
  have hSm : Measurable S := by dsimp [S]; fun_prop
  have hHm : Measurable H :=
    Measurable.ite (hSm (measurableSet_singleton ∞)) measurable_const (by fun_prop)
  have hDm : Measurable D :=
    Measurable.ite (hSm (measurableSet_singleton ∞)) measurable_const (by fun_prop)
  have hS (q : ℝ) (x : Fin n → E) (hq : 0 < q) :
      (S (q • x)).toReal = q ^ a * (S x).toReal := by
    change (∑ i, V ((q • x) i)).toReal = _
    rw [(homogeneousPair_scale hq hVhom hWhom x).1, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hq.le _)]
  have hH (q : ℝ) (x : Fin n → E) (hq : 0 < q) :
      H (q • x) = q ^ (n.choose 2 * b) * H x := by
    have hq0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hq a)).ne'
    have hscale := homogeneousPair_scale hq hVhom hWhom x
    have htop : S (q • x) = ∞ ↔ S x = ∞ := by
      change (∑ i, V ((q • x) i)) = ∞ ↔ _
      rw [hscale.1]
      simp [ENNReal.mul_eq_top, hq0, S]
    simp only [H, htop]
    split_ifs
    · exact (mul_zero _).symm
    · rw [hscale.2, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hq.le _)]
  have hD (x) : (D x).toReal = Real.exp (-(S x).toReal) * H x := by
    by_cases h : S x = ∞ <;> simp [D, H, h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hDeq : (fun x ↦ ENNReal.ofReal (Real.exp (-(S x).toReal) * H x)) =ᵐ[μ] D := by
    filter_upwards [ae_lt_top hDm hZ] with x hx
    rw [← hD, ENNReal.ofReal_toReal hx.ne]
  have hZeq := lintegral_congr_ae hDeq
  have h := map_homogeneousWeight_eq_gammaMeasure μ₀ hSm.ennreal_toReal hHm
    (fun x ↦ by dsimp [H]; split_ifs <;> positivity) ha (by positivity) hS hH
    (hZeq.trans_ne hZ0) (hZeq.trans_ne hZ)
  rw [hZeq, withDensity_congr_ae hDeq] at h
  exact h

end TauCeti
