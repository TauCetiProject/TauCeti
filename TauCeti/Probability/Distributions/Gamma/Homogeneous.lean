/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Moments.Determinacy
public import TauCeti.MeasureTheory.Integral.Dilation.Homogeneous
public import TauCeti.MeasureTheory.Measure.Weighted
public import TauCeti.Analysis.SpecialFunctions.Pow.HomogeneousWeight
import TauCeti.LinearAlgebra.Dimension.Pi
import TauCeti.MeasureTheory.Measure.Haar.Disintegration

/-!
# Gamma laws of homogeneous weights

A normalized density on `(Fin n → E)` of the form `exp (-∑ i, V (x i))` times a
product of pair weights has a Gamma-distributed total potential when the potential `V` is
homogeneous of degree `a > 0` and the pair weight `W` is homogeneous of degree `b`.
The combined dimension and interaction degree must be positive. Haar dilation computes its
moment-generating function, and
MGF determinacy identifies the law. The shape is the sum of the configuration-space dimension and
the total degree of the pairwise interaction, divided by the degree of the one-particle potential.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases* (background).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace MeasureTheory.Measure

private lemma mgf_homogeneousWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {S H : E → ℝ} {a B : ℝ} (ha : a ≠ 0)
    (hS : ∀ q : ℝ, 0 < q → ∀ᵐ x ∂μ, S (q • x) = q ^ a * S x)
    (hH : ∀ q : ℝ, 0 < q → ∀ᵐ x ∂μ, H (q • x) = q ^ B * H x)
    {t : ℝ} (ht : t < 1) :
    let D : E → ℝ := fun x ↦ Real.exp (-S x) * H x
    let Z : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (D x) ∂μ
    let P : Measure E := μ.weighted (fun x ↦ (D x).toNNReal)
    let A : ℝ := Module.finrank ℝ E + B
    AEMeasurable D μ → (0 ≤ᵐ[μ] D) → Z ≠ 0 → Z ≠ ∞ →
      mgf S P t = (1 - t) ^ (-A / a) := by
  intro D Z P A hDm hD0 hZ0 hZ
  have hZtoReal : Z.toReal = ∫ x, D x ∂μ :=
    (integral_eq_lintegral_of_nonneg_ae hD0 hDm.aestronglyMeasurable).symm
  have hZreal : 0 < ∫ x, D x ∂μ := hZtoReal ▸ ENNReal.toReal_pos hZ0 hZ
  have h1 : 0 < 1 - t := by linarith
  let q : ℝ := (1 - t) ^ (1 / a)
  have hq : 0 < q := Real.rpow_pos_of_pos h1 _
  have hqa : q ^ a = 1 - t := by
    simpa only [q, one_div] using Real.rpow_inv_rpow h1.le ha
  have hJ := μ.integral_homogeneousWeight_scale hq (hS q hq) (hH q hq)
  rw [hqa] at hJ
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
    rw [Measure.integral_weighted hDm.real_toNNReal]
    simp only [ENNReal.ofNNReal_toNNReal, NNReal.smul_def, smul_eq_mul, Z]
    congr 1
    exact integral_congr_ae (hD0.mono fun x hx ↦ by simp only [Real.coe_toNNReal _ hx])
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

/-- An almost everywhere measurable homogeneous potential with an almost everywhere nonnegative
homogeneous weight has a Gamma total potential under its normalized exponential density.
At each positive scale, homogeneity is only required almost everywhere.
The shape is the ambient dimension plus the weight degree, divided by the potential degree;
only this ratio must be positive, allowing negative degrees as well. -/
theorem map_homogeneousWeight_eq_gammaMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {S H : E → ℝ}
    (hSm : AEMeasurable S μ) (hHm : AEMeasurable H μ) (hH0 : 0 ≤ᵐ[μ] H)
    {a B : ℝ} (hA : 0 < ((Module.finrank ℝ E : ℝ) + B) / a)
    (hS : ∀ q : ℝ, 0 < q → ∀ᵐ x ∂μ, S (q • x) = q ^ a * S x)
    (hH : ∀ q : ℝ, 0 < q → ∀ᵐ x ∂μ, H (q • x) = q ^ B * H x)
    (hZ0 : ∫⁻ x, ENNReal.ofReal (Real.exp (-S x) * H x) ∂μ ≠ 0)
    (hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-S x) * H x) ∂μ ≠ ∞) :
    ((∫⁻ x, ENNReal.ofReal (Real.exp (-S x) * H x) ∂μ)⁻¹ •
      μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-S x) * H x))).map S =
      gammaMeasure (((Module.finrank ℝ E : ℝ) + B) / a) 1 := by
  let D : E → ℝ := fun x ↦ Real.exp (-S x) * H x
  let Z : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (D x) ∂μ
  let P : Measure E := μ.weighted (fun x ↦ (D x).toNNReal)
  let A : ℝ := Module.finrank ℝ E + B
  have ha : a ≠ 0 := by rintro rfl; simp at hA
  have hA : 0 < A / a := hA
  have hDm : AEMeasurable D μ := hSm.neg.exp.mul hHm
  have hD0 : 0 ≤ᵐ[μ] D := hH0.mono fun x hx ↦ mul_nonneg (Real.exp_pos _).le hx
  let _ : IsProbabilityMeasure P := Measure.isProbabilityMeasure_weighted_iff.2 (by
    simpa only [ENNReal.ofNNReal_toNNReal] using And.intro (pos_iff_ne_zero.2 hZ0) hZ)
  have hP : P = Z⁻¹ • μ.withDensity (fun x ↦ ENNReal.ofReal (D x)) := by
    simp only [P, Measure.weighted_def, ENNReal.ofNNReal_toNNReal, Z]
  -- Fold the locally named density and normalizer to use the weighted-measure identity.
  change (Z⁻¹ • μ.withDensity (fun x ↦ ENNReal.ofReal (D x))).map S = _
  rw [← hP]
  have hmgf {t : ℝ} (ht : t < 1) : mgf S P t = (1 - t) ^ (-A / a) :=
    mgf_homogeneousWeight μ ha hS hH ht hDm hD0 hZ0 hZ
  symm
  apply TauCeti.Measure.ext_of_mgf
  · rw [TauCeti.Probability.integrableExpSet_id_gammaMeasure hA one_pos]
    simp
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [mgf_id_map (hSm.mono_ac Measure.weighted_absolutelyContinuous), hmgf ht,
      TauCeti.Probability.mgf_id_gammaMeasure hA one_pos ht]
    simp only [div_one, neg_div]

/-- **Gamma law of a homogeneous exponential pair weight.** Under the probability density
proportional to
`exp (-∑ i, V (x i)) ∏_{i<j} W (x i - x j)`, the total potential has Gamma law of rate one.
The potential `V` is homogeneous of degree `a > 0` and the pair weight `W` of degree `b`;
the combined dimension and interaction degree is positive (in particular allowing `b ≥ 0`).
Measurability and, at each positive scale, homogeneity are only required almost everywhere.
Both functions may be infinite: the density is zero where the potential sum is infinite, so the
sum is almost surely finite and is pushed forward using `ENNReal.toReal`. Its shape is the
configuration-space dimension plus the total interaction degree, divided by the degree of `V`. -/
theorem map_sum_eq_gammaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ₀ : Measure E) [μ₀.IsAddHaarMeasure] {V W : E → ℝ≥0∞}
    (hVm : AEMeasurable V μ₀) (hWm : AEMeasurable W μ₀) {a b : ℝ} (ha : 0 < a)
    (hVhom : ∀ t : ℝ, 0 < t → ∀ᵐ x ∂μ₀, V (t • x) = ENNReal.ofReal (t ^ a) * V x)
    (hWhom : ∀ t : ℝ, 0 < t → ∀ᵐ x ∂μ₀, W (t • x) = ENNReal.ofReal (t ^ b) * W x)
    (n : ℕ) (hA : 0 < (n : ℝ) * Module.finrank ℝ E + (n.choose 2 : ℝ) * b) :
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
  have hsub (p : {p : Fin n × Fin n // p.1 < p.2}) :
      QuasiMeasurePreserving (fun x : Fin n → E ↦ x p.val.1 - x p.val.2) μ μ₀ := by
    let L : (Fin n → E) →ₗ[ℝ] E := .proj (R := ℝ) (φ := fun _ ↦ E) p.val.1 - .proj p.val.2
    exact L.quasiMeasurePreserving_of_surjective
      (fun y ↦ ⟨Pi.single p.val.1 y, by simp [L, p.property.ne']⟩) μ μ₀
  have hSm : AEMeasurable S μ := Finset.aemeasurable_fun_sum _ fun i _ ↦
    hVm.comp_quasiMeasurePreserving (quasiMeasurePreserving_eval _ i)
  have hD (x) : (D x).toReal = Real.exp (-(S x).toReal) * H x := by
    by_cases h : S x = ∞ <;> simp [D, H, h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hDm : AEMeasurable D μ := by
    have hf : Measurable fun s : ℝ≥0∞ ↦
        if s = ∞ then 0 else ENNReal.ofReal (Real.exp (-s.toReal)) :=
      .ite (measurableSet_singleton ∞) measurable_const (by fun_prop)
    simpa only [D, Function.comp_apply, ite_mul, zero_mul] using (hf.comp_aemeasurable hSm).fun_mul
      (Finset.aemeasurable_fun_prod .univ fun p _ ↦ hWm.comp_quasiMeasurePreserving (hsub p))
  have hHm : AEMeasurable H μ := by
    refine (hSm.ennreal_toReal.exp.mul hDm.ennreal_toReal).congr (ae_of_all _ fun x ↦ ?_)
    simp [hD, ← mul_assoc, ← Real.exp_add]
  have hS (q : ℝ) (hq : 0 < q) : ∀ᵐ x ∂μ, S (q • x) = ENNReal.ofReal (q ^ a) * S x := by
    filter_upwards [ae_all_iff.2 fun i ↦
      (quasiMeasurePreserving_eval _ i).ae (hVhom q hq)] with x hx
    exact (Finset.sum_congr rfl fun i _ ↦ hx i).trans (Finset.mul_sum ..).symm
  have hH (q : ℝ) (hq : 0 < q) : ∀ᵐ x ∂μ, H (q • x) = q ^ (n.choose 2 * b) * H x := by
    filter_upwards [hS q hq, ae_all_iff.2 fun p ↦ (hsub p).ae (hWhom q hq)] with x hSx hWx
    have htop : S (q • x) = ∞ ↔ S x = ∞ := by
      simp [hSx, ENNReal.mul_eq_top, Real.rpow_pos_of_pos hq a]
    simp only [H, htop]
    split_ifs
    · exact (mul_zero _).symm
    · rw [TauCeti.prod_pairWeight_smul hq.le x hWx, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hq.le _)]
  have hDeq : (fun x ↦ ENNReal.ofReal (Real.exp (-(S x).toReal) * H x)) =ᵐ[μ] D := by
    filter_upwards [ae_lt_top' hDm hZ] with x hx
    rw [← hD, ENNReal.ofReal_toReal hx.ne]
  have hZeq := lintegral_congr_ae hDeq
  have hdim : (Module.finrank ℝ (Fin n → E) : ℝ) = (n : ℝ) * Module.finrank ℝ E := by
    simp [Module.finrank_fun_eq_nat_card_mul ℝ (Fin n) E]
  have h := map_homogeneousWeight_eq_gammaMeasure μ hSm.ennreal_toReal
    hHm (ae_of_all _ fun x ↦ by dsimp [H]; split_ifs <;> positivity)
    (by simpa only [hdim] using div_pos hA ha)
    (fun q hq ↦ (hS q hq).mono fun x hx ↦ by
      rw [hx, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hq.le _)]) hH
    (hZeq.trans_ne hZ0) (hZeq.trans_ne hZ)
  rw [hZeq, withDensity_congr_ae hDeq] at h
  simpa only [hdim] using h

end MeasureTheory.Measure
