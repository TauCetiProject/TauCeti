/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.PoissonConfigLaw
public import TauCeti.Probability.PointProcess.Finite.Stability
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Normalisability for finite Gibbs point processes

`TauCeti.lintegral_lt_top_of_isRuelleStable` uses the product bound from
`Probability.IsRuelleStable` and the tuple expansion of `poissonConfigLaw` to establish finiteness
of the lower integral. The bound on each sector is
`TauCeti.lintegral_map_toConfig_le_of_product_bound`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti

/-- A finite-set product bound on the window `W` bounds the lower integral on each tuple sector.
Clamping the envelope at `1` accounts for repeated coordinates. -/
theorem lintegral_map_toConfig_le_of_product_bound {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {W : Set S} {φ : S → ℝ≥0}
    {h : Finset S → ℝ≥0} {a : ℝ≥0} (hW : NullMeasurableSet W μ)
    (ha : ∀ x : Finset S, (x : Set S) ⊆ W → h x ≤ a * ∏ y ∈ x, φ y) (n : ℕ) :
    ∫⁻ x, (h x : ℝ≥0∞) ∂(Measure.pi (fun _ : Fin n => μ.restrict W)).map toConfig ≤
      (a : ℝ≥0∞) * (∫⁻ y in W, (↑(max 1 (φ y)) : ℝ≥0∞) ∂μ) ^ n := by
  classical
  let ψ : S → ℝ≥0 := fun x => max 1 (φ x)
  have hae : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ.restrict W), ∀ i, x i ∈ W := by
    refine Filter.eventually_all.2 fun i => ae_iff.2 ?_
    let s (j : Fin n) : Set S := if j = i then Wᶜ else Set.univ
    have hs : {x : Fin n → S | x i ∉ W} ⊆ Set.univ.pi s := by
      intro x hx j _
      by_cases hj : j = i
      · simpa [s, hj] using hx
      · simp [s, hj]
    have hi : μ.restrict W (s i) = 0 := by
      have hcompl : μ.restrict W Wᶜ = 0 := ae_iff.mp (ae_restrict_mem₀ hW)
      simpa [s] using hcompl
    exact le_antisymm ((measure_mono hs).trans ((Measure.pi_pi_le _ _).trans_eq
      (Finset.prod_eq_zero (Finset.mem_univ i) hi))) bot_le
  calc
    _ ≤ ∫⁻ x : Fin n → S, (h (toConfig x) : ℝ≥0∞) ∂Measure.pi (fun _ => μ.restrict W) :=
      lintegral_map_le (fun x => (h x : ℝ≥0∞)) (measurable_toConfig n).aemeasurable
    _ ≤ ∫⁻ x : Fin n → S, (a : ℝ≥0∞) * ∏ i, (ψ (x i) : ℝ≥0∞)
          ∂Measure.pi (fun _ => μ.restrict W) := by
        refine lintegral_mono_ae (hae.mono fun x hx => ?_)
        have hxW : (toConfig x : Set S) ⊆ W := by
          rw [coe_toConfig, Set.range_subset_iff]
          exact hx
        have hp : ∏ y ∈ toConfig x, φ y ≤ ∏ i, ψ (x i) := by
          calc
            _ ≤ ∏ y ∈ toConfig x, ψ y := Finset.prod_le_prod fun _ _ => le_max_right _ _
            _ ≤ _ := by
              rw [toConfig_def]
              exact Finset.prod_image_le_of_one_le fun y _ => le_max_left _ _
        exact_mod_cast (ha _ hxW).trans (mul_le_mul_right hp a)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      by_cases hμ : μ W = ∞
      · cases n with
        | zero => simp
        | succ n =>
          have hψ : ∫⁻ y in W, (↑(max 1 (φ y)) : ℝ≥0∞) ∂μ = ∞ := by
            apply top_unique
            calc
              ∞ = ∫⁻ _ in W, (1 : ℝ≥0∞) ∂μ := by simp [hμ]
              _ ≤ _ := lintegral_mono fun y => by
                simpa only [ENNReal.coe_one] using ENNReal.coe_le_coe.2 (le_max_left 1 (φ y))
          rw [hψ]
          by_cases ha0 : a = 0 <;> simp [ha0]
      · have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hμ
        exact mul_le_mul_right ((μ.restrict W).lintegral_fin_prod_le_pow ψ n) _

/-- A Ruelle-stable nonnegative density has finite lower integral against the Poisson configuration
law if its envelope has finite lower integral on the null-measurable window `W`.
See Møller and Waagepetersen, *Statistical Inference and Simulation for Spatial Point Processes*,
Section 6.1, after Definition 6.2. -/
theorem lintegral_lt_top_of_isRuelleStable {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {W : Set S} {φ : S → ℝ≥0} {h : Finset S → ℝ≥0}
    (hW : NullMeasurableSet W μ) (hφ : ∫⁻ x in W, (φ x : ℝ≥0∞) ∂μ < ∞)
    (hh : Probability.IsRuelleStable W φ h) :
    ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W < ∞ := by
  classical
  by_cases hμ : μ W = ∞
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top μ hμ]
  obtain ⟨a, ha⟩ := Probability.isRuelleStable_def.mp hh
  let ψ : S → ℝ≥0 := fun x => max 1 (φ x)
  let b := ∫⁻ x in W, (ψ x : ℝ≥0∞) ∂μ
  have hb : b ≤ μ W + ∫⁻ x in W, (φ x : ℝ≥0∞) ∂μ := by
    calc
      _ ≤ ∫⁻ x in W, 1 + (φ x : ℝ≥0∞) ∂μ :=
        lintegral_mono fun x => by
          have hx : ψ x ≤ 1 + φ x := max_le (le_add_of_nonneg_right zero_le)
            (le_add_of_nonneg_left zero_le)
          simpa only [ENNReal.coe_add, ENNReal.coe_one] using ENNReal.coe_le_coe.2 hx
      _ = _ := by rw [lintegral_add_left measurable_const]; simp
  have hbfin : b ≠ ∞ :=
    (hb.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hμ, hφ⟩)).ne
  rw [poissonConfigLaw_def, lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul]
  let c : ℝ≥0∞ := (a * ENNReal.expNeg (μ W) : ℝ≥0)
  have hs : Summable (fun n : ℕ => b.toNNReal ^ n / (n.factorial : ℝ≥0)) := by
    apply NNReal.summable_coe.1
    push_cast
    exact (NormedSpace.expSeries_div_hasSum_exp (b.toNNReal : ℝ)).summable
  calc
    _ ≤ c * ∑' n : ℕ, b ^ n / n.factorial := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n => ?_
      calc
        _ ≤ ((ENNReal.expNeg (μ W) : ℝ≥0∞) / n.factorial) * ((a : ℝ≥0∞) * b ^ n) :=
          mul_le_mul_right (lintegral_map_toConfig_le_of_product_bound hW ha n) _
        _ = _ := by
          simp only [c, ENNReal.coe_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    _ < ∞ := by
      refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
      rw [← ENNReal.coe_toNNReal hbfin]
      have hcoe (n : ℕ) :
          (↑(b.toNNReal ^ n / (n.factorial : ℝ≥0)) : ℝ≥0∞) =
            (b.toNNReal : ℝ≥0∞) ^ n / n.factorial := by
        rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr n.factorial_ne_zero), ENNReal.coe_pow,
          ENNReal.coe_natCast]
      simpa only [ENNReal.coe_tsum hs, hcoe] using
        ENNReal.coe_lt_top (r := ∑' n : ℕ, b.toNNReal ^ n / n.factorial)


end TauCeti
