/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.PoissonConfigLaw
public import TauCeti.Probability.PointProcess.Finite.Stability
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Series
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Normalisability for finite Gibbs point processes

`TauCeti.lintegral_poissonConfigLaw_lt_top_of_isRuelleStable` uses the product bound from
`Probability.IsRuelleStable` and the tuple expansion of `poissonConfigLaw` to establish finiteness
of the lower integral. The bound on each sector is
`TauCeti.lintegral_map_toConfig_le_of_product_bound`.

A function `h ≥ 0` on configurations whose integral `Z` against the Poisson law of the window is
neither `0` nor `∞` is the unnormalised density of the probability measure
`TauCeti.configLaw μ W h`, with density `h / Z`. A locally stable `h` with `h ∅ ≠ 0` and
integrable bound is of this kind.

## Main definitions

* `TauCeti.configLaw μ W h`: the measure with density `h / ∫ h` against `poissonConfigLaw μ W`.

## Main statements

* `TauCeti.lintegral_poissonConfigLaw_lt_top_of_isRuelleStable`: a Ruelle stable function with
  integrable bound has finite integral.
* `TauCeti.lintegral_poissonConfigLaw_le_of_isLocallyStable_const`: for a constant bound `β` and
  an intensity without atoms in `W`, `∫ h ≤ h(∅) e^{(β - 1) μ(W)}`.
* `TauCeti.isProbabilityMeasure_configLaw`: `configLaw μ W h` is a probability measure when
  `0 < ∫ h < ∞`.
* `TauCeti.normalisable_of_isLocallyStable`: a locally stable `h` with `h ∅ ≠ 0` and integrable
  bound has `0 < ∫ h < ∞`, and `configLaw μ W h` is a probability measure.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Section 6.1 (after Definition 6.2).
* M. N. M. van Lieshout, *Theory of Spatial Statistics*, Chapman & Hall/CRC, 2019,
  Proposition 4.2, pp. 106–107.

The counterparts for real-valued densities, `MSSS.poissonIntegral_lt_top_of_ruelle`,
`MSSS.poissonIntegral_le_of_locallyStable_const` and `MSSS.normalisable_of_locallyStable`, are
proved in `MSSS/GibbsPointProcesses/Finite/Reference.lean` of B. Braams, `lean-MSSS`
(https://github.com/bjbraams/lean-MSSS).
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
  have hae : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ.restrict W), ∀ i, x i ∈ W :=
    Measure.ae_pi_of_ae fun _ => ae_restrict_mem₀ hW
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
        have hprod := TauCeti.lintegral_fintype_prod_le_prod
          (fun _ : Fin n => μ.restrict W) (fun _ => ψ)
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          mul_le_mul_right hprod (a : ℝ≥0∞)

/-- A Ruelle-stable nonnegative density has finite lower integral against the Poisson configuration
law if its envelope has finite lower integral on the null-measurable window `W`.
See Møller and Waagepetersen, *Statistical Inference and Simulation for Spatial Point Processes*,
Section 6.1, after Definition 6.2. -/
theorem lintegral_poissonConfigLaw_lt_top_of_isRuelleStable {S : Type*} [MeasurableSpace S]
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
  have hbfin : b < ∞ := hb.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hμ, hφ⟩)
  rw [lintegral_poissonConfigLaw_eq_tsum]
  let c : ℝ≥0∞ := (a * ENNReal.expNeg (μ W) : ℝ≥0)
  calc
    _ ≤ c * ∑' n : ℕ, b ^ n / n.factorial := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n => ?_
      calc
        _ ≤ ((ENNReal.expNeg (μ W) : ℝ≥0∞) / n.factorial) * ((a : ℝ≥0∞) * b ^ n) :=
          mul_le_mul_right (lintegral_map_toConfig_le_of_product_bound hW ha n) _
        _ = _ := by
          simp only [c, ENNReal.coe_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    _ < ∞ :=
      ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.tsum_pow_div_factorial_lt_top_iff.mpr hbfin)

/-- For a function `h` that is locally stable on the window `W` with a constant bound `β`, and
an intensity that gives every point of `W` measure zero, `∫ h ≤ h(∅) e^{(β - 1) μ(W)}`. There is
equality for `h x = β ^ n(x)`, by `TauCeti.lintegral_pow_card_poissonConfigLaw`.
See van Lieshout, *Theory of Spatial Statistics*, Proposition 4.2. -/
theorem lintegral_poissonConfigLaw_le_of_isLocallyStable_const {S : Type*} [MeasurableSpace S]
    [MeasurableEq S] [DecidableEq S] (μ : Measure S) {W : Set S}
    [NullSingletonClass (μ.restrict W)] (hW : NullMeasurableSet W μ) {β : ℝ≥0}
    {h : Finset S → ℝ≥0} (hls : Probability.IsLocallyStable W (fun _ => β) h) :
    ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W ≤
      h ∅ * ENNReal.ofReal (Real.exp (((β : ℝ) - 1) * (μ W).toReal)) := by
  by_cases hμ : μ W = ∞
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top μ hμ]
  rw [← lintegral_pow_card_poissonConfigLaw μ hμ β, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae ((ae_poissonConfigLaw_subset hW).mono fun x hx => ?_)
  have hx' : h x ≤ h ∅ * β ^ x.card := by
    simpa only [Finset.prod_const] using hls.le_mul_prod hx
  exact_mod_cast hx'

section ConfigLaw

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {W : Set S} {h : Finset S → ℝ≥0}

/-- The measure on finite configurations with unnormalised density `h` against the Poisson law
of the window `W` with intensity `μ`: its density is `h / Z`, where `Z = ∫ h` is the
normalising constant. It is a probability measure when `0 < Z < ∞`
(`TauCeti.isProbabilityMeasure_configLaw`) and the zero measure when `h = 0`. -/
noncomputable def configLaw (μ : Measure S) (W : Set S) (h : Finset S → ℝ≥0) :
    Measure (Finset S) :=
  (poissonConfigLaw μ W).withDensity fun x => (h x : ℝ≥0∞) / ∫⁻ y, h y ∂poissonConfigLaw μ W

/-- The defining formula of `TauCeti.configLaw`. -/
theorem configLaw_def (μ : Measure S) (W : Set S) (h : Finset S → ℝ≥0) :
    configLaw μ W h = (poissonConfigLaw μ W).withDensity
      fun x => (h x : ℝ≥0∞) / ∫⁻ y, h y ∂poissonConfigLaw μ W :=
  (rfl)

/-- The mass that `configLaw μ W h` gives a measurable set `s` is the integral of `h` over `s`
divided by the normalising constant, when that constant is not `0`. -/
theorem configLaw_apply (hZ : ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W ≠ 0) {s : Set (Finset S)}
    (hs : MeasurableSet s) :
    configLaw μ W h s =
      (∫⁻ x in s, h x ∂poissonConfigLaw μ W) / ∫⁻ x, h x ∂poissonConfigLaw μ W := by
  simp only [configLaw_def, withDensity_apply _ hs, div_eq_mul_inv]
  exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ)

/-- The zero density gives the zero measure. -/
@[simp] theorem configLaw_zero (μ : Measure S) (W : Set S) : configLaw μ W 0 = 0 := by
  simp [configLaw_def]

/-- If the normalising constant `∫ h` is neither `0` nor `∞`, then `configLaw μ W h` is a
probability measure. No measurability of `h` is needed. -/
theorem isProbabilityMeasure_configLaw (hZ : ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W ≠ 0)
    (hZ' : ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W ≠ ∞) :
    IsProbabilityMeasure (configLaw μ W h) :=
  ⟨by rw [configLaw_apply hZ MeasurableSet.univ, Measure.restrict_univ, ENNReal.div_self hZ hZ']⟩

/-- A function `h` that is locally stable on a window `W` of finite measure, with `h ∅ ≠ 0` and
a bound `φ` of finite integral over `W`, is normalisable: `0 < ∫ h < ∞` against the Poisson law,
so `configLaw μ W h` is a probability measure.
See van Lieshout, *Theory of Spatial Statistics*, Proposition 4.2. -/
theorem normalisable_of_isLocallyStable [DecidableEq S] (hWm : NullMeasurableSet W μ)
    (hW : μ W ≠ ∞) {φ : S → ℝ≥0} (hφ : ∫⁻ u in W, (φ u : ℝ≥0∞) ∂μ ≠ ∞)
    (hls : Probability.IsLocallyStable W φ h) (h0 : h ∅ ≠ 0) :
    0 < ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W ∧
      ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W < ∞ ∧ IsProbabilityMeasure (configLaw μ W h) := by
  have hpos : 0 < ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W :=
    lintegral_poissonConfigLaw_pos hW (ENNReal.coe_ne_zero.mpr h0)
  have hfin : ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W < ∞ :=
    lintegral_poissonConfigLaw_lt_top_of_isRuelleStable hWm hφ.lt_top hls.isRuelleStable
  exact ⟨hpos, hfin, isProbabilityMeasure_configLaw hpos.ne' hfin.ne⟩

end ConfigLaw

end TauCeti
