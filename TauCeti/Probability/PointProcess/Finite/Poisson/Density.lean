/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Poisson.ConfigLaw

import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity.Restrict
import TauCeti.Probability.Independence.InfinitePi

/-!
# Densities of inhomogeneous Poisson laws

For an intensity `ρ : S → ℝ≥0` a.e. measurable on a window `W` of finite reference measure `μ`,
the Poisson law with intensity `ρ · μ` on `W` has an explicit density against the Poisson law with
intensity `μ` on the same window:
`poissonConfigDensity μ W ρ x = e^{μ(W) - ∫_W ρ dμ} ∏_{u ∈ x} ρ(u)`.
This is the basic formula behind every Poisson likelihood: the likelihood ratio of two Poisson
laws on a window, their Hellinger affinity and their Kullback–Leibler divergence are all computed
from it.

The density is stated on the carrier `Finset S` with the σ-algebra `configMeasurableSpace`, and
needs the reference measure to be atomless on the window: with atoms, `toConfig` merges repeated
points and the two Poisson sums no longer match term by term.

## Main definitions

* `TauCeti.poissonConfigDensity μ W ρ`: the density `e^{μ(W) - ∫_W ρ dμ} ∏_{u ∈ x} ρ(u)`.

## Main statements

* `TauCeti.poissonConfigLaw_withDensity_eq`: the Poisson law with intensity `ρ · μ` is
  `poissonConfigDensity μ W ρ · poissonConfigLaw μ W`.
* `TauCeti.lintegral_poissonConfigDensity_eq_one`: for `∫_W ρ dμ < ∞` the density has integral one
  against `poissonConfigLaw μ W`.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Proposition 3.8(ii), (3.11) and (6.2).
* M. N. M. van Lieshout, *Theory of Spatial Statistics*, CRC Press, 2019, Example 4.9 and (4.8),
  p. 105.
-/

public section

noncomputable section

open MeasureTheory Function Finset
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]

/-- The density `e^{μ(W) - ∫_W ρ dμ} ∏_{u ∈ x} ρ(u)` of the Poisson law with intensity `ρ · μ`
against the Poisson law with intensity `μ` on the window `W`. The factor `e^{-∫_W ρ dμ}` is
`ENNReal.expNeg`, so the density vanishes when `ρ` has infinite integral over `W`. -/
def poissonConfigDensity (μ : Measure S) (W : Set S) (ρ : S → ℝ≥0) (x : Finset S) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (μ W).toReal) * ENNReal.expNeg (∫⁻ u in W, ρ u ∂μ) *
    ∏ u ∈ x, (ρ u : ℝ≥0∞)

/-- The defining formula of `TauCeti.poissonConfigDensity`. -/
theorem poissonConfigDensity_def (μ : Measure S) (W : Set S) (ρ : S → ℝ≥0) (x : Finset S) :
    poissonConfigDensity μ W ρ x = ENNReal.ofReal (Real.exp (μ W).toReal) *
      ENNReal.expNeg (∫⁻ u in W, ρ u ∂μ) * ∏ u ∈ x, (ρ u : ℝ≥0∞) :=
  (rfl)

/-- At the empty configuration the density is the normalising constant
`e^{μ(W) - ∫_W ρ dμ}`. -/
@[simp] theorem poissonConfigDensity_empty (μ : Measure S) (W : Set S) (ρ : S → ℝ≥0) :
    poissonConfigDensity μ W ρ ∅ =
      ENNReal.ofReal (Real.exp (μ W).toReal) * ENNReal.expNeg (∫⁻ u in W, ρ u ∂μ) := by
  simp [poissonConfigDensity_def]

/-- Adding a new point `ξ` to a configuration multiplies the density by `ρ(ξ)`. -/
theorem poissonConfigDensity_insert [DecidableEq S] (μ : Measure S) (W : Set S) (ρ : S → ℝ≥0)
    {x : Finset S} {ξ : S} (hξ : ξ ∉ x) :
    poissonConfigDensity μ W ρ (insert ξ x) = ρ ξ * poissonConfigDensity μ W ρ x := by
  simp only [poissonConfigDensity_def, prod_insert hξ]
  ring

/-- The Poisson density is finite at every configuration. -/
@[simp, aesop (rule_sets := [finiteness]) safe apply]
theorem poissonConfigDensity_ne_top (μ : Measure S) (W : Set S) (ρ : S → ℝ≥0) (x : Finset S) :
    poissonConfigDensity μ W ρ x ≠ ∞ := by
  rw [poissonConfigDensity_def]
  exact ENNReal.mul_ne_top (by finiteness) (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top)

/-- The Poisson density of a measurable intensity function is measurable in the configuration,
for a measurable diagonal. -/
@[fun_prop] theorem measurable_poissonConfigDensity [MeasurableEq S] (μ : Measure S) (W : Set S)
    {ρ : S → ℝ≥0} (hρ : Measurable ρ) : Measurable (poissonConfigDensity μ W ρ) :=
  measurable_const.mul (measurable_prod_config (measurable_coe_nnreal_ennreal.comp hρ))

/-- On a tuple with distinct entries, the density is the normalising constant times the product
of the intensity at the entries. -/
private theorem poissonConfigDensity_toConfig_of_injective (μ : Measure S) (W : Set S)
    (ρ : S → ℝ≥0) {n : ℕ} {x : Fin n → S} (hx : Injective x) :
    poissonConfigDensity μ W ρ (toConfig x) = ENNReal.ofReal (Real.exp (μ W).toReal) *
      ENNReal.expNeg (∫⁻ u in W, ρ u ∂μ) * ∏ i, (ρ (x i) : ℝ≥0∞) := by
  classical
  rw [poissonConfigDensity_def, toConfig_def, prod_image fun i _ j _ h ↦ hx h]

private theorem poissonConfigLaw_withDensity_eq_of_measurable [MeasurableEq S]
    (μ : Measure S) {W : Set S}
    [NullSingletonClass (μ.restrict W)] (hW : μ W ≠ ∞)
    {ρ : S → ℝ≥0} (hρ : Measurable ρ) :
    poissonConfigLaw (μ.withDensity fun u ↦ (ρ u : ℝ≥0∞)) W =
      (poissonConfigLaw μ W).withDensity (poissonConfigDensity μ W ρ) := by
  set ρ' : S → ℝ≥0∞ := fun u ↦ (ρ u : ℝ≥0∞)
  have hρ' : Measurable ρ' := measurable_coe_nnreal_ennreal.comp hρ
  have hνW : (μ.withDensity ρ') W = ∫⁻ u in W, ρ u ∂μ := withDensity_apply_of_ne_top _ hW
  -- An intensity of infinite mass on `W` makes both sides vanish.
  by_cases hρW : ∫⁻ u in W, ρ u ∂μ = ∞
  · have h0 : poissonConfigDensity μ W ρ = 0 := by
      ext x
      simp [poissonConfigDensity_def, hρW]
    rw [poissonConfigLaw_eq_zero_of_measure_eq_top _ (hνW.trans hρW), h0, withDensity_zero]
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  have : IsFiniteMeasure ((μ.restrict W).withDensity ρ') := isFiniteMeasure_withDensity hρW
  -- The tuple measures of the left side are the tuple measures of `μ` weighted by `∏ ρ(xᵢ)`.
  have hpi (n : ℕ) : (Measure.pi fun _ : Fin n ↦ (μ.withDensity ρ').restrict W) =
      (Measure.pi fun _ : Fin n ↦ μ.restrict W).withDensity fun x ↦ ∏ i, ρ' (x i) := by
    simp_rw [restrict_withDensity_of_ne_top ρ' hW]
    exact pi_withDensity _ fun _ ↦ hρ'
  -- The normalising constants cancel against the Poisson weights.
  have hexp := ENNReal.ofReal_exp_toReal_mul_expNeg_self hW
  ext s hs
  have hdens := measurable_poissonConfigDensity μ W hρ
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_poissonConfigLaw _ _ (hdens.indicator hs), poissonConfigLaw_apply _ _ hs, hνW]
  refine tsum_congr fun n ↦ ?_
  have hs' : MeasurableSet (toConfig (n := n) ⁻¹' s) := measurable_toConfig n hs
  -- On tuples with distinct entries the density is the product density, up to the constant.
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ.restrict W).restrict (toConfig ⁻¹' s),
      poissonConfigDensity μ W ρ (toConfig x) = ENNReal.ofReal (Real.exp (μ W).toReal) *
        ENNReal.expNeg (∫⁻ u in W, ρ u ∂μ) * ∏ i, ρ' (x i) :=
    ae_restrict_of_ae <| (Probability.ae_injective_pi fun _ : Fin n ↦ μ.restrict W).mono
      fun x hx ↦ poissonConfigDensity_toConfig_of_injective μ W ρ hx
  simp_rw [← Set.indicator_comp_right (g := poissonConfigDensity μ W ρ) toConfig]
  rw [lintegral_indicator hs']
  simp only [Function.comp_apply]
  rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ (by finiteness), hpi,
    withDensity_apply _ hs']
  generalize ∫⁻ x in toConfig ⁻¹' s, ∏ i, ρ' (x i) ∂Measure.pi (fun _ ↦ μ.restrict W) = I
  rw [← one_mul ((ENNReal.expNeg (∫⁻ u in W, ρ u ∂μ) : ℝ≥0∞) / n.factorial * I), ← hexp]
  simp only [div_eq_mul_inv]
  ring

/-- **Poisson densities.** For a reference measure `μ` without atoms in the window `W` and
`μ(W) < ∞`, and an intensity `ρ` a.e. measurable on `W`, the Poisson law with intensity
`ρ · μ` on `W` is `poissonConfigDensity μ W ρ · poissonConfigLaw μ W`. When `∫_W ρ dμ = ∞`
both sides are zero. -/
theorem poissonConfigLaw_withDensity_eq [MeasurableEq S] (μ : Measure S) {W : Set S}
    [NullSingletonClass (μ.restrict W)] (hW : μ W ≠ ∞)
    {ρ : S → ℝ≥0} (hρ : AEMeasurable ρ (μ.restrict W)) :
    poissonConfigLaw (μ.withDensity fun u ↦ (ρ u : ℝ≥0∞)) W =
      (poissonConfigLaw μ W).withDensity (poissonConfigDensity μ W ρ) := by
  -- replace `ρ` by a measurable intensity that agrees with it almost everywhere on `W`
  have hmk : (fun u ↦ (ρ u : ℝ≥0∞)) =ᵐ[μ.restrict W] fun u ↦ (hρ.mk _ u : ℝ≥0∞) :=
    hρ.ae_eq_mk.fun_comp _
  have hrestrict : (μ.withDensity fun u ↦ (ρ u : ℝ≥0∞)).restrict W =
      (μ.withDensity fun u ↦ (hρ.mk _ u : ℝ≥0∞)).restrict W := by
    rw [restrict_withDensity_of_ne_top _ hW, restrict_withDensity_of_ne_top _ hW,
      withDensity_congr_ae hmk]
  rw [poissonConfigLaw_congr hrestrict,
    poissonConfigLaw_withDensity_eq_of_measurable μ hW hρ.measurable_mk]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_forall_mem_poissonConfigLaw μ W hmk] with x hxmk
  rw [poissonConfigDensity_def, poissonConfigDensity_def, lintegral_congr_ae hmk,
    Finset.prod_congr rfl hxmk]

/-- **Normalisation of Poisson densities.** For a reference measure `μ` without atoms in the
window `W`, `μ(W) < ∞`, and an intensity `ρ` a.e. measurable on `W` with `∫_W ρ dμ < ∞`, the density
`poissonConfigDensity μ W ρ` has integral one against `poissonConfigLaw μ W`. -/
theorem lintegral_poissonConfigDensity_eq_one [MeasurableEq S] (μ : Measure S) {W : Set S}
    [NullSingletonClass (μ.restrict W)] (hW : μ W ≠ ∞) {ρ : S → ℝ≥0}
    (hρ : AEMeasurable ρ (μ.restrict W)) (hρW : ∫⁻ u in W, ρ u ∂μ ≠ ∞) :
    ∫⁻ x, poissonConfigDensity μ W ρ x ∂poissonConfigLaw μ W = 1 := by
  have hν : (μ.withDensity fun u ↦ (ρ u : ℝ≥0∞)) W ≠ ∞ :=
    (withDensity_apply_of_ne_top _ hW).trans_ne hρW
  have h := (isProbabilityMeasure_poissonConfigLaw _ hν).measure_univ
  rwa [poissonConfigLaw_withDensity_eq μ hW hρ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

end TauCeti
