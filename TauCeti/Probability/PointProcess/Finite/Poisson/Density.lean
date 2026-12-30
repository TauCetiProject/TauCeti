/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.ConfigLaw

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
* `TauCeti.configLaw_prod_eq_poissonConfigLaw`: the normalised law with weight `∏_{u ∈ x} ρ(u)`
  against `poissonConfigLaw μ W` is the Poisson law with intensity `ρ · μ`, for every `ρ`,
  measurable or not.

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

/-- For an intensity `ρ` with `∫_W ρ dμ = ∞`, the product `∏_{u ∈ x} ρ(u)` has infinite integral
against the Poisson law on a window of finite mass: already the one-point configurations have
an infinite contribution. -/
private theorem lintegral_prod_poissonConfigLaw_eq_top (μ : Measure S) {W : Set S}
    (hW : μ W ≠ ∞) {ρ : S → ℝ≥0∞} (hρW : ∫⁻ u in W, ρ u ∂μ = ∞) :
    ∫⁻ x, ∏ u ∈ x, ρ u ∂poissonConfigLaw μ W = ∞ := by
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  -- replace `ρ` by a measurable minorant `φ` with the same integral
  obtain ⟨φ, hφ, hφρ, hφW⟩ := exists_measurable_le_lintegral_eq (μ.restrict W) ρ
  -- a measurable minorant of the product: the largest factor where all factors are at least `1`
  let F : Finset S → ℝ≥0∞ := fun x ↦ {x : Finset S | ∀ u ∈ x, 1 ≤ φ u}.indicator (·.sup φ) x
  have hF : Measurable F := by
    refine (measurable_iff_measurable_comp_toConfig _).2 fun n ↦ ?_
    have hset : MeasurableSet {x : Fin n → S | ∀ i, 1 ≤ φ (x i)} :=
      measurableSet_setOfPred.2 (Measurable.forall fun i ↦ measurableSet_setOfPred.1
        (measurableSet_le measurable_const (hφ.comp (measurable_pi_apply i))))
    have hsup : Measurable fun x : Fin n → S ↦ ⨆ i, φ (x i) :=
      .iSup fun i ↦ hφ.comp (measurable_pi_apply i)
    convert hsup.indicator hset using 2 with x
    simp [F, Set.indicator_apply, mem_toConfig, Finset.sup_eq_iSup, iSup_exists, iSup_comm]
  have hle (x : Finset S) : F x ≤ ∏ u ∈ x, ρ u := by
    refine Set.indicator_apply_le' (fun hx ↦ Finset.sup_le fun u hu ↦ ?_) fun _ ↦ zero_le
    exact (Finset.single_le_prod (fun v hv ↦ hx v hv) hu).trans (prod_le_prod fun v _ ↦ hφρ v)
  refine top_unique (le_trans ?_ (lintegral_mono hle))
  rw [lintegral_poissonConfigLaw μ W hF]
  refine (le_of_eq ?_).trans (le_tsum _ 1)
  -- only the part of the window where `φ` is less than `1` is lost, and it contributes little
  have h1 (x : Fin 1 → S) :
      F (toConfig x) = {u | 1 ≤ φ u}.indicator φ (MeasurableEquiv.funUnique (Fin 1) S x) := by
    have hs : toConfig x = {x default} := by
      ext u
      simp [eq_comm]
    simp [F, hs, Set.indicator_apply]
  have h2 : ∫⁻ x, {u | 1 ≤ φ u}.indicator φ (MeasurableEquiv.funUnique (Fin 1) S x)
      ∂Measure.pi (fun _ : Fin 1 ↦ μ.restrict W) =
        ∫⁻ u, {u | 1 ≤ φ u}.indicator φ u ∂μ.restrict W := by
    convert (measurePreserving_funUnique (μ.restrict W) (Fin 1)).lintegral_comp
      (hφ.indicator (measurableSet_le measurable_const hφ))
  have h3 : ∫⁻ u, {u | 1 ≤ φ u}.indicator φ u ∂μ.restrict W = ∞ := by
    by_contra h
    have hφ1 (u : S) : φ u ≤ {u | 1 ≤ φ u}.indicator φ u + 1 := by
      by_cases hu : 1 ≤ φ u
      · simp [hu]
      · simpa [hu] using (not_le.1 hu).le
    refine ((lintegral_mono hφ1).trans_lt ?_).ne (hφW ▸ hρW)
    rw [lintegral_add_right _ measurable_const, lintegral_one]
    finiteness
  simp_rw [h1]
  rw [h2, h3, ENNReal.mul_top]
  exact ENNReal.div_ne_zero.2 ⟨by simpa using hW, ENNReal.natCast_ne_top _⟩

/-- If almost every tuple of points of the window has distinct entries, then the density
`poissonConfigDensity μ W ρ` has integral at most one against the Poisson law, without
measurability of `ρ`. -/
private theorem lintegral_poissonConfigDensity_le_one {μ : Measure S} {W : Set S}
    (hinj : ∀ n : ℕ, ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ μ.restrict W, Injective x) (ρ : S → ℝ≥0) :
    ∫⁻ x, poissonConfigDensity μ W ρ x ∂poissonConfigLaw μ W ≤ 1 := by
  by_cases hW : μ W = ∞
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top μ hW]
  by_cases hρW : ∫⁻ u in W, ρ u ∂μ = ∞
  · simp [poissonConfigDensity_def, hρW]
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, (b : ℝ≥0∞) = ∫⁻ u in W, ρ u ∂μ := ⟨_, ENNReal.coe_toNNReal hρW⟩
  set c := ENNReal.ofReal (Real.exp (μ W).toReal) * ENNReal.expNeg b with hc
  have hterm (n : ℕ) : ∫⁻ x, poissonConfigDensity μ W ρ x
      ∂(Measure.pi fun _ : Fin n ↦ μ.restrict W).map toConfig ≤ c * (b : ℝ≥0∞) ^ n := by
    refine (lintegral_map_le _ (measurable_toConfig n).aemeasurable).trans ?_
    rw [lintegral_congr_ae ((hinj n).mono fun x hx ↦
      poissonConfigDensity_toConfig_of_injective μ W ρ hx),
      lintegral_const_mul' _ _ (by finiteness), ← hb]
    gcongr
    simpa [hb] using lintegral_fintype_prod_le_prod (fun _ : Fin n ↦ μ.restrict W) fun _ ↦ ρ
  have hsum : ∑' n : ℕ, (ENNReal.expNeg b : ℝ≥0∞) * (b : ℝ≥0∞) ^ n / n.factorial = 1 := by
    simpa using ENNReal.tsum_coe_expNeg_mul_pow_div_factorial b 1
  rw [lintegral_poissonConfigLaw_eq_tsum, ← hsum]
  refine tsum_le_tsum fun n ↦ (mul_le_mul_right (hterm n) _).trans_eq ?_
  -- the factors `e^{μ(W)}` and `e^{-μ(W)}` cancel
  rw [← one_mul ((ENNReal.expNeg b : ℝ≥0∞) * _ / _), ← ENNReal.ofReal_exp_toReal_mul_expNeg_self hW]
  simp only [hc, div_eq_mul_inv]
  ring

/-- **A product weight gives an inhomogeneous Poisson law.** For a reference measure `μ` without
atoms in the window `W` and `μ(W) < ∞`, in a space with measurable diagonal, and any intensity `ρ`,
the normalised law with weight `∏_{u ∈ x} ρ(u)` is the Poisson law with intensity `ρ · μ` on `W`.
When `∫_W ρ dμ = ∞` both sides are zero. -/
theorem configLaw_prod_eq_poissonConfigLaw [MeasurableEq S] (μ : Measure S) {W : Set S}
    [NullSingletonClass (μ.restrict W)] (hW : μ W ≠ ∞) (ρ : S → ℝ≥0) :
    configLaw μ W (fun x ↦ ∏ u ∈ x, ρ u) =
      poissonConfigLaw (μ.withDensity fun u ↦ (ρ u : ℝ≥0∞)) W := by
  by_cases hρW : ∫⁻ u in W, ρ u ∂μ = ∞
  · rw [poissonConfigLaw_eq_zero_of_measure_eq_top _
      ((withDensity_apply_of_ne_top _ hW).trans hρW)]
    refine configLaw_eq_zero_of_lintegral_eq_top ?_
    simpa using lintegral_prod_poissonConfigLaw_eq_top μ hW hρW
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  -- replace `ρ` by a measurable minorant `φ` with the same integral over every set
  obtain ⟨φ', hφ', hφρ, hφ'W⟩ := exists_measurable_le_forall_setLIntegral_eq (μ.restrict W)
    fun u ↦ (ρ u : ℝ≥0∞)
  lift φ' to S → ℝ≥0 using fun u ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hφρ u) with φ
  have hφ : Measurable φ := measurable_coe_nnreal_ennreal_iff.1 hφ'
  have hφW : ∫⁻ u in W, ρ u ∂μ = ∫⁻ u in W, φ u ∂μ := by simpa using hφ'W Set.univ
  have hrestrict : (μ.withDensity fun u ↦ (ρ u : ℝ≥0∞)).restrict W =
      (μ.withDensity fun u ↦ (φ u : ℝ≥0∞)).restrict W := by
    rw [restrict_withDensity_of_ne_top _ hW, restrict_withDensity_of_ne_top _ hW]
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs, hφ'W]
  -- the Poisson densities of `φ` and `ρ` are ordered and have integral one
  have hle : poissonConfigDensity μ W φ ≤ poissonConfigDensity μ W ρ := fun x ↦ by
    rw [poissonConfigDensity_def, poissonConfigDensity_def, hφW]
    exact mul_le_mul_right (prod_le_prod fun u _ ↦ hφρ u) _
  have h1 := lintegral_poissonConfigDensity_eq_one μ hW hφ.aemeasurable (hφW ▸ hρW)
  have h2 : ∫⁻ x, poissonConfigDensity μ W ρ x ∂poissonConfigLaw μ W = 1 :=
    (lintegral_poissonConfigDensity_le_one
      (fun n ↦ Probability.ae_injective_pi fun _ : Fin n ↦ μ.restrict W) ρ).antisymm
      (h1 ▸ lintegral_mono hle)
  have : IsFiniteMeasure ((poissonConfigLaw μ W).withDensity (poissonConfigDensity μ W φ)) :=
    isFiniteMeasure_withDensity (h1 ▸ ENNReal.one_ne_top)
  have heq := Measure.eq_of_le_of_measure_univ_eq
    (withDensity_mono (μ := poissonConfigLaw μ W) (ae_of_all _ hle))
    (by rw [withDensity_apply _ .univ, withDensity_apply _ .univ, Measure.restrict_univ, h1, h2])
  rw [poissonConfigLaw_congr hrestrict, poissonConfigLaw_withDensity_eq μ hW hφ.aemeasurable, heq,
    configLaw_def]
  -- the density of `ρ` is a constant times the weight, so the constant is `Z⁻¹`
  simp_rw [poissonConfigDensity_def, ← ENNReal.ofNNReal_finsetProd] at h2
  rw [lintegral_const_mul' _ _ (by finiteness)] at h2
  congr with x
  rw [poissonConfigDensity_def, ← ENNReal.ofNNReal_finsetProd, div_eq_mul_inv,
    ENNReal.eq_inv_of_mul_eq_one_left h2, mul_comm]

end TauCeti
