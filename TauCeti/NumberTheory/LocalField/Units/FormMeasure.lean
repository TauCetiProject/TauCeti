/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.ConvergenceFactor
public import TauCeti.NumberTheory.LocalField.Units.Haar.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.MeasureTheory.Group.Units
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard

/-!
# The form measure on the units of a local field

Let `K` be a nonarchimedean local field whose residue field has `q` elements, and `μ` an additive
Haar measure on `K`. The invariant form `dx/x` on `𝔾_m` gives the measure `|dx/x|_K = |x|_K⁻¹ μ`
on `K`. It is invariant under multiplication by every nonzero scalar
(`MeasureTheory.Measure.map_smul_withDensity_inv_normalizedAbsoluteValue`): multiplication by `c`
scales `μ` by `|c|_K⁻¹` and the density by `|c|_K`. Its restriction to `Kˣ` through `Units.val`,
`TauCeti.unitsFormMeasure K μ`, is therefore a σ-finite left-invariant measure on `Kˣ`, giving
the units `𝒪[K]ˣ` mass `(1 - q⁻¹) μ 𝒪[K]`, which is positive and finite since `𝒪[K]` is compact
and open. It is thus a Haar measure on `Kˣ`, and by uniqueness of Haar measure it is
`(1 - q⁻¹) μ(𝒪[K]) d^×x`, where `d^×x = TauCeti.unitsHaar K` is the normalized Haar measure with
`d^×x(𝒪[K]ˣ) = 1` (`TauCeti.unitsFormMeasure_eq_smul_unitsHaar`). In particular
`d^×x = (1 - q⁻¹)⁻¹ |dx/x|_K` when `μ 𝒪[K] = 1` (`TauCeti.unitsHaar_eq_smul_unitsFormMeasure`).

## Main declarations

* `TauCeti.unitsFormMeasure K μ`: the form measure on `Kˣ`, a σ-finite Haar measure.
* `TauCeti.map_val_unitsFormMeasure`: its pushforward to `K` is `|x|_K⁻¹ μ`.
* `TauCeti.unitsFormMeasure_unitFiltration_zero`: its mass on `𝒪[K]ˣ` is `(1 - q⁻¹) μ 𝒪[K]`.
* `TauCeti.unitsFormMeasure_eq_smul_unitsHaar`: `|dx/x|_K = (1 - q⁻¹) μ(𝒪[K]) d^×x`.
* `TauCeti.unitsHaar_eq_smul_unitsFormMeasure`: `d^×x = (1 - q⁻¹)⁻¹ |dx/x|_K` when
  `μ 𝒪[K] = 1`.
* `TauCeti.smul_unitsFormMeasure_unitFiltration_zero_eq_one_iff`: when `μ 𝒪[K] = 1`, the unique
  scalar giving `𝒪[K]ˣ` mass one is `(1 - q⁻¹)⁻¹`.
* `TauCeti.eventually_smul_unitsFormMeasure_eq_one_iff`: for a family of local fields with
  additive volume one on the integers, the rescaled form measures give the integral units mass
  one cofinitely iff the scalars agree cofinitely with `(1 - qᵢ⁻¹)⁻¹`.
* `TauCeti.not_eventually_smul_unitsFormMeasure_eq_one`: no constant works for an infinite such
  family in which each residue cardinality occurs only finitely often.
* `TauCeti.integral_unitsFormMeasure`: `∫_{Kˣ} h(u) |u|_K d|dx/x|_K(u) = ∫_K h dμ`.
* `TauCeti.exists_pos_forall_integral_eq_smul_integral_units`: for every Haar measure `ν` on
  `Kˣ`, `∫_K h dμ = c ∫_{Kˣ} h(u) |u|_K dν(u)` for a constant `c > 0`.
-/

public section

open MeasureTheory Measure Filter TauCeti ValuativeRel
open scoped NNReal ENNReal Pointwise

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsAddHaarMeasure]

variable (K) in
/-- The **form measure** `|dx/x|_K` on the units `Kˣ`: the restriction to `Kˣ`, through
`Units.val`, of the measure `|x|_K⁻¹ μ` with density `|x|_K⁻¹` against an additive Haar measure
`μ` on `K`. -/
noncomputable def unitsFormMeasure : Measure Kˣ :=
  (μ.withDensity fun x ↦ ((normalizedAbsoluteValue K x : ℝ≥0) : ℝ≥0∞)⁻¹).comap Units.val

omit [μ.IsAddHaarMeasure] in
/-- The form measure of a set of units is the measure `|x|_K⁻¹ μ` of its image in `K`. -/
theorem unitsFormMeasure_apply (s : Set Kˣ) :
    unitsFormMeasure K μ s =
      (μ.withDensity fun x ↦ ((normalizedAbsoluteValue K x : ℝ≥0) : ℝ≥0∞)⁻¹) (Units.val '' s) :=
  Units.measurableEmbedding_val₀.comap_apply _ s

/-- The pushforward of the form measure along `Units.val` is the measure `|x|_K⁻¹ μ` on `K`. -/
theorem map_val_unitsFormMeasure :
    (unitsFormMeasure K μ).map Units.val =
      μ.withDensity fun x ↦ ((normalizedAbsoluteValue K x : ℝ≥0) : ℝ≥0∞)⁻¹ :=
  Units.map_val_comap_val

instance isMulLeftInvariant_unitsFormMeasure : (unitsFormMeasure K μ).IsMulLeftInvariant :=
  Units.isMulLeftInvariant_comap_val fun u ↦
    map_smul_withDensity_inv_normalizedAbsoluteValue μ u.ne_zero

instance sigmaFinite_unitsFormMeasure : SigmaFinite (unitsFormMeasure K μ) := by
  have : SigmaFinite (μ.withDensity fun x ↦ ((normalizedAbsoluteValue K x : ℝ≥0) : ℝ≥0∞)⁻¹) := by
    refine SigmaFinite.withDensity_of_ne_top ?_
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (μ := μ) 0)
    by_contra h0
    exact hx (ENNReal.inv_ne_top.2 (by simpa using h0))
  refine SigmaFinite.of_map _ Units.measurableEmbedding_val₀.measurable.aemeasurable ?_
  rw [map_val_unitsFormMeasure]
  infer_instance

/-- **The form measure of the units of `𝒪[K]`** is `(1 - q⁻¹) μ 𝒪[K]`, where `q` is the
cardinality of the residue field. -/
theorem unitsFormMeasure_unitFiltration_zero :
    unitsFormMeasure K μ (unitFiltration K 0) = (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹) * μ 𝒪[K] := by
  rw [unitsFormMeasure_apply, image_unitFiltration_zero,
    withDensity_inv_normalizedAbsoluteValue_setOf_valuation_eq_one]

/-- The form measure is a Haar measure on `Kˣ`: it is left-invariant and gives the compact open
subgroup `𝒪[K]ˣ` the positive finite mass `(1 - q⁻¹) μ 𝒪[K]`. -/
instance isHaarMeasure_unitsFormMeasure : (unitsFormMeasure K μ).IsHaarMeasure := by
  have hO : IsCompact (𝒪[K] : Set K) := IsNonarchimedeanLocalField.isCompact_closedBall K 1
  refine isHaarMeasure_of_isCompact_nonempty_interior _ _
    (unitsIntegerPositiveCompacts K).isCompact (unitsIntegerPositiveCompacts K).interior_nonempty
    ?_ ?_ <;> rw [coe_unitsIntegerPositiveCompacts, unitsFormMeasure_unitFiltration_zero]
  · exact mul_ne_zero (one_sub_inv_natCard_residueField_ne_zero K)
      (Valuation.isOpen_integer.measure_ne_zero μ ⟨0, zero_mem _⟩)
  · exact ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) hO.measure_lt_top.ne

/-- **The form measure is a multiple of the normalized Haar measure.** For every additive Haar
measure `μ` on `K`, the form measure `|dx/x|_K` is `(1 - q⁻¹) μ(𝒪[K]) d^×x`. -/
theorem unitsFormMeasure_eq_smul_unitsHaar :
    unitsFormMeasure K μ = ((1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹) * μ 𝒪[K]) • unitsHaar K := by
  have := (Units.isEmbedding_val₀ (G₀ := K)).secondCountableTopology
  rw [measure_eq_div_smul (unitsFormMeasure K μ) (unitsHaar K) (s := unitFiltration K 0)
      (by rw [unitsHaar_unitFiltration_zero]; exact one_ne_zero)
      (by rw [unitsHaar_unitFiltration_zero]; exact ENNReal.one_ne_top),
    unitsHaar_unitFiltration_zero, div_one, unitsFormMeasure_unitFiltration_zero]

/-- **The normalized Haar measure of `Kˣ` is the form measure with its convergence factor.**
For the additive Haar measure `μ` on `K` with `μ 𝒪[K] = 1`, the Haar measure `d^×x` of `Kˣ`
normalized by `d^×x(𝒪[K]ˣ) = 1` is `(1 - q⁻¹)⁻¹ |dx/x|_K`. -/
theorem unitsHaar_eq_smul_unitsFormMeasure (hμ : μ 𝒪[K] = 1) :
    unitsHaar K = (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹)⁻¹ • unitsFormMeasure K μ := by
  rw [unitsFormMeasure_eq_smul_unitsHaar, hμ, mul_one, smul_smul,
    ENNReal.inv_mul_cancel (one_sub_inv_natCard_residueField_ne_zero K)
      (ENNReal.sub_ne_top ENNReal.one_ne_top), one_smul]

/-- When the integers have additive volume one, scaling the form measure by `c` gives the
integral units mass one exactly when `c = (1 - q⁻¹)⁻¹`, where `q` is the residue cardinality. -/
theorem smul_unitsFormMeasure_unitFiltration_zero_eq_one_iff (hμ : μ 𝒪[K] = 1) (c : ℝ≥0∞) :
    (c • unitsFormMeasure K μ) (unitFiltration K 0) = 1 ↔
      c = (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹)⁻¹ := by
  constructor
  · intro h
    apply ENNReal.eq_inv_of_mul_eq_one_left
    simpa only [smul_apply, smul_eq_mul, unitsFormMeasure_unitFiltration_zero, hμ, mul_one] using h
  · rintro rfl
    rw [← unitsHaar_eq_smul_unitsFormMeasure μ hμ, unitsHaar_unitFiltration_zero]

/-- Integrating `h(u) |u|_K` against the form measure `|dx/x|_K` on `Kˣ` gives the additive
integral of `h`. -/
theorem integral_unitsFormMeasure (h : K → ℂ) :
    ∫ u : Kˣ, h u * ((normalizedAbsoluteValue K (u : K) : ℝ) : ℂ) ∂unitsFormMeasure K μ =
      ∫ x, h x ∂μ := by
  have : NullSingletonClass μ := IsAddHaarMeasure.nullSingletonClass μ
  have hm : Measurable fun x : K ↦ ((normalizedAbsoluteValue K x : ℝ≥0) : ℝ≥0∞)⁻¹ :=
    (NNReal.isEmbedding_coe.continuous_iff.2 continuous_normalizedAbsoluteValue :
      Continuous fun x ↦ (normalizedAbsoluteValue K x : ℝ≥0)).measurable.coe_nnreal_ennreal.inv
  rw [← Units.measurableEmbedding_val₀.integral_map
      (g := fun x ↦ h x * ((normalizedAbsoluteValue K x : ℝ) : ℂ)),
    map_val_unitsFormMeasure, integral_withDensity_eq_integral_toReal_smul hm ?_]
  · refine integral_congr_ae ?_
    filter_upwards [μ.ae_ne 0] with x hx
    have hx' : ((normalizedAbsoluteValue K x : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (normalizedAbsoluteValue K).ne_zero hx
    have hc : ((normalizedAbsoluteValue K x : ℝ≥0) : ℝ) = normalizedAbsoluteValue K x := by
      rw [← NNReal.coe_toRealHom, map_nnratCast]
    simp only [ENNReal.toReal_inv, ENNReal.coe_toReal, hc, Complex.real_smul, Complex.ofReal_inv]
    field_simp
  · filter_upwards [μ.ae_ne 0] with x hx
    simpa using (normalizedAbsoluteValue K).ne_zero hx

/-- **Additive and multiplicative Haar measures.** For an additive Haar measure `μ` on `K` and a
Haar measure `ν` on `Kˣ` there is a constant `c > 0` with `∫ h dμ = c ∫_{Kˣ} h(u) |u|_K dν(u)`
for every `h : K → ℂ`: the form measure `|dx/x|_K` is a multiple of `ν`. -/
theorem exists_pos_forall_integral_eq_smul_integral_units (ν : Measure Kˣ) [ν.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ h : K → ℂ,
      ∫ x, h x ∂μ = c • ∫ u : Kˣ, h u * ((normalizedAbsoluteValue K (u : K) : ℝ) : ℂ) ∂ν := by
  have := (Units.isEmbedding_val₀ (G₀ := K)).secondCountableTopology
  have hρ := isMulLeftInvariant_eq_smul (unitsFormMeasure K μ) ν
  set c := haarScalarFactor (unitsFormMeasure K μ) ν
  refine ⟨c, NNReal.coe_pos.2 (haarScalarFactor_pos_of_isHaarMeasure _ _), fun h ↦ ?_⟩
  rw [← integral_unitsFormMeasure μ h, hρ, integral_smul_nnreal_measure, NNReal.smul_def]

section Family

variable {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, IsNonarchimedeanLocalField (F i)]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
  (ν : ∀ i, Measure (F i)) [∀ i, (ν i).IsAddHaarMeasure]

/-- For local fields with additive volume one on the integers, rescaled form measures give
unit mass to the integral units cofinitely exactly when the scalars agree cofinitely with
`(1 - qᵢ⁻¹)⁻¹`, where `qᵢ` is the residue cardinality. -/
theorem eventually_smul_unitsFormMeasure_eq_one_iff (hν : ∀ i, ν i 𝒪[F i] = 1)
    (c : ι → ℝ≥0∞) :
    (∀ᶠ i in cofinite, (c i • unitsFormMeasure (F i) (ν i)) (unitFiltration (F i) 0) = 1) ↔
      ∀ᶠ i in cofinite, c i = (1 - (Nat.card 𝓀[F i] : ℝ≥0∞)⁻¹)⁻¹ :=
  eventually_congr (.of_forall fun i ↦
    smul_unitsFormMeasure_unitFiltration_zero_eq_one_iff (ν i) (hν i) (c i))

/-- On an infinite family of local fields with only finitely many of each residue cardinality,
no constant rescales the form measures to give the integral units mass one cofinitely, when
the additive measures give the integers mass one. -/
theorem not_eventually_smul_unitsFormMeasure_eq_one [Infinite ι] (hν : ∀ i, ν i 𝒪[F i] = 1)
    (hq : ∀ n, {i | Nat.card 𝓀[F i] = n}.Finite) (c : ℝ≥0∞) :
    ¬ ∀ᶠ i in cofinite, (c • unitsFormMeasure (F i) (ν i)) (unitFiltration (F i) 0) = 1 := by
  simpa only [smul_apply, unitsFormMeasure_apply, image_unitFiltration_zero] using
    not_eventually_smul_withDensity_setOf_valuation_eq_one ν hν hq c

end Family

end TauCeti
