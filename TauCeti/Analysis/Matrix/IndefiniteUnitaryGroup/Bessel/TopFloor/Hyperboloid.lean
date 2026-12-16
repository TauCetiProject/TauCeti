/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.TopFloor.Cartan
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Complex
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Polar
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.MeasurePreserving
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.MeasureTheory.Constructions.Polish.WithDensity
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# The hyperboloid measure and top-floor chart law over `ℂ`

For the split unitary group `G₁` of `ϱ` hyperbolic planes plus `V_ϱ = X₀ ⊕ ℂ z` (`X₀ = ℂ^κ`,
`h(z, z) = -1`), this file defines pushforward measures along `TauCeti.hyperboloidPoint` in `V_ϱ`
(carried by `h(v, v) = Γ` under `OpensMeasurableSpace (unitaryGroup κ ℂ)`) and relates the
top-floor chart law of `TauCeti.floorChart` to `TauCeti.hyperboloidMeasure` at `Γ = -1`.

Given `k₀ ∈ κ`, a measure `μ` on `U(κ)`, and `Γ : ℝ`, `TauCeti.hyperboloidPoint ϱ k₀ Γ` sends
`(c, u)` to `√(Γ + |c|²) (u x_{k₀}) + c z` (zero off `V_ϱ`), and pushing forward
`1_{0 < Γ + |c|²} (2 π^k (Γ + |c|²)^{k-1} / (k - 1)!) dc × dμ(u)` defines
`TauCeti.hyperboloidMeasure ϱ k₀ μ Γ`. Under `OpensMeasurableSpace (unitaryGroup κ ℂ)`, this
measure is carried by the hyperboloid `h(v, v) = Γ` (`TauCeti.ae_hyperboloidMeasure`), and under
`SFinite μ` it satisfies the iterated-integral formula `TauCeti.lintegral_hyperboloidMeasure`.
For a right-invariant probability measure `μ` on `U(κ)`, polar coordinates on each slice
`X₀ × {c}` of `V_ϱ` rewrite the `X₀`-integral in terms of `hyperboloidDensity` and
`hyperboloidPoint` (`TauCeti.lintegral_slice_eq_hyperboloid`), and the family
`β ↦ hyperboloidMeasure ϱ k₀ μ (2 * (β : ℂ).im)` disintegrates Lebesgue measure on `V_ϱ` (extended
by zero to `ℂ^{BesselIndex ϱ κ}`) along `splitGram ϱ (middleGram 1)`
(`TauCeti.isDisintegration_hyperboloidMeasure`).
For each floor `l`, `TauCeti.floorChartLaw ϱ k₀ l` is the image of
`TauCeti.floorChartDensity ϱ κ l c dc` under `c ↦ (floorChart ϱ k₀ l c)⁻¹`. On the top floor
`l = ϱ`, for any s-finite inversion-invariant measure `μ` on `U(κ)`, the orbit map `σ ↦ σ⁻¹ z`
carries `floorChartLaw ϱ k₀ ϱ ∗ₘ (splitInclusion ϱ 1)_* μ` to `hyperboloidMeasure ϱ k₀ μ (-1)`
(`TauCeti.map_inv_mulVec_single_z_floorChartLaw_top_mconv`).

## Main definitions and results

* `TauCeti.hyperboloidPoint`, `TauCeti.hyperboloidDensity`, `TauCeti.hyperboloidMeasure`,
  `TauCeti.star_hyperboloidPoint_dotProduct_splitGram_mulVec_hyperboloidPoint`,
  `TauCeti.ae_hyperboloidMeasure`, `TauCeti.lintegral_hyperboloidMeasure`,
  `TauCeti.lintegral_slice_eq_hyperboloid`, `TauCeti.continuous_lintegral_hyperboloidMeasure`,
  `TauCeti.isDisintegration_hyperboloidMeasure`: hyperboloid parametrization, radial density,
  pushforward measure (carried by `h(v, v) = Γ` under `OpensMeasurableSpace (unitaryGroup κ ℂ)`),
  polar coordinates on slices of `V_ϱ`, continuity in `Γ`, and disintegration of Lebesgue measure
  on `V_ϱ`.
* `TauCeti.floorChartDensity`, `TauCeti.floorChartLaw`, `TauCeti.measurable_floorChart`,
  `TauCeti.lintegral_floorChartLaw`: floor chart densities, measurability, and laws `L_l` on `G₁`.
* `TauCeti.map_inv_mulVec_single_z_floorChartLaw_top_mconv`: orbit law of
  `L_ϱ ∗ₘ (splitInclusion ϱ 1)_* μ`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/DiscreteSeries/Bruhat/ComplexPlace.lean` (`New.Floors.cellDensity`, `New.Floors.cellLaw`,
`New.Floors.hyperboloidPoint`, `New.Floors.hyperboloidMeasure`,
`New.Floors.star_dotProduct_hyperboloidPoint`, `New.Floors.lintegral_hyperboloidMeasure`,
`New.Floors.lintegral_slice_eq_hyperboloid`, `New.Floors.isDisintegration_hyperboloidMeasure`,
`New.Floors.map_orbitPoint_cellLaw_top`), generalized
from Haar measure and `1 < #κ` to any right-invariant probability (respectively s-finite
inversion-invariant) measure `μ` on `U(κ)` and all finite nonempty `κ`.
-/

public section

open Matrix MeasureTheory Set Topology
open scoped ENNReal NNReal Nat Real CompactlySupported MeasureTheory

namespace TauCeti

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The point `√(Γ + ‖c‖²) (u x_{k₀}) + c z` of `X₀ ⊕ ℂ z`, extended by zero to
`BesselIndex ϱ κ → ℂ`. When `0 ≤ Γ + ‖c‖²` it lies on the hyperboloid `h(v, v) = Γ`. -/
noncomputable def hyperboloidPoint (ϱ : ℕ) (k₀ : κ) (Γ : ℝ) (p : ℂ × unitaryGroup κ ℂ) :
    BesselIndex ϱ κ → ℂ :=
  Sum.elim 0 (Sum.elim (Sum.elim
    (fun i ↦ ((√(Γ + ‖p.1‖ ^ 2) : ℝ) : ℂ) * (p.2 : Matrix κ κ ℂ) i k₀)
    (fun _ ↦ p.1)) 0)

/-- `hyperboloidPoint` vanishes on the `e_a` coordinates. -/
@[simp]
theorem hyperboloidPoint_inl (ϱ : ℕ) (k₀ : κ) (Γ : ℝ) (p : ℂ × unitaryGroup κ ℂ) (a : Fin ϱ) :
    hyperboloidPoint ϱ k₀ Γ p (.inl a) = 0 := (rfl)

/-- On the `X₀` coordinates, `hyperboloidPoint` is `√(Γ + ‖c‖²) (u x_{k₀})`. -/
@[simp]
theorem hyperboloidPoint_inr_inl_inl (ϱ : ℕ) (k₀ : κ) (Γ : ℝ) (p : ℂ × unitaryGroup κ ℂ)
    (i : κ) :
    hyperboloidPoint ϱ k₀ Γ p (.inr (.inl (.inl i))) =
      ((√(Γ + ‖p.1‖ ^ 2) : ℝ) : ℂ) * (p.2 : Matrix κ κ ℂ) i k₀ := (rfl)

/-- At `z`, `hyperboloidPoint` has coordinate `c`. -/
@[simp]
theorem hyperboloidPoint_z (ϱ : ℕ) (k₀ : κ) (Γ : ℝ) (p : ℂ × unitaryGroup κ ℂ) :
    hyperboloidPoint ϱ k₀ Γ p (BesselIndex.z ϱ κ) = p.1 := (rfl)

/-- `hyperboloidPoint` vanishes on the `e*_a` coordinates. -/
@[simp]
theorem hyperboloidPoint_inr_inr (ϱ : ℕ) (k₀ : κ) (Γ : ℝ) (p : ℂ × unitaryGroup κ ℂ)
    (a : Fin ϱ) :
    hyperboloidPoint ϱ k₀ Γ p (.inr (.inr a)) = 0 := (rfl)

/-- `hyperboloidPoint` depends continuously on `(Γ, c, u)`. -/
@[fun_prop]
theorem continuous_hyperboloidPoint_uncurry (ϱ : ℕ) (k₀ : κ) :
    Continuous fun q : ℝ × ℂ × unitaryGroup κ ℂ ↦ hyperboloidPoint ϱ k₀ q.1 q.2 := by
  refine continuous_pi fun j ↦ ?_
  rcases j with _ | (i | ⟨⟩) | _
  · exact continuous_const
  · simp only [hyperboloidPoint_inr_inl_inl]
    have hu : Continuous fun q : ℝ × ℂ × unitaryGroup κ ℂ ↦ (q.2.2 : Matrix κ κ ℂ) i k₀ :=
      ((continuous_subtypeVal :
          Continuous fun u : unitaryGroup κ ℂ ↦ (u : Matrix κ κ ℂ)).matrix_elem i k₀).comp
        (continuous_snd.comp continuous_snd)
    have hr : Continuous fun q : ℝ × ℂ × unitaryGroup κ ℂ ↦
        ((√(q.1 + ‖q.2.1‖ ^ 2) : ℝ) : ℂ) := by fun_prop
    exact hr.mul hu
  · exact continuous_fst.comp continuous_snd
  · exact continuous_const

/-- `hyperboloidPoint ϱ k₀ Γ` is continuous in `(c, u)`. -/
@[fun_prop]
theorem continuous_hyperboloidPoint (ϱ : ℕ) (k₀ : κ) (Γ : ℝ) :
    Continuous (hyperboloidPoint ϱ k₀ Γ) :=
  (continuous_hyperboloidPoint_uncurry ϱ k₀).comp (continuous_const.prodMk continuous_id)

/-- For `0 ≤ Γ + ‖c‖²`, the point `hyperboloidPoint ϱ k₀ Γ (c, u)` lies on the hyperboloid
`h(v, v) = Γ` for `splitGram ϱ (middleGram 1)`. -/
theorem star_hyperboloidPoint_dotProduct_splitGram_mulVec_hyperboloidPoint {ϱ : ℕ} (k₀ : κ) {Γ : ℝ}
    {c : ℂ} (hΓ : 0 ≤ Γ + ‖c‖ ^ 2) (u : unitaryGroup κ ℂ) :
    star (hyperboloidPoint ϱ k₀ Γ (c, u)) ⬝ᵥ
      splitGram ϱ (middleGram 1) *ᵥ hyperboloidPoint ϱ k₀ Γ (c, u) = Γ := by
  let x : κ → ℂ := Pi.single k₀ ((√(Γ + ‖c‖ ^ 2) : ℝ) : ℂ)
  have hunit : star ((u : Matrix κ κ ℂ) *ᵥ x) ⬝ᵥ ((u : Matrix κ κ ℂ) *ᵥ x) =
      ((Γ + ‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup u.property x x]
    simp only [x, Pi.star_single, single_dotProduct, Pi.single_eq_same, Complex.star_def,
      Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hΓ]
  have hblock : star (hyperboloidPoint ϱ k₀ Γ (c, u)) ⬝ᵥ
      splitGram ϱ (middleGram 1) *ᵥ hyperboloidPoint ϱ k₀ Γ (c, u) =
      star ((u : Matrix κ κ ℂ) *ᵥ x) ⬝ᵥ ((u : Matrix κ κ ℂ) *ᵥ x) - star c * c := by
    have hmul : (u : Matrix κ κ ℂ) *ᵥ x =
        fun i ↦ ((√(Γ + ‖c‖ ^ 2) : ℝ) : ℂ) * (u : Matrix κ κ ℂ) i k₀ := by
      ext i; simp [x, Matrix.mulVec_single, mul_comm]
    rw [hmul]
    simp [hyperboloidPoint, dotProduct, mulVec, Fintype.sum_sum_type, Matrix.one_apply,
      sub_eq_add_neg]
  rw [hblock, hunit, Complex.star_def, Complex.conj_mul', Complex.ofReal_add, Complex.ofReal_pow,
    add_sub_cancel_right]

/-- The radial density `1_{0 < Γ + ‖c‖²} (2 π^k (Γ + ‖c‖²)^{k-1} / (k - 1)!)` on `ℂ`, where
`k = Fintype.card κ`. -/
noncomputable def hyperboloidDensity (κ : Type*) [Fintype κ] (Γ : ℝ) (c : ℂ) : ℝ≥0∞ :=
  if 0 < Γ + ‖c‖ ^ 2 then
    ENNReal.ofReal (2 * π ^ Fintype.card κ * (Γ + ‖c‖ ^ 2) ^ (Fintype.card κ - 1) /
      (Fintype.card κ - 1)!)
  else 0

/-- Unfolding lemma for `TauCeti.hyperboloidDensity`. -/
theorem hyperboloidDensity_def (κ : Type*) [Fintype κ] (Γ : ℝ) (c : ℂ) :
    hyperboloidDensity κ Γ c =
      if 0 < Γ + ‖c‖ ^ 2 then
        ENNReal.ofReal (2 * π ^ Fintype.card κ * (Γ + ‖c‖ ^ 2) ^ (Fintype.card κ - 1) /
          (Fintype.card κ - 1)!)
      else 0 := (rfl)

/-- On the positive branch `0 < Γ + ‖c‖²`, `hyperboloidDensity` equals the explicit radial
factor `ENNReal.ofReal (2 * π ^ #κ * (Γ + ‖c‖²) ^ (#κ - 1) / (#κ - 1)!)`. -/
theorem hyperboloidDensity_of_pos (κ : Type*) [Fintype κ] {Γ : ℝ} {c : ℂ}
    (h : 0 < Γ + ‖c‖ ^ 2) :
    hyperboloidDensity κ Γ c =
      ENNReal.ofReal (2 * π ^ Fintype.card κ * (Γ + ‖c‖ ^ 2) ^ (Fintype.card κ - 1) /
        (Fintype.card κ - 1)!) := by
  simp [hyperboloidDensity, h]

/-- `hyperboloidDensity κ` is jointly measurable in `(Γ, c)`. -/
@[fun_prop]
theorem measurable_hyperboloidDensity_uncurry (κ : Type*) [Fintype κ] :
    Measurable fun p : ℝ × ℂ ↦ hyperboloidDensity κ p.1 p.2 :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (ENNReal.measurable_ofReal.comp (by fun_prop)) measurable_const

/-- `hyperboloidDensity κ Γ` is measurable on `ℂ`. -/
@[fun_prop]
theorem measurable_hyperboloidDensity (κ : Type*) [Fintype κ] (Γ : ℝ) :
    Measurable (hyperboloidDensity κ Γ) :=
  (measurable_hyperboloidDensity_uncurry κ).comp (measurable_const.prodMk measurable_id)

/-- `hyperboloidDensity` is even in `c`. -/
@[simp]
theorem hyperboloidDensity_neg (κ : Type*) [Fintype κ] (Γ : ℝ) (c : ℂ) :
    hyperboloidDensity κ Γ (-c) = hyperboloidDensity κ Γ c := by
  simp [hyperboloidDensity]

/-- `hyperboloidDensity` vanishes when `Γ + ‖c‖² ≤ 0`. -/
theorem hyperboloidDensity_eq_zero_of_nonpos (κ : Type*) [Fintype κ] {Γ : ℝ} {c : ℂ}
    (h : Γ + ‖c‖ ^ 2 ≤ 0) : hyperboloidDensity κ Γ c = 0 := by
  simp [hyperboloidDensity, not_lt.2 h]

/-- `hyperboloidDensity κ Γ c` is nonzero if and only if `0 < Γ + ‖c‖²`. -/
theorem hyperboloidDensity_ne_zero_iff (κ : Type*) [Fintype κ] (Γ : ℝ) (c : ℂ) :
    hyperboloidDensity κ Γ c ≠ 0 ↔ 0 < Γ + ‖c‖ ^ 2 := by
  unfold hyperboloidDensity
  split_ifs with h
  · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, h, iff_true]
    positivity
  · simp [h]

/-- `hyperboloidDensity` is always finite. -/
theorem hyperboloidDensity_lt_top (κ : Type*) [Fintype κ] (Γ : ℝ) (c : ℂ) :
    hyperboloidDensity κ Γ c < ∞ := by
  unfold hyperboloidDensity
  split_ifs
  · exact ENNReal.ofReal_lt_top
  · exact ENNReal.zero_lt_top

/-- If `hyperboloidDensity κ (-1) c ≠ 0`, then `1 ≤ ‖c‖`. -/
theorem one_le_norm_of_hyperboloidDensity_neg_one_ne_zero {κ : Type*} [Fintype κ] {c : ℂ}
    (h : hyperboloidDensity κ (-1) c ≠ 0) : 1 ≤ ‖c‖ := by
  have hpos := (hyperboloidDensity_ne_zero_iff κ (-1) c).1 h
  nlinarith [norm_nonneg c]

/-- The pushforward of `hyperboloidDensity κ Γ c dc × dμ(u)` under `hyperboloidPoint ϱ k₀ Γ` on
`ℂ^{BesselIndex ϱ κ}`. Under `OpensMeasurableSpace (unitaryGroup κ ℂ)`, it is carried by the
hyperboloid `h(v, v) = Γ` (`TauCeti.ae_hyperboloidMeasure`); under `SFinite μ` as well, it
satisfies the iterated-integral formula `TauCeti.lintegral_hyperboloidMeasure`. -/
noncomputable def hyperboloidMeasure (ϱ : ℕ) (k₀ : κ) [MeasurableSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) (Γ : ℝ) : Measure (BesselIndex ϱ κ → ℂ) :=
  ((volume.prod μ).withDensity fun p : ℂ × unitaryGroup κ ℂ ↦
    hyperboloidDensity κ Γ p.1).map (hyperboloidPoint ϱ k₀ Γ)

/-- Definition of `hyperboloidMeasure` as a pushforward of a weighted product measure. -/
theorem hyperboloidMeasure_def (ϱ : ℕ) (k₀ : κ) [MeasurableSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) (Γ : ℝ) :
    hyperboloidMeasure ϱ k₀ μ Γ =
      ((volume.prod μ).withDensity fun p : ℂ × unitaryGroup κ ℂ ↦
        hyperboloidDensity κ Γ p.1).map (hyperboloidPoint ϱ k₀ Γ) := (rfl)

instance sFinite_hyperboloidMeasure (ϱ : ℕ) (k₀ : κ) [MeasurableSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) (Γ : ℝ) :
    SFinite (hyperboloidMeasure ϱ k₀ μ Γ) := by
  have := Measure.sFinite_prod_of_sFinite_left (volume : Measure ℂ) μ
  unfold hyperboloidMeasure
  infer_instance

/-- `hyperboloidMeasure ϱ k₀ μ Γ` is supported on the hyperboloid `h(v, v) = Γ`. -/
theorem ae_hyperboloidMeasure (ϱ : ℕ) (k₀ : κ) [MeasurableSpace (unitaryGroup κ ℂ)]
    [OpensMeasurableSpace (unitaryGroup κ ℂ)] (μ : Measure (unitaryGroup κ ℂ)) (Γ : ℝ) :
    ∀ᵐ v ∂hyperboloidMeasure ϱ k₀ μ Γ,
      star v ⬝ᵥ splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) *ᵥ v = (Γ : ℂ) := by
  have hs : MeasurableSet {v : BesselIndex ϱ κ → ℂ |
      star v ⬝ᵥ splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) *ᵥ v = (Γ : ℂ)} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [hyperboloidMeasure_def,
    ae_map_iff (continuous_hyperboloidPoint ϱ k₀ Γ).measurable.aemeasurable hs,
    ae_withDensity_iff (by fun_prop)]
  exact Filter.Eventually.of_forall fun ⟨c, u⟩ hp ↦
    star_hyperboloidPoint_dotProduct_splitGram_mulVec_hyperboloidPoint k₀
      (le_of_lt ((hyperboloidDensity_ne_zero_iff κ Γ c).1 hp)) u

/-- Iterated-integral formula for `hyperboloidMeasure`. -/
theorem lintegral_hyperboloidMeasure (ϱ : ℕ) (k₀ : κ) [MeasurableSpace (unitaryGroup κ ℂ)]
    [OpensMeasurableSpace (unitaryGroup κ ℂ)] (μ : Measure (unitaryGroup κ ℂ)) [SFinite μ]
    (Γ : ℝ) {g : (BesselIndex ϱ κ → ℂ) → ℝ≥0∞}
    (hg : AEMeasurable g (hyperboloidMeasure ϱ k₀ μ Γ)) :
    ∫⁻ v, g v ∂hyperboloidMeasure ϱ k₀ μ Γ =
      ∫⁻ c : ℂ, hyperboloidDensity κ Γ c *
        ∫⁻ u, g (hyperboloidPoint ϱ k₀ Γ (c, u)) ∂μ := by
  have hd : Measurable (hyperboloidDensity κ Γ) := measurable_hyperboloidDensity κ Γ
  have hpt : Measurable (hyperboloidPoint ϱ k₀ Γ) := (continuous_hyperboloidPoint ϱ k₀ Γ).measurable
  rw [hyperboloidMeasure_def, ← prod_withDensity_left hd] at hg ⊢
  have hgp : AEMeasurable (fun p ↦ g (hyperboloidPoint ϱ k₀ Γ p))
      ((volume.withDensity (hyperboloidDensity κ Γ)).prod μ) :=
    hg.comp_measurable hpt
  rw [lintegral_map' hg hpt.aemeasurable, lintegral_prod _ hgp,
    lintegral_withDensity_eq_lintegral_mul₀' hd.aemeasurable hgp.lintegral_prod_right']
  simp only [Pi.mul_apply]

/-- **Polar coordinates on a slice `X₀ × {c}` of `V_ϱ = X₀ ⊕ ℂ z`.** For any finite nonempty `κ`
(with `k₀ : κ`) and right-invariant probability measure `μ` on `U(κ)`, substituting
`r = 2 t + ‖c‖²` writes the integral over `x ∈ X₀` of `f (h(v, v), v)` (where `v = x + c z`) as an
iterated integral against `hyperboloidDensity κ (2 * t) c` and
`hyperboloidPoint ϱ k₀ (2 * t) (c, u)`. -/
theorem lintegral_slice_eq_hyperboloid (ϱ : ℕ) (k₀ : κ) [MeasurableSpace (unitaryGroup κ ℂ)]
    [OpensMeasurableSpace (unitaryGroup κ ℂ)] (μ : Measure (unitaryGroup κ ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (c : ℂ) {f : ℂ × (BesselIndex ϱ κ → ℂ) → ℝ≥0∞}
    (hf : AEMeasurable (fun x : κ → ℂ ↦
      let v : BesselIndex ϱ κ → ℂ := Sum.elim 0 (Sum.elim (Sum.elim x fun _ ↦ c) 0)
      f (star v ⬝ᵥ splitGram ϱ (middleGram 1) *ᵥ v, v)) volume) :
    (∫⁻ x : κ → ℂ,
      let v : BesselIndex ϱ κ → ℂ := Sum.elim 0 (Sum.elim (Sum.elim x fun _ ↦ c) 0)
      f (star v ⬝ᵥ splitGram ϱ (middleGram 1) *ᵥ v, v)) =
    ∫⁻ t : ℝ, hyperboloidDensity κ (2 * t) c *
      ∫⁻ u, f ((2 * t : ℝ), hyperboloidPoint ϱ k₀ (2 * t) (c, u)) ∂μ := by
  let embed (x : κ → ℂ) : BesselIndex ϱ κ → ℂ := Sum.elim 0 (Sum.elim (Sum.elim x fun _ ↦ c) 0)
  let g (x : κ → ℂ) : ℝ≥0∞ :=
    f (star (embed x) ⬝ᵥ splitGram ϱ (middleGram 1) *ᵥ embed x, embed x)
  refine (Matrix.UnitaryGroup.lintegral_eq_lintegral_Ioi_lintegral_mulVec_single μ k₀ (g := g)
    hf).trans ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  let G (r : ℝ) : ℝ≥0∞ := (Ioi (0 : ℝ)).indicator (fun r ↦
      ENNReal.ofReal (π ^ Fintype.card κ * r ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)!) *
        ∫⁻ u, f (((r - ‖c‖ ^ 2 : ℝ) : ℂ), hyperboloidPoint ϱ k₀ (r - ‖c‖ ^ 2) (c, u)) ∂μ) r
  have hcongr (r : ℝ) : (Ioi (0 : ℝ)).indicator (fun r ↦
        ENNReal.ofReal (π ^ Fintype.card κ * r ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)!) *
          ∫⁻ u, g ((u : Matrix κ κ ℂ) *ᵥ Pi.single k₀ ((√r : ℝ) : ℂ)) ∂μ) r = G r := by
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · simp only [G, indicator_of_mem hr]; congr 1; refine lintegral_congr fun u ↦ ?_
      have hpt : embed ((u : Matrix κ κ ℂ) *ᵥ Pi.single k₀ ((√r : ℝ) : ℂ)) =
          hyperboloidPoint ϱ k₀ (r - ‖c‖ ^ 2) (c, u) := by
        ext j; rcases j with _ | (i | ⟨⟩) | _ <;> simp [embed, mulVec_single, hyperboloidPoint]
      exact (congrArg (fun v ↦ f (star v ⬝ᵥ splitGram ϱ (middleGram 1) *ᵥ v, v)) hpt).trans <| by
        rw [star_hyperboloidPoint_dotProduct_splitGram_mulVec_hyperboloidPoint k₀
          (by linarith [mem_Ioi.1 hr]) u]
    · simp [G, indicator_of_notMem hr]
  have hsub : ∫⁻ r : ℝ, G r = ∫⁻ t : ℝ, (2 : ℝ≥0∞) * G (2 * t + ‖c‖ ^ 2) := by
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal |(2 : ℝ)⁻¹| = 1 := by
      simp [ENNReal.ofReal_inv_of_pos, ENNReal.mul_inv_cancel]
    rw [lintegral_const_mul' (2 : ℝ≥0∞) _ (by simp),
      Measure.lintegral_comp_mul_add volume G (two_ne_zero (α := ℝ)) (‖c‖ ^ 2),
      ← mul_assoc, h2, one_mul]
  rw [lintegral_congr hcongr, hsub]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : 0 < 2 * t + ‖c‖ ^ 2
  · simp only [G, indicator_of_mem (mem_Ioi.2 ht), add_sub_cancel_right]
    rw [← mul_assoc, hyperboloidDensity_of_pos κ ht]
    congr 1; rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · simp only [G, indicator_of_notMem (notMem_Ioi.2 (not_lt.1 ht)), mul_zero]
    rw [hyperboloidDensity_eq_zero_of_nonpos κ (not_lt.1 ht), zero_mul]

/-- Real-valued version of `hyperboloidDensity`: `1_{0 < r} (2 π^k r^{k-1} / (k - 1)!)`. -/
private noncomputable def hyperboloidDensityReal (κ : Type*) [Fintype κ] (r : ℝ) : ℝ :=
  if 0 < r then 2 * π ^ Fintype.card κ * r ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)! else 0

private theorem hyperboloidDensityReal_nonneg (κ : Type*) [Fintype κ] (r : ℝ) :
    0 ≤ hyperboloidDensityReal κ r := by unfold hyperboloidDensityReal; split_ifs <;> positivity

private theorem hyperboloidDensity_eq_ofReal (κ : Type*) [Fintype κ] (Γ : ℝ) (c : ℂ) :
    hyperboloidDensity κ Γ c = ENNReal.ofReal (hyperboloidDensityReal κ (Γ + ‖c‖ ^ 2)) := by
  unfold hyperboloidDensity hyperboloidDensityReal; split_ifs <;> simp

private theorem measurable_hyperboloidDensityReal (κ : Type*) [Fintype κ] :
    Measurable (hyperboloidDensityReal κ) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const

private theorem continuousAt_hyperboloidDensityReal (κ : Type*) [Fintype κ] {r : ℝ} (hr : r ≠ 0) :
    ContinuousAt (hyperboloidDensityReal κ) r := by
  rcases hr.lt_or_gt with hlt | hgt
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
    simp [hyperboloidDensityReal, not_lt.2 (le_of_lt hs)]
  · refine (Continuous.continuousAt (f := fun s : ℝ ↦
        2 * π ^ Fintype.card κ * s ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)!)
      (by fun_prop)).congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with s (hs : 0 < s); simp [hyperboloidDensityReal, hs]

/-- Joint measurability of `x ↦ hyperboloidDensity κ (Γ x) (c x) * ∫⁻ u, f (a x, pt) ∂μ`. -/
private theorem measurable_hyperboloid_lintegral {α : Type*} [MeasurableSpace α]
    (ϱ : ℕ) (k₀ : κ) [MeasurableSpace (unitaryGroup κ ℂ)]
    [OpensMeasurableSpace (unitaryGroup κ ℂ)] (μ : Measure (unitaryGroup κ ℂ)) [SFinite μ]
    {f : ℂ × (BesselIndex ϱ κ → ℂ) → ℝ≥0∞} (hf : Measurable f)
    {a : α → ℂ} (ha : Measurable a) {Γ : α → ℝ} (hΓ : Measurable Γ) {c : α → ℂ}
    (hc : Measurable c) :
    Measurable fun x ↦ hyperboloidDensity κ (Γ x) (c x) *
      ∫⁻ u, f (a x, hyperboloidPoint ϱ k₀ (Γ x) (c x, u)) ∂μ :=
  ((measurable_hyperboloidDensity_uncurry κ).comp (hΓ.prodMk hc)).mul <|
    Measurable.lintegral_prod_right' (f := fun q : α × unitaryGroup κ ℂ ↦
      f (a q.1, hyperboloidPoint ϱ k₀ (Γ q.1) (c q.1, q.2))) <|
      hf.comp ((ha.comp measurable_fst).prodMk <|
        (continuous_hyperboloidPoint_uncurry ϱ k₀).measurable.comp <|
          (hΓ.comp measurable_fst).prodMk ((hc.comp measurable_fst).prodMk measurable_snd))

private def hyperboloidCol (k₀ : κ) (u : unitaryGroup κ ℂ) : κ → ℂ :=
  fun i ↦ (u : Matrix κ κ ℂ) i k₀

private noncomputable def hyperboloidPointOfCol (ϱ : ℕ) (Γ : ℝ) (p : ℂ × (κ → ℂ)) :
    BesselIndex ϱ κ → ℂ :=
  Sum.elim 0 (Sum.elim (Sum.elim
    (fun i ↦ ((√(Γ + ‖p.1‖ ^ 2) : ℝ) : ℂ) * p.2 i) (fun _ ↦ p.1)) 0)

omit [Fintype κ] [DecidableEq κ] in
private theorem continuous_hyperboloidPointOfCol_uncurry (ϱ : ℕ) :
    Continuous fun q : ℝ × ℂ × (κ → ℂ) ↦ hyperboloidPointOfCol ϱ q.1 q.2 := by
  refine continuous_pi fun j ↦ ?_
  rcases j with _ | (i | ⟨⟩) | _ <;> simp only [hyperboloidPointOfCol, Sum.elim_inl, Sum.elim_inr]
  · exact continuous_const
  · fun_prop
  · exact continuous_fst.comp continuous_snd
  · exact continuous_const

private theorem exists_radius_hyperboloidPoint_eq_zero (ϱ : ℕ) (k₀ : κ)
    (f : C_c(BesselIndex ϱ κ → ℂ, ℝ≥0)) :
    ∃ R : ℝ, ∀ (Γ : ℝ) (c : ℂ) (u : unitaryGroup κ ℂ),
      R < ‖c‖ → (f (hyperboloidPoint ϱ k₀ Γ (c, u)) : ℝ) = 0 := by
  obtain ⟨R, hR⟩ := (f.hasCompactSupport.isCompact.image
    (continuous_apply (BesselIndex.z ϱ κ))).isBounded.subset_closedBall (0 : ℂ)
  refine ⟨R, fun Γ c u hc ↦ congrArg NNReal.toReal <|
    image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_⟩
  have hc' := hR ⟨hyperboloidPoint ϱ k₀ Γ (c, u), hmem, hyperboloidPoint_z ϱ k₀ Γ (c, u)⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hc'; linarith

private theorem continuous_integral_hyperboloidPoint (ϱ : ℕ) (k₀ : κ)
    [MeasurableSpace (unitaryGroup κ ℂ)] (μ : Measure (unitaryGroup κ ℂ)) [IsFiniteMeasure μ]
    (hcol : AEMeasurable (hyperboloidCol k₀) μ) (f : C_c(BesselIndex ϱ κ → ℂ, ℝ≥0)) :
    Continuous fun p : ℝ × ℂ ↦ ∫ u, (f (hyperboloidPoint ϱ k₀ p.1 (p.2, u)) : ℝ) ∂μ := by
  have hfr : Continuous fun v ↦ (f v : ℝ) := NNReal.continuous_coe.comp f.continuous
  exact continuous_of_dominated (bound := fun _ ↦ ‖f.toReal.toBoundedContinuousFunction‖)
    (fun p ↦ (Continuous.measurable (hfr.comp ((continuous_hyperboloidPointOfCol_uncurry ϱ).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))) |>.comp_aemeasurable
      hcol).aestronglyMeasurable)
    (fun p ↦ ae_of_all _ fun u ↦ by
      simpa using f.toReal.toBoundedContinuousFunction.norm_coe_le_norm
        (hyperboloidPoint ϱ k₀ p.1 (p.2, u)))
    (integrable_const _) (ae_of_all _ fun u ↦
      hfr.comp ((continuous_hyperboloidPoint_uncurry ϱ k₀).comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))))

private theorem norm_hyperboloid_integrand_le (ϱ : ℕ) (k₀ : κ)
    [MeasurableSpace (unitaryGroup κ ℂ)] (μ : Measure (unitaryGroup κ ℂ)) [IsFiniteMeasure μ]
    (f : C_c(BesselIndex ϱ κ → ℂ, ℝ≥0)) {R : ℝ}
    (hR : ∀ (Γ : ℝ) (c : ℂ) (u : unitaryGroup κ ℂ),
      R < ‖c‖ → (f (hyperboloidPoint ϱ k₀ Γ (c, u)) : ℝ) = 0)
    {Γ₀ Γ : ℝ} (hΓ : Γ ∈ Metric.closedBall Γ₀ 1) (c : ℂ) :
    ‖hyperboloidDensityReal κ (Γ + ‖c‖ ^ 2) *
        ∫ u, (f (hyperboloidPoint ϱ k₀ Γ (c, u)) : ℝ) ∂μ‖ ≤
      (Metric.closedBall (0 : ℂ) R).indicator (fun _ ↦
        (2 * π ^ Fintype.card κ * (|Γ₀| + 1 + R ^ 2) ^ (Fintype.card κ - 1) /
          (Fintype.card κ - 1)!) * (‖f.toReal.toBoundedContinuousFunction‖ * μ.real univ)) c := by
  by_cases hc : c ∈ Metric.closedBall (0 : ℂ) R
  · rw [Set.indicator_of_mem hc, norm_mul, Real.norm_of_nonneg (hyperboloidDensityReal_nonneg _ _)]
    have hΓle : Γ ≤ |Γ₀| + 1 := by
      linarith [le_abs_self Γ₀, (abs_le.1 (mem_closedBall_iff_norm.1 hΓ)).2]
    have hcle : ‖c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hc
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · unfold hyperboloidDensityReal; split_ifs with h
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ h.le (by nlinarith [norm_nonneg c]) _) (by positivity)) (by positivity)
      · positivity
    · simpa [Measure.real] using norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun u ↦ (f (hyperboloidPoint ϱ k₀ Γ (c, u)) : ℝ))
        (C := ‖f.toReal.toBoundedContinuousFunction‖)
        (ae_of_all _ fun u ↦ by
          simpa using f.toReal.toBoundedContinuousFunction.norm_coe_le_norm
            (hyperboloidPoint ϱ k₀ Γ (c, u)))
  · rw [Set.indicator_of_notMem hc]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hc; simp [hR Γ c _ hc]

private theorem lintegral_hyperboloidMeasure_eq_ofReal (ϱ : ℕ) (k₀ : κ)
    [MeasurableSpace (unitaryGroup κ ℂ)] (μ : Measure (unitaryGroup κ ℂ)) [IsFiniteMeasure μ]
    (hcol : AEMeasurable (hyperboloidCol k₀) μ) (f : C_c(BesselIndex ϱ κ → ℂ, ℝ≥0)) (Γ : ℝ) :
    ∫⁻ v, (f v : ℝ≥0∞) ∂hyperboloidMeasure ϱ k₀ μ Γ =
      ENNReal.ofReal (∫ c : ℂ, hyperboloidDensityReal κ (Γ + ‖c‖ ^ 2) *
        ∫ u, (f (hyperboloidPoint ϱ k₀ Γ (c, u)) : ℝ) ∂μ) := by
  obtain ⟨R, hR⟩ := exists_radius_hyperboloidPoint_eq_zero ϱ k₀ f
  have hint : Integrable fun c : ℂ ↦ hyperboloidDensityReal κ (Γ + ‖c‖ ^ 2) *
      ∫ u, (f (hyperboloidPoint ϱ k₀ Γ (c, u)) : ℝ) ∂μ :=
    ((integrable_indicator_iff (s := Metric.closedBall (0 : ℂ) R) measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)).mono'
      (((measurable_hyperboloidDensityReal κ).comp (by fun_prop)).mul
        ((continuous_integral_hyperboloidPoint ϱ k₀ μ hcol f).comp
          (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
      (ae_of_all _ <| norm_hyperboloid_integrand_le ϱ k₀ μ f hR
        (Metric.mem_closedBall_self zero_le_one))
  have hpt : AEMeasurable (hyperboloidPoint ϱ k₀ Γ)
      ((volume.withDensity (hyperboloidDensity κ Γ)).prod μ) :=
    (((continuous_hyperboloidPointOfCol_uncurry ϱ).comp
      (continuous_const.prodMk continuous_id)).measurable.comp_aemeasurable
      (aemeasurable_id.prodMap hcol)).congr (ae_of_all _ fun _ ↦ rfl)
  have hfg_ae : AEMeasurable (fun p : ℂ × unitaryGroup κ ℂ ↦ (f (hyperboloidPoint ϱ k₀ Γ p) : ℝ≥0∞))
      ((volume.withDensity (hyperboloidDensity κ Γ)).prod μ) :=
    (ENNReal.continuous_coe.comp f.continuous).measurable.comp_aemeasurable hpt
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦
      mul_nonneg (hyperboloidDensityReal_nonneg _ _) (integral_nonneg fun _ ↦ NNReal.coe_nonneg _)),
    hyperboloidMeasure_def, ← prod_withDensity_left (measurable_hyperboloidDensity κ Γ),
    lintegral_map' (f := fun v ↦ (f v : ℝ≥0∞))
      (ENNReal.continuous_coe.comp f.continuous).aemeasurable hpt,
    lintegral_prod _ hfg_ae,
    lintegral_withDensity_eq_lintegral_mul₀' (measurable_hyperboloidDensity κ Γ).aemeasurable
      hfg_ae.lintegral_prod_right']
  refine lintegral_congr fun c ↦ ?_
  have hint_u : Integrable (fun u ↦ (f (hyperboloidPoint ϱ k₀ Γ (c, u)) : ℝ)) μ :=
    (integrable_const ‖f.toReal.toBoundedContinuousFunction‖).mono'
      (Continuous.measurable ((NNReal.continuous_coe.comp f.continuous).comp
        ((continuous_hyperboloidPointOfCol_uncurry ϱ).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))) |>.comp_aemeasurable
        hcol).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        simpa using f.toReal.toBoundedContinuousFunction.norm_coe_le_norm
          (hyperboloidPoint ϱ k₀ Γ (c, u)))
  rw [Pi.mul_apply, ENNReal.ofReal_mul (hyperboloidDensityReal_nonneg _ _),
    ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _),
    hyperboloidDensity_eq_ofReal κ Γ c]
  simp only [ENNReal.ofReal_coe_nnreal]

private theorem hyperboloidMeasure_eq_dirac_of_not_aemeasurable_col (ϱ : ℕ) (k₀ : κ)
    [MeasurableSpace (unitaryGroup κ ℂ)] (μ : Measure (unitaryGroup κ ℂ)) [SFinite μ]
    (hcol : ¬ AEMeasurable (hyperboloidCol k₀) μ) (Γ : ℝ) :
    hyperboloidMeasure ϱ k₀ μ Γ = Measure.dirac Classical.ofNonempty := by
  have hμ0 : μ ≠ 0 := fun h0 ↦ hcol (h0 ▸ aemeasurable_zero_measure)
  rw [hyperboloidMeasure_def, ← prod_withDensity_left (measurable_hyperboloidDensity κ Γ)]
  let ν : Measure ℂ := volume.withDensity (hyperboloidDensity κ Γ)
  have hU_open : IsOpen {c : ℂ | 0 < Γ + ‖c‖ ^ 2} := isOpen_lt continuous_const (by fun_prop)
  have hU_ne : Set.Nonempty {c : ℂ | 0 < Γ + ‖c‖ ^ 2} :=
    ⟨((√(max (-Γ) 0) + 1 : ℝ) : ℂ), by
      simp only [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < √(max (-Γ) 0) + 1)]
      nlinarith [Real.sq_sqrt (le_max_right (-Γ) 0), le_max_left (-Γ) 0,
        Real.sqrt_nonneg (max (-Γ) 0)]⟩
  have hνU : ν {c : ℂ | 0 < Γ + ‖c‖ ^ 2} ≠ 0 := by
    dsimp only [ν]
    rw [ne_eq, withDensity_apply_eq_zero (measurable_hyperboloidDensity κ Γ)]
    simpa [hyperboloidDensity_ne_zero_iff] using hU_open.measure_ne_zero volume hU_ne
  have hνμ : ν.prod μ ≠ 0 := fun h0 ↦ by
    have h1 : (ν.prod μ) ({c : ℂ | 0 < Γ + ‖c‖ ^ 2} ×ˢ univ) = 0 := by simp [h0]
    rw [Measure.prod_prod] at h1
    exact (mul_ne_zero hνU (Measure.measure_univ_ne_zero.2 hμ0)) h1
  have hnot : ¬ AEMeasurable (hyperboloidPoint ϱ k₀ Γ) (ν.prod μ) := fun hpt ↦ by
    have hsec := hpt.prodMk_left
    have hex : ∃ c ∈ {c : ℂ | 0 < Γ + ‖c‖ ^ 2},
        AEMeasurable (fun u ↦ hyperboloidPoint ϱ k₀ Γ (c, u)) μ := by
      by_contra hall; push Not at hall
      exact hνU (measure_mono_null (fun c hc ↦ hall c hc) (ae_iff.1 hsec))
    obtain ⟨c, hc, hcu⟩ := hex
    have hsqrt : ((√(Γ + ‖c‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hc).ne'
    have hrecover : hyperboloidCol k₀ = fun u i ↦
        ((√(Γ + ‖c‖ ^ 2) : ℝ) : ℂ)⁻¹ *
          hyperboloidPoint ϱ k₀ Γ (c, u) (.inr (.inl (.inl i))) := by
      ext u i; simp [hyperboloidCol, hyperboloidPoint_inr_inl_inl, inv_mul_cancel_left₀ hsqrt]
    exact hcol (hrecover ▸ (continuous_pi fun i ↦
      continuous_const.mul (continuous_apply _)).measurable.comp_aemeasurable hcu)
  exact Measure.map_of_not_aemeasurable_of_ne_zero hnot hνμ

/-- For a finite measure `μ` on `U(κ)`, the lower integral of a compactly supported nonnegative
continuous function against `hyperboloidMeasure ϱ k₀ μ Γ` is continuous in `Γ`. -/
theorem continuous_lintegral_hyperboloidMeasure (ϱ : ℕ) (k₀ : κ)
    [MeasurableSpace (unitaryGroup κ ℂ)] (μ : Measure (unitaryGroup κ ℂ)) [IsFiniteMeasure μ]
    (f : C_c(BesselIndex ϱ κ → ℂ, ℝ≥0)) :
    Continuous fun Γ : ℝ ↦ ∫⁻ v, (f v : ℝ≥0∞) ∂hyperboloidMeasure ϱ k₀ μ Γ := by
  by_cases hcol : AEMeasurable (hyperboloidCol k₀) μ
  · simp_rw [lintegral_hyperboloidMeasure_eq_ofReal ϱ k₀ μ hcol f]
    obtain ⟨R, hR⟩ := exists_radius_hyperboloidPoint_eq_zero ϱ k₀ f
    refine ENNReal.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun Γ₀ ↦ ?_)
    refine continuousAt_of_dominated
      (bound := (Metric.closedBall (0 : ℂ) R).indicator fun _ ↦
        (2 * π ^ Fintype.card κ * (|Γ₀| + 1 + R ^ 2) ^ (Fintype.card κ - 1) /
          (Fintype.card κ - 1)!) * (‖f.toReal.toBoundedContinuousFunction‖ * μ.real univ))
      (Filter.Eventually.of_forall fun Γ ↦
        (((measurable_hyperboloidDensityReal κ).comp (by fun_prop)).mul
          ((continuous_integral_hyperboloidPoint ϱ k₀ μ hcol f).comp
            (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable)
      (by filter_upwards [Metric.closedBall_mem_nhds Γ₀ zero_lt_one] with Γ hΓ
          exact ae_of_all _ (norm_hyperboloid_integrand_le ϱ k₀ μ f hR hΓ))
      ((integrable_indicator_iff (s := Metric.closedBall (0 : ℂ) R) measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (Measure.addHaar_sphere (volume : Measure ℂ) (0 : ℂ) (√(-Γ₀)))] with c hc
    have hne : Γ₀ + ‖c‖ ^ 2 ≠ 0 := fun h0 ↦ hc <| by
      rw [Metric.mem_sphere, dist_zero_right, ← Real.sqrt_sq (norm_nonneg c)]
      exact congrArg Real.sqrt (by linarith)
    exact ((continuousAt_hyperboloidDensityReal κ hne).comp (f := fun Γ ↦ Γ + ‖c‖ ^ 2)
      (continuous_id.add continuous_const).continuousAt).mul
      ((continuous_integral_hyperboloidPoint ϱ k₀ μ hcol f).comp
        (continuous_id.prodMk continuous_const)).continuousAt
  · simp_rw [hyperboloidMeasure_eq_dirac_of_not_aemeasurable_col ϱ k₀ μ hcol]
    exact continuous_const

/-- **Hyperboloid disintegration of Lebesgue measure on `V_ϱ = X₀ ⊕ ℂ z`.** For any finite nonempty
`κ` (with `k₀ : κ`) and right-invariant probability measure `μ` on `U(κ)`, the family
`β ↦ hyperboloidMeasure ϱ k₀ μ (2 * (β : ℂ).im)` disintegrates Lebesgue measure on `V_ϱ`
(extended by zero to `ℂ^{BesselIndex ϱ κ}`) along `splitGram ϱ (middleGram 1)`. -/
theorem isDisintegration_hyperboloidMeasure (ϱ : ℕ) (k₀ : κ) [MeasurableSpace (unitaryGroup κ ℂ)]
    [OpensMeasurableSpace (unitaryGroup κ ℂ)] (μ : Measure (unitaryGroup κ ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] :
    HermitianPlace.complex.IsDisintegration (splitGram ϱ (middleGram (κ := κ) 1))
      ((volume : Measure (κ ⊕ Unit → ℂ)).map fun w ↦ Sum.elim 0 (Sum.elim w 0))
      fun β ↦ hyperboloidMeasure ϱ k₀ μ (2 * (β : ℂ).im) := by
  have hcol : AEMeasurable (hyperboloidCol k₀) μ :=
    (continuous_pi fun i ↦ continuous_subtypeVal.matrix_elem i k₀).measurable.aemeasurable
  refine ⟨fun f β ↦
      (lintegral_hyperboloidMeasure_eq_ofReal ϱ k₀ μ hcol f _).trans_lt ENNReal.ofReal_lt_top,
    fun f ↦ (continuous_lintegral_hyperboloidMeasure ϱ k₀ μ f).comp
      (continuous_const.mul (Complex.continuous_im.comp continuous_subtypeVal)), fun f hf ↦ ?_⟩
  have hmap : Measurable fun w : κ ⊕ Unit → ℂ ↦ (Sum.elim 0 (Sum.elim w 0) : BesselIndex ϱ κ → ℂ) :=
    measurable_pi_iff.2 fun j ↦ by
      rcases j with _ | j | _ <;> first | exact measurable_const | exact measurable_pi_apply j
  have hform : Measurable fun v : BesselIndex ϱ κ → ℂ ↦ star v ⬝ᵥ splitGram ϱ (middleGram 1) *ᵥ v :=
    (continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id)).measurable
  have hslice (c : ℂ) : Measurable fun x : κ → ℂ ↦ (Sum.elim x fun _ ↦ c : κ ⊕ Unit → ℂ) :=
    measurable_pi_iff.2 fun j ↦ by
      rcases j with i | _ <;> first | exact measurable_pi_apply i | exact measurable_const
  let G (w : κ ⊕ Unit → ℂ) : ℝ≥0∞ :=
    f (star (Sum.elim 0 (Sum.elim w 0)) ⬝ᵥ splitGram ϱ (middleGram 1) *ᵥ Sum.elim 0 (Sum.elim w 0),
      Sum.elim 0 (Sum.elim w 0))
  have hG : Measurable G := hf.comp ((hform.prodMk measurable_id).comp hmap)
  rw [lintegral_map (f := fun v ↦ f (star v ⬝ᵥ splitGram ϱ (middleGram 1) *ᵥ v, v))
    (hf.comp (hform.prodMk measurable_id)) hmap,
    ← (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : κ ⊕ Unit ↦ ℂ)).lintegral_comp_emb
      (MeasurableEquiv.sumPiEquivProdPi _).symm.measurableEmbedding,
    Measure.volume_eq_prod,
    lintegral_prod_symm (f := fun a ↦ G ((MeasurableEquiv.sumPiEquivProdPi _).symm a))
      (hG.comp (MeasurableEquiv.sumPiEquivProdPi _).symm.measurable).aemeasurable,
    ← (volume_preserving_funUnique Unit ℂ).symm.lintegral_comp_emb
      (MeasurableEquiv.funUnique Unit ℂ).symm.measurableEmbedding]
  have hsum (c : ℂ) (x : κ → ℂ) :
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ Unit ↦ ℂ)).symm
        (x, (MeasurableEquiv.funUnique Unit ℂ).symm c) = Sum.elim x fun _ ↦ c := by
    ext (i | ⟨⟩) <;> rfl
  simp_rw [hsum, G, lintegral_slice_eq_hyperboloid ϱ k₀ μ _
    (hf.comp ((hform.prodMk measurable_id).comp (hmap.comp (hslice _)))).aemeasurable]
  have him_emb : MeasurableEmbedding (HermitianPlace.imaginaryAxisEquiv : ℝ → skewAdjoint ℂ) :=
    HermitianPlace.imaginaryAxisEquiv.toHomeomorph.measurableEmbedding
  rw [lintegral_lintegral_swap (measurable_hyperboloid_lintegral ϱ k₀ μ hf
    (Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_snd))
    (measurable_const.mul measurable_snd) measurable_fst).aemeasurable,
    HermitianPlace.complex_ν, him_emb.lintegral_map]
  refine lintegral_congr fun t ↦ ?_
  have hδ : (↑HermitianPlace.complex.δ⁻¹ : ℂ) * (HermitianPlace.imaginaryAxisEquiv t : ℂ) =
      ((2 * t : ℝ) : ℂ) := by
    rw [Units.val_inv_eq_inv_val, HermitianPlace.coe_complex_δ,
      HermitianPlace.coe_imaginaryAxisEquiv]; field_simp; push_cast; ring
  rw [hδ, lintegral_hyperboloidMeasure ϱ k₀ μ (2 * (HermitianPlace.imaginaryAxisEquiv t : ℂ).im)
    (g := fun v ↦ f (((2 * t : ℝ) : ℂ), v))
    (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  simp [HermitianPlace.coe_imaginaryAxisEquiv]

/-- The **chart density `d_l(c)`** of floor `l`: `|c|^{2(k-1)+4(ϱ-l)}` for `l < ϱ`, and
`hyperboloidDensity κ (-1) c` for `l ≥ ϱ`, where `k = Fintype.card κ`. -/
noncomputable def floorChartDensity (ϱ : ℕ) (κ : Type*) [Fintype κ] (l : ℕ) (c : ℂ) : ℝ≥0∞ :=
  if l < ϱ then
    ‖c‖ₑ ^ (2 * (Fintype.card κ - 1) + 4 * (ϱ - l))
  else
    hyperboloidDensity κ (-1) c

/-- Below the top floor (`l < ϱ`), `floorChartDensity` is `|c|^{2(k-1)+4(ϱ-l)}`. -/
theorem floorChartDensity_of_lt (ϱ : ℕ) (κ : Type*) [Fintype κ] {l : ℕ} (hl : l < ϱ) (c : ℂ) :
    floorChartDensity ϱ κ l c = ‖c‖ₑ ^ (2 * (Fintype.card κ - 1) + 4 * (ϱ - l)) := by
  simp [floorChartDensity, hl]

/-- On and above the top floor (`ϱ ≤ l`), `floorChartDensity` is `hyperboloidDensity κ (-1)`. -/
theorem floorChartDensity_of_ge (ϱ : ℕ) (κ : Type*) [Fintype κ] {l : ℕ} (hl : ϱ ≤ l) (c : ℂ) :
    floorChartDensity ϱ κ l c = hyperboloidDensity κ (-1) c := by
  simp [floorChartDensity, not_lt.2 hl]

/-- `floorChartDensity` is always finite. -/
theorem floorChartDensity_lt_top (ϱ : ℕ) (κ : Type*) [Fintype κ] (l : ℕ) (c : ℂ) :
    floorChartDensity ϱ κ l c < ∞ := by
  unfold floorChartDensity
  split_ifs
  · exact ENNReal.pow_lt_top eNorm_lt_top
  · exact hyperboloidDensity_lt_top κ (-1) c

/-- `floorChartDensity ϱ κ l` is measurable on `ℂ`. -/
@[fun_prop]
theorem measurable_floorChartDensity (ϱ : ℕ) (κ : Type*) [Fintype κ] (l : ℕ) :
    Measurable (floorChartDensity ϱ κ l) := by
  unfold floorChartDensity
  split_ifs <;> fun_prop

/-- The floor chart `c ↦ floorChart ϱ k₀ l c` is measurable. -/
@[fun_prop]
theorem measurable_floorChart (ϱ : ℕ) (k₀ : κ) (l : ℕ)
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))] :
    Measurable (floorChart ϱ k₀ l) :=
  measurable_of_continuousOn_compl_singleton 0 (continuousOn_floorChart ϱ k₀ l)

/-- The **chart law `L_l`** on `G₁`: the image of `floorChartDensity ϱ κ l c dc` under
`c ↦ (floorChart ϱ k₀ l c)⁻¹`. -/
noncomputable def floorChartLaw (ϱ : ℕ) (k₀ : κ) (l : ℕ)
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))] :
    Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
  (volume.withDensity (floorChartDensity ϱ κ l)).map fun c ↦ (floorChart ϱ k₀ l c)⁻¹

/-- Definition of `floorChartLaw` as a pushforward of the weighted Lebesgue measure on `ℂ`. -/
theorem floorChartLaw_def (ϱ : ℕ) (k₀ : κ) (l : ℕ)
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))] :
    floorChartLaw ϱ k₀ l =
      (volume.withDensity (floorChartDensity ϱ κ l)).map fun c ↦ (floorChart ϱ k₀ l c)⁻¹ :=
  (rfl)

instance sFinite_floorChartLaw (ϱ : ℕ) (k₀ : κ) (l : ℕ)
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))] :
    SFinite (floorChartLaw ϱ k₀ l) := by
  unfold floorChartLaw
  infer_instance

/-- Integral formula for `floorChartLaw` (for any nonnegative function `g`, without measurability
assumptions). -/
theorem lintegral_floorChartLaw (ϱ : ℕ) (k₀ : κ) (l : ℕ)
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    (g : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) → ℝ≥0∞) :
    ∫⁻ σ, g σ ∂floorChartLaw ϱ k₀ l =
      ∫⁻ c : ℂ, floorChartDensity ϱ κ l c * g (floorChart ϱ k₀ l c)⁻¹ := by
  have hfin : ∀ᵐ c : ℂ, floorChartDensity ϱ κ l c < ∞ :=
    ae_of_all _ (floorChartDensity_lt_top ϱ κ l)
  -- `BorelSpace.countablyGenerated` and `countablySeparated_of_separatesPoints` are not global
  -- typeclass instances in Mathlib, so we assemble `CountablySeparated` explicitly from
  -- `SecondCountableTopology` and `T0Space` on `unitaryGroupOf`.
  have : MeasurableSpace.CountablySeparated
      (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
    @MeasurableSpace.countablySeparated_of_separatesPoints _ _
      BorelSpace.countablyGenerated separatesPointsOfOpensMeasurableSpaceOfT0Space
  rcases lt_trichotomy ϱ l with hgt | rfl | hlt
  · have hconst : (fun c : ℂ ↦ (floorChart ϱ k₀ l c)⁻¹) = fun _ ↦ 1 :=
      funext fun c ↦ by simp [floorChart_of_gt k₀ c hgt]
    rw [floorChartLaw_def, hconst]
    simp [lintegral_mul_const _ (measurable_floorChartDensity ϱ κ l), floorChart_of_gt k₀ _ hgt]
  · have hs : IsClosed {c : ℂ | 1 ≤ ‖c‖} := isClosed_le continuous_const continuous_norm
    have := hs.polishSpace
    exact lintegral_map_withDensity_of_injOn (s := {c : ℂ | 1 ≤ ‖c‖})
      (measurable_floorChartDensity ϱ κ ϱ).aemeasurable hfin
      (ae_of_all _ fun c hc ↦ one_le_norm_of_hyperboloidDensity_neg_one_ne_zero
        (by rwa [floorChartDensity_of_ge ϱ κ le_rfl] at hc))
      ((measurable_inv.comp (measurable_floorChart ϱ k₀ ϱ)).comp measurable_subtypeVal)
      (inv_injective.injOn.comp (injOn_floorChart_top ϱ k₀) (Set.mapsTo_univ _ _)) g
  · have hemb : MeasurableEmbedding fun c ↦ (floorChart ϱ k₀ l c)⁻¹ :=
      (measurable_inv.comp (measurable_floorChart ϱ k₀ l)).measurableEmbedding
        (inv_injective.comp (injective_floorChart_of_lt ϱ k₀ hlt))
    rw [floorChartLaw_def, hemb.lintegral_map,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_floorChartDensity ϱ κ l)
        hfin]
    simp only [Pi.mul_apply]

/-- On `1 ≤ ‖-c‖`, `(w_ϱ(-c)⁻¹ ι(h⁻¹))⁻¹ z` equals `hyperboloidPoint ϱ k₀ (-1) (c, h)`. -/
private theorem floorChart_top_inv_mul_splitInclusion_inv_mulVec_z (ϱ : ℕ) (k₀ : κ) {c : ℂ}
    (hc : 1 ≤ ‖-c‖) (h : unitaryGroup κ ℂ) :
    (((((floorChart ϱ k₀ ϱ (-c))⁻¹ * splitInclusion ϱ 1 h⁻¹)⁻¹ :
        unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :
      GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *ᵥ
        Pi.single (BesselIndex.z ϱ κ) 1 =
      hyperboloidPoint ϱ k₀ (-1) (c, h) := by
  rw [floorChart_top_of_one_le k₀ hc]
  simp only [_root_.mul_inv_rev, inv_inv, map_inv, Subgroup.coe_mul, Units.val_mul,
    ← mulVec_mulVec, splitBoost_mulVec_single_z, mulVec_sub]
  rw [Matrix.mulVec_single, Matrix.mulVec_single]
  ext j
  rcases j with _ | (i | ⟨⟩) | _ <;>
    simp [coe_splitInclusion, hyperboloidPoint, neg_add_eq_sub]

/-- **Top-floor chart law on the hyperboloid `h(v, v) = -1`.** For any s-finite
inversion-invariant measure `μ` on `U(κ)`, pushing
`floorChartLaw ϱ k₀ ϱ ∗ₘ (splitInclusion ϱ 1)_* μ` forward by `σ ↦ σ⁻¹ z` gives
`hyperboloidMeasure ϱ k₀ μ (-1)`. -/
theorem map_inv_mulVec_single_z_floorChartLaw_top_mconv (ϱ : ℕ) (k₀ : κ)
    [MeasurableSpace (unitaryGroup κ ℂ)] [OpensMeasurableSpace (unitaryGroup κ ℂ)]
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    (μ : Measure (unitaryGroup κ ℂ)) [SFinite μ] [μ.IsInvInvariant] :
    (floorChartLaw ϱ k₀ ϱ ∗ₘ μ.map (splitInclusion ϱ 1)).map
        (fun σ ↦ (((σ⁻¹ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :
          GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *ᵥ
            Pi.single (BesselIndex.z ϱ κ) 1) =
      hyperboloidMeasure ϱ k₀ μ (-1) := by
  let orbit : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) →
      (BesselIndex ϱ κ → ℂ) :=
    fun σ ↦ (((σ⁻¹ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :
      GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *ᵥ
        Pi.single (BesselIndex.z ϱ κ) 1
  have horbit_meas : Measurable orbit :=
    Matrix.unitaryGroupOf.measurable_mulVec_uncurry.comp (measurable_inv.prodMk measurable_const)
  have hinc_meas : Measurable (splitInclusion (κ := κ) ϱ (1 : ℂ)) :=
    (continuous_splitInclusion ϱ (1 : ℂ)).measurable
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf horbit_meas,
    Measure.lintegral_mconv (f := fun σ ↦ f (orbit σ)) (hf.comp horbit_meas),
    lintegral_hyperboloidMeasure ϱ k₀ μ (-1) hf.aemeasurable,
    lintegral_floorChartLaw ϱ k₀ ϱ, ← lintegral_neg_eq_self]
  refine lintegral_congr fun c ↦ ?_
  rw [lintegral_map (f := fun y ↦ f (orbit ((floorChart ϱ k₀ ϱ (-c))⁻¹ * y)))
    ((hf.comp horbit_meas).comp (measurable_const_mul _)) hinc_meas,
    ← MeasureTheory.lintegral_inv_eq_self_of_aemeasurable
      (f := fun h ↦ f (orbit ((floorChart ϱ k₀ ϱ (-c))⁻¹ * splitInclusion ϱ 1 h)))
      (((hf.comp horbit_meas).comp (measurable_const_mul _)).comp hinc_meas).aemeasurable,
    floorChartDensity_of_ge ϱ κ le_rfl (-c), hyperboloidDensity_neg]
  by_cases hc : hyperboloidDensity κ (-1) c = 0
  · simp [hc]
  · have hc_neg : 1 ≤ ‖-c‖ :=
      one_le_norm_of_hyperboloidDensity_neg_one_ne_zero (κ := κ) (by rwa [hyperboloidDensity_neg])
    simp_rw [orbit, floorChart_top_inv_mul_splitInclusion_inv_mulVec_z ϱ k₀ hc_neg]

end TauCeti
