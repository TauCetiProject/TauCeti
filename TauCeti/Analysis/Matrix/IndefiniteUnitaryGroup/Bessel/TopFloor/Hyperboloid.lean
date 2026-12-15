/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.TopFloor.Cartan
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.MeasurePreserving
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# The hyperboloid measure and top-floor chart law over `ℂ`

For the split unitary group `G₁` of `ϱ` hyperbolic planes plus `V_ϱ = X₀ ⊕ ℂ z` (`X₀ = ℂ^κ`,
`h(z, z) = -1`), this file defines the polar-coordinate measures on the hyperboloids `h(v, v) = Γ`
in `V_ϱ` and relates the top-floor chart law of `TauCeti.floorChart` to the hyperboloid
`h(v, v) = -1`.

Given `k₀ ∈ κ`, a measure `μ` on `U(κ)`, and `Γ : ℝ`, `TauCeti.hyperboloidPoint ϱ k₀ Γ` sends
`(c, u)` to `√(Γ + |c|²) (u x_{k₀}) + c z` (zero off `V_ϱ`), and pushing forward
`1_{0 < Γ + |c|²} (2 π^k (Γ + |c|²)^{k-1} / (k - 1)!) dc × dμ(u)` gives
`TauCeti.hyperboloidMeasure ϱ k₀ μ Γ`. For each floor `l`, `TauCeti.floorChartLaw ϱ k₀ l` is the
image of `TauCeti.floorChartDensity ϱ κ l c dc` under `c ↦ (floorChart ϱ k₀ l c)⁻¹`. On the top
floor `l = ϱ`, for any s-finite inversion-invariant measure `μ` on `U(κ)`, the orbit map
`σ ↦ σ⁻¹ z` carries `floorChartLaw ϱ k₀ ϱ ∗ₘ (splitInclusion ϱ 1)_* μ` to
`hyperboloidMeasure ϱ k₀ μ (-1)` (`TauCeti.map_inv_mulVec_single_z_floorChartLaw_top`).

## Main definitions and results

* `TauCeti.hyperboloidPoint`, `TauCeti.hyperboloidMeasure`,
  `TauCeti.star_dotProduct_hyperboloidPoint`, `TauCeti.lintegral_hyperboloidMeasure`:
  polar-coordinate parametrization and measure on the hyperboloid `h(v, v) = Γ`.
* `TauCeti.floorChartDensity`, `TauCeti.floorChartLaw`, `TauCeti.measurable_floorChart`:
  floor chart densities and laws `L_l` on `G₁`.
* `TauCeti.map_inv_mulVec_single_z_floorChartLaw_top`: orbit law of
  `L_ϱ ∗ₘ (splitInclusion ϱ 1)_* μ`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/DiscreteSeries/Bruhat/ComplexPlace.lean` (`New.Floors.cellDensity`, `New.Floors.cellLaw`,
`New.Floors.hyperboloidPoint`, `New.Floors.hyperboloidMeasure`,
`New.Floors.star_dotProduct_hyperboloidPoint`, `New.Floors.lintegral_hyperboloidMeasure`,
`New.Floors.map_orbitPoint_cellLaw_top`), generalized from Haar measure and `1 < #κ` to any
s-finite inversion-invariant measure `μ` on `U(κ)` and all finite `κ`.
-/

public section

open Matrix MeasureTheory Set Topology
open scoped ENNReal NNReal Nat Real MeasureTheory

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
      ((continuous_apply k₀).comp ((continuous_apply i).comp
        (continuous_subtypeVal : Continuous fun u : unitaryGroup κ ℂ ↦ (u : Matrix κ κ ℂ)))).comp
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
theorem star_dotProduct_hyperboloidPoint {ϱ : ℕ} (k₀ : κ) {Γ : ℝ} {c : ℂ}
    (hΓ : 0 ≤ Γ + ‖c‖ ^ 2) (u : unitaryGroup κ ℂ) :
    star (hyperboloidPoint ϱ k₀ Γ (c, u)) ⬝ᵥ
      splitGram ϱ (middleGram 1) *ᵥ hyperboloidPoint ϱ k₀ Γ (c, u) = Γ := by
  have hcol : ∑ i : κ, (‖(u : Matrix κ κ ℂ) i k₀‖ : ℂ) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Complex.conj_mul'] using
      congrFun₂ (Matrix.mem_unitaryGroup_iff'.1 u.property) k₀ k₀
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit,
    hyperboloidPoint_inl, hyperboloidPoint_inr_inl_inl, hyperboloidPoint_z,
    hyperboloidPoint_inr_inr, Pi.star_apply, RCLike.star_def, map_zero, zero_mul, mul_zero,
    add_zero, zero_add, Finset.sum_const_zero, splitGram_middle_middle, middleGram_inl_inl,
    middleGram_inl_inr, middleGram_inr_inl, middleGram_inr_inr, neg_mul, one_mul, mul_neg,
    Matrix.one_apply, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.conj_mul',
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Complex.ofReal_mul, ← Finset.mul_sum, hcol]
  rw [← Complex.ofReal_pow, Real.sq_sqrt hΓ]
  push_cast; ring

/-- The polar-coordinate measure on the hyperboloid `h(v, v) = Γ` of `V_ϱ = X₀ ⊕ ℂ z`, extended by
zero to `ℂ^{BesselIndex ϱ κ}`: the image of
`1_{0 < Γ + ‖c‖²} (2 π^k (Γ + ‖c‖²)^{k-1} / (k - 1)!) dc × dμ(u)` under
`hyperboloidPoint ϱ k₀ Γ`. -/
noncomputable def hyperboloidMeasure (ϱ : ℕ) (k₀ : κ) [MeasurableSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) (Γ : ℝ) : Measure (BesselIndex ϱ κ → ℂ) :=
  ((volume.prod μ).withDensity fun p : ℂ × unitaryGroup κ ℂ ↦
    if 0 < Γ + ‖p.1‖ ^ 2 then
      ENNReal.ofReal (2 * π ^ Fintype.card κ * (Γ + ‖p.1‖ ^ 2) ^ (Fintype.card κ - 1) /
        (Fintype.card κ - 1)!)
    else 0).map (hyperboloidPoint ϱ k₀ Γ)

/-- Definition of `hyperboloidMeasure` as a pushforward of a weighted product measure. -/
theorem hyperboloidMeasure_def (ϱ : ℕ) (k₀ : κ) [MeasurableSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) (Γ : ℝ) :
    hyperboloidMeasure ϱ k₀ μ Γ =
      ((volume.prod μ).withDensity fun p : ℂ × unitaryGroup κ ℂ ↦
        if 0 < Γ + ‖p.1‖ ^ 2 then
          ENNReal.ofReal (2 * π ^ Fintype.card κ * (Γ + ‖p.1‖ ^ 2) ^ (Fintype.card κ - 1) /
            (Fintype.card κ - 1)!)
        else 0).map (hyperboloidPoint ϱ k₀ Γ) := (rfl)

instance isSFinite_hyperboloidMeasure (ϱ : ℕ) (k₀ : κ) [MeasurableSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) (Γ : ℝ) :
    SFinite (hyperboloidMeasure ϱ k₀ μ Γ) := by
  by_cases hμ : SFinite μ
  · unfold hyperboloidMeasure; infer_instance
  · rw [hyperboloidMeasure_def, Measure.prod_eq_zero_of_not_sfinite hμ, withDensity_zero_left,
      Measure.map_zero]
    infer_instance

/-- Iterated-integral formula for `hyperboloidMeasure`. -/
theorem lintegral_hyperboloidMeasure (ϱ : ℕ) (k₀ : κ) [MeasurableSpace (unitaryGroup κ ℂ)]
    [OpensMeasurableSpace (unitaryGroup κ ℂ)] (μ : Measure (unitaryGroup κ ℂ)) [SFinite μ]
    (Γ : ℝ) {g : (BesselIndex ϱ κ → ℂ) → ℝ≥0∞}
    (hg : AEMeasurable g (hyperboloidMeasure ϱ k₀ μ Γ)) :
    ∫⁻ v, g v ∂hyperboloidMeasure ϱ k₀ μ Γ =
      ∫⁻ c : ℂ,
        (if 0 < Γ + ‖c‖ ^ 2 then
          ENNReal.ofReal (2 * π ^ Fintype.card κ * (Γ + ‖c‖ ^ 2) ^ (Fintype.card κ - 1) /
            (Fintype.card κ - 1)!)
        else 0) *
          ∫⁻ u, g (hyperboloidPoint ϱ k₀ Γ (c, u)) ∂μ := by
  let d : ℂ → ℝ≥0∞ := fun c ↦
    if 0 < Γ + ‖c‖ ^ 2 then
      ENNReal.ofReal (2 * π ^ Fintype.card κ * (Γ + ‖c‖ ^ 2) ^ (Fintype.card κ - 1) /
        (Fintype.card κ - 1)!)
    else 0
  have hd0 : Measurable d :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      (ENNReal.measurable_ofReal.comp (by fun_prop)) measurable_const
  have hpt : Measurable (hyperboloidPoint ϱ k₀ Γ) := (continuous_hyperboloidPoint ϱ k₀ Γ).measurable
  rw [hyperboloidMeasure_def, ← prod_withDensity_left hd0] at hg ⊢
  have hgp : AEMeasurable (fun p ↦ g (hyperboloidPoint ϱ k₀ Γ p)) ((volume.withDensity d).prod μ) :=
    hg.comp_measurable hpt
  rw [lintegral_map' hg hpt.aemeasurable, lintegral_prod _ hgp,
    lintegral_withDensity_eq_lintegral_mul₀' hd0.aemeasurable hgp.lintegral_prod_right']
  rfl

/-- The **chart density `d_l(c)`** of floor `l`: `|c|^{2(k-1)+4(ϱ-l)}` for `l < ϱ`, and
`1_{1 < |c|} (2 π^k (|c|² - 1)^{k-1} / (k - 1)!)` for `l ≥ ϱ`, where `k = Fintype.card κ`. -/
noncomputable def floorChartDensity (ϱ : ℕ) (κ : Type*) [Fintype κ] (l : ℕ) (c : ℂ) : ℝ≥0∞ :=
  if l < ϱ then
    ‖c‖ₑ ^ (2 * (Fintype.card κ - 1) + 4 * (ϱ - l))
  else if 1 < ‖c‖ then
    ENNReal.ofReal (2 * π ^ Fintype.card κ * (‖c‖ ^ 2 - 1) ^ (Fintype.card κ - 1) /
      (Fintype.card κ - 1)!)
  else 0

/-- Below the top floor (`l < ϱ`), `floorChartDensity` is `|c|^{2(k-1)+4(ϱ-l)}`. -/
theorem floorChartDensity_of_lt (ϱ : ℕ) (κ : Type*) [Fintype κ] {l : ℕ} (hl : l < ϱ) (c : ℂ) :
    floorChartDensity ϱ κ l c = ‖c‖ₑ ^ (2 * (Fintype.card κ - 1) + 4 * (ϱ - l)) := by
  simp [floorChartDensity, hl]

/-- On and above the top floor (`ϱ ≤ l`), `floorChartDensity` is the radial hyperboloid density on
`1 < ‖c‖` and `0` on `‖c‖ ≤ 1`. -/
theorem floorChartDensity_of_le (ϱ : ℕ) (κ : Type*) [Fintype κ] {l : ℕ} (hl : ϱ ≤ l) (c : ℂ) :
    floorChartDensity ϱ κ l c =
      if 1 < ‖c‖ then
        ENNReal.ofReal (2 * π ^ Fintype.card κ * (‖c‖ ^ 2 - 1) ^ (Fintype.card κ - 1) /
          (Fintype.card κ - 1)!)
      else 0 := by
  simp [floorChartDensity, not_lt.2 hl]

/-- `floorChartDensity ϱ κ l` is measurable on `ℂ`. -/
@[fun_prop]
theorem measurable_floorChartDensity (ϱ : ℕ) (κ : Type*) [Fintype κ] (l : ℕ) :
    Measurable (floorChartDensity ϱ κ l) := by
  unfold floorChartDensity
  split_ifs
  · fun_prop
  · refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp (by fun_prop)

private theorem measurable_floorWeyl_entry (ϱ : ℕ) (k₀ : κ) {l : ℕ} (hlt : l < ϱ)
    (i j : BesselIndex ϱ κ) :
    Measurable fun c : ℂ ↦
      ((floorChart ϱ k₀ l c : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j := by
  let a : Fin ϱ := ⟨l, hlt⟩
  have hfun : (fun c : ℂ ↦ ((floorChart ϱ k₀ l c : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j) = fun c ↦
      if c = 0 then (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j
      else if j = .inl a then if i = .inr (.inr a) then c else 0
      else if j = .inr (.inr a) then if i = .inl a then (star c)⁻¹ else 0
      else (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j := by
    ext c
    by_cases hc : c = 0
    · subst hc; simp
    · simp only [hc, ↓reduceIte, floorChart_of_lt k₀ hlt hc]
      have hcol (k : BesselIndex ϱ κ) :
          ((floorWeylElement (middleGram (κ := κ) (1 : ℂ)) a (Units.mk0 c hc) :
            GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i k =
          (((floorWeylElement (middleGram (κ := κ) (1 : ℂ)) a (Units.mk0 c hc) :
            GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *ᵥ
            Pi.single k 1) i := by
        rw [mulVec_single_one, col_apply]
      by_cases hj1 : j = .inl a
      · subst hj1; rw [hcol, floorWeylElement_mulVec_single_inl]; simp [Pi.single_apply]
      · by_cases hj2 : j = .inr (.inr a)
        · subst hj2; rw [hcol, floorWeylElement_mulVec_single_eStar]; simp [hj1, Pi.single_apply]
        · rw [hcol, floorWeylElement_mulVec_single_of_ne a _ hj1 hj2]
          simp [hj1, hj2, Pi.single_apply, Matrix.one_apply]
  rw [hfun]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  split_ifs <;> fun_prop

/-- The floor chart `c ↦ floorChart ϱ k₀ l c` is measurable. -/
@[fun_prop]
theorem measurable_floorChart (ϱ : ℕ) (k₀ : κ) (l : ℕ)
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))] :
    Measurable (floorChart ϱ k₀ l) := by
  have hind : IsInducing fun (g : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
      (i j : BesselIndex ϱ κ) ↦
      ((g : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j :=
    Matrix.unitaryGroupOf.isInducing_val (isUnit_splitGram ϱ (isUnit_middleGram isUnit_one))
  rw [← hind.measurable_comp_iff]
  dsimp only [Function.comp_def]
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  rcases lt_trichotomy ϱ l with hgt | rfl | hlt
  · have hfun : (fun c : ℂ ↦ ((floorChart ϱ k₀ l c : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j) =
        fun _ ↦ (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j :=
      funext fun c ↦ by simp [floorChart_of_gt k₀ c hgt]
    rw [hfun]; exact measurable_const
  · have hfun : (fun c : ℂ ↦ ((floorChart ϱ k₀ ϱ c : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j) =
        fun c ↦ if c = 0 then (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j
          else splitBoostMatrix ϱ k₀ (c / (min 1 ‖c‖ : ℝ)) i j := by
      ext c
      by_cases hc : c = 0
      · subst hc; simp
      · simp [hc, floorChart_top k₀ hc, coe_splitBoost]
    rw [hfun]
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    simp only [splitBoostMatrix_def]
    rcases i with _ | (i | ⟨⟩) | _ <;> rcases j with _ | (j | ⟨⟩) | _ <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.one_apply, diagonal_apply, Function.update_apply,
        replicateCol_apply, replicateRow_apply, Matrix.neg_apply, of_apply, Pi.single_apply,
        Pi.one_apply] <;>
      (try split_ifs) <;> fun_prop
  · exact measurable_floorWeyl_entry ϱ k₀ hlt i j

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

instance isSFinite_floorChartLaw (ϱ : ℕ) (k₀ : κ) (l : ℕ)
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))] :
    SFinite (floorChartLaw ϱ k₀ l) := by
  unfold floorChartLaw
  infer_instance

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
    ← mulVec_mulVec, splitBoost_mulVec_single_z]
  ext j
  rcases j with _ | (i | ⟨⟩) | _ <;>
    simp [coe_splitInclusion, hyperboloidPoint, mulVec, dotProduct, Pi.single_apply, mul_comm,
      neg_add_eq_sub]

/-- **Top-floor chart law on the hyperboloid `h(v, v) = -1`.** For any s-finite
inversion-invariant measure `μ` on `U(κ)`, pushing
`floorChartLaw ϱ k₀ ϱ ∗ₘ (splitInclusion ϱ 1)_* μ` forward by `σ ↦ σ⁻¹ z` gives
`hyperboloidMeasure ϱ k₀ μ (-1)`. -/
theorem map_inv_mulVec_single_z_floorChartLaw_top (ϱ : ℕ) (k₀ : κ)
    [MeasurableSpace (unitaryGroup κ ℂ)] [OpensMeasurableSpace (unitaryGroup κ ℂ)]
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    (μ : Measure (unitaryGroup κ ℂ)) [SFinite μ] [μ.IsInvInvariant] :
    (floorChartLaw ϱ k₀ ϱ ∗ₘ μ.map (splitInclusion ϱ 1)).map
        (fun σ ↦ (((σ⁻¹ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :
          GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *ᵥ
            Pi.single (BesselIndex.z ϱ κ) 1) =
      hyperboloidMeasure ϱ k₀ μ (-1) := by
  have hinv_ae : AEMeasurable (Inv.inv : unitaryGroup κ ℂ → unitaryGroup κ ℂ) μ := by
    by_contra h
    have hne : μ ≠ 0 := fun h0 ↦ h (h0 ▸ aemeasurable_zero_measure)
    have hdirac : μ = Measure.dirac Classical.ofNonempty := by
      rw [← Measure.map_inv_eq_self μ, Measure.map_of_not_aemeasurable_of_ne_zero h hne]
    exact h (hdirac ▸ aemeasurable_dirac)
  let orbit : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) →
      (BesselIndex ϱ κ → ℂ) :=
    fun σ ↦ (((σ⁻¹ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :
      GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *ᵥ
        Pi.single (BesselIndex.z ϱ κ) 1
  have horbit_meas : Measurable orbit :=
    Matrix.unitaryGroupOf.measurable_mulVec_uncurry.comp (measurable_inv.prodMk measurable_const)
  have hchart_inv : Measurable fun c : ℂ ↦ (floorChart ϱ k₀ ϱ c)⁻¹ :=
    measurable_inv.comp (measurable_floorChart ϱ k₀ ϱ)
  have hinc_meas : Measurable (splitInclusion (κ := κ) ϱ (1 : ℂ)) :=
    (continuous_splitInclusion ϱ (1 : ℂ)).measurable
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hprod : Measurable fun x ↦
      ∫⁻ y, f (orbit (x * y)) ∂μ.map (splitInclusion ϱ 1) :=
    Measurable.lintegral_prod_right' (f := fun p ↦ f (orbit (p.1 * p.2)))
      ((hf.comp horbit_meas).comp measurable_mul)
  rw [lintegral_map hf horbit_meas,
    Measure.lintegral_mconv (f := fun σ ↦ f (orbit σ)) (hf.comp horbit_meas),
    lintegral_hyperboloidMeasure ϱ k₀ μ (-1) hf.aemeasurable, floorChartLaw_def,
    lintegral_map hprod hchart_inv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_floorChartDensity ϱ κ ϱ)
      (g := fun a ↦ ∫⁻ y, f (orbit ((floorChart ϱ k₀ ϱ a)⁻¹ * y)) ∂μ.map (splitInclusion ϱ 1))
      (hprod.comp hchart_inv), ← lintegral_neg_eq_self]
  refine lintegral_congr fun c ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [lintegral_map (f := fun y ↦ f (orbit ((floorChart ϱ k₀ ϱ (-c))⁻¹ * y)))
    ((hf.comp horbit_meas).comp (measurable_const_mul _)) hinc_meas]
  have hinv_int : ∫⁻ h, f (orbit ((floorChart ϱ k₀ ϱ (-c))⁻¹ * splitInclusion ϱ 1 h)) ∂μ =
      ∫⁻ h, f (orbit ((floorChart ϱ k₀ ϱ (-c))⁻¹ * splitInclusion ϱ 1 h⁻¹)) ∂μ := by
    conv_lhs => rw [← Measure.map_inv_eq_self μ]
    exact lintegral_map'
      (((hf.comp horbit_meas).comp (measurable_const_mul _)).comp hinc_meas).aemeasurable hinv_ae
  rw [hinv_int, floorChartDensity_of_le ϱ κ le_rfl (-c)]
  by_cases hc : 1 < ‖c‖
  · have hc_neg : 1 ≤ ‖-c‖ := by simpa using hc.le
    simp_rw [orbit, floorChart_top_inv_mul_splitInclusion_inv_mulVec_z ϱ k₀ hc_neg]
    simp [norm_neg, hc, neg_add_eq_sub]
  · have hnpos : ¬ 0 < -1 + ‖c‖ ^ 2 := by
      have : ‖c‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg c) (not_lt.1 hc)
      linarith
    simp [norm_neg, hc, hnpos]

end TauCeti
