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
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.MeasurePreserving
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Topology.MetricSpace.Polish.Matrix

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

* `TauCeti.hyperboloidPoint`, `TauCeti.hyperboloidDensity`, `TauCeti.hyperboloidMeasure`,
  `TauCeti.star_dotProduct_hyperboloidPoint`, `TauCeti.lintegral_hyperboloidMeasure`:
  polar-coordinate parametrization, radial density, and measure on the hyperboloid `h(v, v) = Γ`.
* `TauCeti.floorChartDensity`, `TauCeti.floorChartLaw`, `TauCeti.measurable_floorChart`,
  `TauCeti.lintegral_floorChartLaw`: floor chart densities and laws `L_l` on `G₁`.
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
theorem star_dotProduct_hyperboloidPoint {ϱ : ℕ} (k₀ : κ) {Γ : ℝ} {c : ℂ}
    (hΓ : 0 ≤ Γ + ‖c‖ ^ 2) (u : unitaryGroup κ ℂ) :
    star (hyperboloidPoint ϱ k₀ Γ (c, u)) ⬝ᵥ
      splitGram ϱ (middleGram 1) *ᵥ hyperboloidPoint ϱ k₀ Γ (c, u) = Γ := by
  let x : κ → ℂ := Pi.single k₀ ((√(Γ + ‖c‖ ^ 2) : ℝ) : ℂ)
  have hunit : star ((u : Matrix κ κ ℂ) *ᵥ x) ⬝ᵥ ((u : Matrix κ κ ℂ) *ᵥ x) =
      ((Γ + ‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup u.property x x]
    simp only [x, Pi.star_single, single_dotProduct, Pi.single_eq_same, Complex.star_def,
      Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hΓ]
  have hsum : (∑ i : κ, ((√(Γ + ‖c‖ ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ) ((u : Matrix κ κ ℂ) i k₀) *
      (((√(Γ + ‖c‖ ^ 2) : ℝ) : ℂ) * (u : Matrix κ κ ℂ) i k₀)) = ((Γ + ‖c‖ ^ 2 : ℝ) : ℂ) := by
    simpa [dotProduct, x, Matrix.mulVec_single, mul_comm] using hunit
  simp [dotProduct, mulVec, Fintype.sum_sum_type, Matrix.one_apply, Complex.conj_mul', hsum]

/-- The radial density `1_{0 < Γ + ‖c‖²} (2 π^k (Γ + ‖c‖²)^{k-1} / (k - 1)!)` of the hyperboloid
`h(v, v) = Γ` on `ℂ`, where `k = Fintype.card κ`. -/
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

/-- `hyperboloidDensity κ Γ` is measurable on `ℂ`. -/
@[fun_prop]
theorem measurable_hyperboloidDensity (κ : Type*) [Fintype κ] (Γ : ℝ) :
    Measurable (hyperboloidDensity κ Γ) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (ENNReal.measurable_ofReal.comp (by fun_prop)) measurable_const

/-- `hyperboloidDensity` is even in `c`. -/
@[simp]
theorem hyperboloidDensity_neg (κ : Type*) [Fintype κ] (Γ : ℝ) (c : ℂ) :
    hyperboloidDensity κ Γ (-c) = hyperboloidDensity κ Γ c := by
  simp [hyperboloidDensity]

/-- `hyperboloidDensity` vanishes when `Γ + ‖c‖² ≤ 0`. -/
theorem hyperboloidDensity_eq_zero_of_le (κ : Type*) [Fintype κ] {Γ : ℝ} {c : ℂ}
    (h : Γ + ‖c‖ ^ 2 ≤ 0) : hyperboloidDensity κ Γ c = 0 := by
  simp [hyperboloidDensity, not_lt.2 h]

/-- The polar-coordinate measure on the hyperboloid `h(v, v) = Γ` of `V_ϱ = X₀ ⊕ ℂ z`, extended by
zero to `ℂ^{BesselIndex ϱ κ}`: the image of `hyperboloidDensity κ Γ c dc × dμ(u)` under
`hyperboloidPoint ϱ k₀ Γ`. -/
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
theorem floorChartDensity_of_le (ϱ : ℕ) (κ : Type*) [Fintype κ] {l : ℕ} (hl : ϱ ≤ l) (c : ℂ) :
    floorChartDensity ϱ κ l c = hyperboloidDensity κ (-1) c := by
  simp [floorChartDensity, not_lt.2 hl]

/-- `floorChartDensity ϱ κ l` is measurable on `ℂ`. -/
@[fun_prop]
theorem measurable_floorChartDensity (ϱ : ℕ) (κ : Type*) [Fintype κ] (l : ℕ) :
    Measurable (floorChartDensity ϱ κ l) := by
  unfold floorChartDensity
  split_ifs <;> fun_prop

private theorem floorChart_of_lt_entry (ϱ : ℕ) (k₀ : κ) {l : ℕ} (hlt : l < ϱ)
    {c : ℂ} (hc : c ≠ 0) (i j : BesselIndex ϱ κ) :
    ((floorChart ϱ k₀ l c : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j =
      if j = .inl ⟨l, hlt⟩ then if i = .inr (.inr ⟨l, hlt⟩) then c else 0
      else if j = .inr (.inr ⟨l, hlt⟩) then if i = .inl ⟨l, hlt⟩ then (star c)⁻¹ else 0
      else (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j := by
  set a : Fin ϱ := ⟨l, hlt⟩
  rw [floorChart_of_lt k₀ hlt hc]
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

private theorem measurable_floorWeyl_entry (ϱ : ℕ) (k₀ : κ) {l : ℕ} (hlt : l < ϱ)
    (i j : BesselIndex ϱ κ) :
    Measurable fun c : ℂ ↦
      ((floorChart ϱ k₀ l c : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j := by
  have hfun : (fun c : ℂ ↦ ((floorChart ϱ k₀ l c : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j) = fun c ↦
      if c = 0 then (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j
      else if j = .inl ⟨l, hlt⟩ then if i = .inr (.inr ⟨l, hlt⟩) then c else 0
      else if j = .inr (.inr ⟨l, hlt⟩) then if i = .inl ⟨l, hlt⟩ then (star c)⁻¹ else 0
      else (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j := by
    ext c
    by_cases hc : c = 0
    · subst hc; simp
    · simp only [hc, ↓reduceIte, floorChart_of_lt_entry ϱ k₀ hlt hc]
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
      · simp [hc, floorChart_top k₀ hc]
    rw [hfun]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (((continuous_splitBoostMatrix ϱ k₀).matrix_elem i j).measurable.comp (by fun_prop))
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

instance sFinite_floorChartLaw (ϱ : ℕ) (k₀ : κ) (l : ℕ)
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))] :
    SFinite (floorChartLaw ϱ k₀ l) := by
  unfold floorChartLaw
  infer_instance

private theorem lintegral_map_withDensity_of_continuousOn_injOn
    {s : Set ℂ} (hs : IsOpen s) {d : ℂ → ℝ≥0∞} (hd : Measurable d)
    (hfin : ∀ᵐ c, d c < ∞) (hvan : ∀ c ∉ s, d c = 0)
    {G : Type*} [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {f : ℂ → G} (hf_meas : Measurable f) (hf_cont : ContinuousOn f s)
    (hf_inj : Set.InjOn f s) (g : G → ℝ≥0∞) :
    ∫⁻ σ, g σ ∂(volume.withDensity d).map f = ∫⁻ c : ℂ, d c * g (f c) := by
  have := hs.polishSpace
  have hval_emb : MeasurableEmbedding (Subtype.val : s → ℂ) :=
    MeasurableEmbedding.subtypeVal hs.measurableSet
  have hf_emb : MeasurableEmbedding (fun c : s ↦ f c.val) :=
    hf_cont.domRestrict.measurableEmbedding hf_inj.injective
  have hcompl : (volume.withDensity d) sᶜ = 0 := by
    rw [withDensity_apply _ hs.measurableSet.compl]
    exact setLIntegral_eq_zero hs.measurableSet.compl fun c hc ↦ hvan c hc
  have hres : (volume.withDensity d).restrict s = volume.withDensity d :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hcompl)
  have hmap : (volume.withDensity d).map f =
      ((volume.withDensity d).comap Subtype.val).map (fun c : s ↦ f c.val) := by
    conv_lhs => rw [← hres, ← Subtype.range_coe (s := s), ← hval_emb.map_comap,
      Measure.map_map hf_meas measurable_subtypeVal]
    simp only [Function.comp_def]
  rw [hmap, hf_emb.lintegral_map, ← hval_emb.lintegral_map (f := fun c ↦ g (f c)),
    hval_emb.map_comap, Subtype.range_coe, hres,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hd hfin]
  simp only [Pi.mul_apply]

private theorem continuousOn_floorChart_of_lt (ϱ : ℕ) (k₀ : κ) {l : ℕ} (hlt : l < ϱ) :
    ContinuousOn (floorChart ϱ k₀ l) {0}ᶜ := by
  have hind : IsInducing fun (u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) ↦
      ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :=
    Matrix.unitaryGroupOf.isInducing_val (isUnit_splitGram ϱ (isUnit_middleGram isUnit_one))
  rw [hind.continuousOn_iff, continuousOn_iff_continuous_domRestrict]
  refine continuous_matrix fun i j ↦ ?_
  have hfun : (fun c : ({0}ᶜ : Set ℂ) ↦
        (({0}ᶜ : Set ℂ).domRestrict
          ((fun u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) ↦
            ((u : GL (BesselIndex ϱ κ) ℂ) :
              Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)) ∘ floorChart ϱ k₀ l) c) i j) =
      fun c ↦ if j = .inl ⟨l, hlt⟩ then if i = .inr (.inr ⟨l, hlt⟩) then c.val else 0
        else if j = .inr (.inr ⟨l, hlt⟩) then if i = .inl ⟨l, hlt⟩ then (star c.val)⁻¹ else 0
        else (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j :=
    funext fun c ↦ floorChart_of_lt_entry ϱ k₀ hlt c.property i j
  rw [hfun]
  split_ifs <;> try exact continuous_const
  · exact continuous_subtypeVal
  · exact (continuous_star.comp continuous_subtypeVal).inv₀ fun c ↦ star_ne_zero.2 c.property

/-- Integral formula for `floorChartLaw` (for any nonnegative function `g`, without measurability
assumptions). -/
theorem lintegral_floorChartLaw (ϱ : ℕ) (k₀ : κ) (l : ℕ)
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    (g : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) → ℝ≥0∞) :
    ∫⁻ σ, g σ ∂floorChartLaw ϱ k₀ l =
      ∫⁻ c : ℂ, floorChartDensity ϱ κ l c * g (floorChart ϱ k₀ l c)⁻¹ := by
  have hind : IsInducing fun (u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) ↦
      ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :=
    Matrix.unitaryGroupOf.isInducing_val (isUnit_splitGram ϱ (isUnit_middleGram isUnit_one))
  have hfin : ∀ᵐ c : ℂ, floorChartDensity ϱ κ l c < ∞ := ae_of_all _ fun c ↦ by
    unfold floorChartDensity hyperboloidDensity
    split_ifs
    · exact ENNReal.pow_lt_top eNorm_lt_top
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  rcases lt_trichotomy ϱ l with hgt | rfl | hlt
  · have hconst : (fun c : ℂ ↦ (floorChart ϱ k₀ l c)⁻¹) = fun _ ↦ 1 :=
      funext fun c ↦ by simp [floorChart_of_gt k₀ c hgt]
    rw [floorChartLaw_def, hconst, Measure.map_const, lintegral_smul_measure, lintegral_dirac,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, smul_eq_mul,
      ← lintegral_mul_const _ (measurable_floorChartDensity ϱ κ l)]
    simp_rw [floorChart_of_gt k₀ _ hgt, inv_one]
  · refine lintegral_map_withDensity_of_continuousOn_injOn
      (s := {c : ℂ | 1 < ‖c‖}) (isOpen_lt continuous_const continuous_norm)
      (measurable_floorChartDensity ϱ κ ϱ) hfin
      (fun c hc ↦ by
        rw [floorChartDensity_of_le ϱ κ le_rfl]
        exact hyperboloidDensity_eq_zero_of_le κ
          (by nlinarith [not_lt.1 (by simpa using hc : ¬ 1 < ‖c‖), norm_nonneg c]))
      (measurable_inv.comp (measurable_floorChart ϱ k₀ ϱ)) ?_ ?_ g
    · refine continuous_inv.comp_continuousOn ?_
      rw [hind.continuousOn_iff]
      refine (continuous_splitBoostMatrix ϱ k₀).continuousOn.congr fun c hc ↦ ?_
      simp [floorChart_top_of_one_le k₀ (le_of_lt hc)]
    · intro c₁ hc₁ c₂ hc₂ h
      have heq : floorChart ϱ k₀ ϱ c₁ = floorChart ϱ k₀ ϱ c₂ := inv_injective h
      rw [← frameGram_floorChart_top_last_last k₀ (le_of_lt hc₁),
        ← frameGram_floorChart_top_last_last k₀ (le_of_lt hc₂), heq]
  · refine lintegral_map_withDensity_of_continuousOn_injOn
      (s := {0}ᶜ) isOpen_compl_singleton (measurable_floorChartDensity ϱ κ l) hfin
      (fun c hc ↦ by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hc
        subst hc; rw [floorChartDensity_of_lt ϱ κ hlt, eNorm_zero, zero_pow (by omega)])
      (measurable_inv.comp (measurable_floorChart ϱ k₀ l))
      (continuous_inv.comp_continuousOn (continuousOn_floorChart_of_lt ϱ k₀ hlt)) ?_ g
    intro c₁ hc₁ c₂ hc₂ h
    have heq : floorChart ϱ k₀ l c₁ = floorChart ϱ k₀ l c₂ := inv_injective h
    have hentry (c : ℂ) (hc : c ≠ 0) :
        ((floorChart ϱ k₀ l c : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
            (.inr (.inr ⟨l, hlt⟩)) (.inl ⟨l, hlt⟩) = c := by
      simp [floorChart_of_lt_entry ϱ k₀ hlt hc]
    rw [← hentry c₁ hc₁, ← hentry c₂ hc₂, heq]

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
    ((hf.comp horbit_meas).comp (measurable_const_mul _)) hinc_meas]
  have hinv_int : ∫⁻ h, f (orbit ((floorChart ϱ k₀ ϱ (-c))⁻¹ * splitInclusion ϱ 1 h)) ∂μ =
      ∫⁻ h, f (orbit ((floorChart ϱ k₀ ϱ (-c))⁻¹ * splitInclusion ϱ 1 h⁻¹)) ∂μ := by
    conv_lhs => rw [← Measure.map_inv_eq_self μ]
    exact lintegral_map'
      (((hf.comp horbit_meas).comp (measurable_const_mul _)).comp hinc_meas).aemeasurable
      μ.aemeasurable_inv
  rw [hinv_int, floorChartDensity_of_le ϱ κ le_rfl (-c), hyperboloidDensity_neg]
  by_cases hc : 0 < -1 + ‖c‖ ^ 2
  · have hc_neg : 1 ≤ ‖-c‖ := by
      rw [norm_neg]; nlinarith [norm_nonneg c]
    simp_rw [orbit, floorChart_top_inv_mul_splitInclusion_inv_mulVec_z ϱ k₀ hc_neg]
  · simp [hyperboloidDensity_eq_zero_of_le κ (not_lt.1 hc)]

end TauCeti
