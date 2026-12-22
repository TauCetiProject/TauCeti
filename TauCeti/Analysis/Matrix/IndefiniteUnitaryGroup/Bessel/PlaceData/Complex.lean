/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.TopFloor.Hyperboloid
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.StableDepth.RealPlace
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Disintegration
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Volume
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.InclusionInv
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# The place datum at the complex place

Let `G₁` be the unitary group of the split form with middle block `diag(1_κ, -1)` over `ℂ`, on the
basis `e_a`, `x_i` (`i ∈ κ`), `z`, `e*_a`, and let `k₀ ∈ κ`. This file constructs a place datum
(`TauCeti.PlaceData`) for `G₁`.

* The hyperbolic basis of the middle space `X₀ ⊕ ℂ z` has the single hyperbolic pair
  `(1 + i) / 2 • (x_{k₀} ± z)` and the orthonormal vectors `x_i`, `i ≠ k₀`.
* The measure of `H ≅ U(κ)` is the image of an invariant probability measure `μ` on `U(κ)`.
* The measure of the top floor is the convolution of the law of the boosts `w_ϱ(c)⁻¹`
  (`TauCeti.floorChartLaw`) with the measure of `H`.
* The level is `1`, a pair of vectors is close if `|ω₁|² + |ω₂|² < 1`, the box is the ball of radius
  `ρ` for the operator norm, and all elements of `G₁` are positions.

The condition on the measure of the top floor is that its orbit law on the hyperboloid
`h(y, y) = -1` is the quadric measure. The orbit law is `TauCeti.hyperboloidMeasure` by
`TauCeti.map_inv_mulVec_single_z_floorChartLaw_top_mconv`. This measure and the quadric measure
both disintegrate Lebesgue measure on `X₀ ⊕ ℂ z` along the form, so they are equal.

## Main definitions

* `TauCeti.complexHyperbolicBasis k₀`: the hyperbolic basis of `X₀ ⊕ ℂ z`.
* `TauCeti.PlaceData.complex ϱ k₀ μ ρ`: the place datum.

## Main results

* `TauCeti.floorQuadricMeasure_complexHyperbolicBasis`: the quadric measures of the top floor are
  the hyperboloid measures.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), files
`src/Lib/DiscreteSeries/Bruhat/ComplexPlace.lean` (`New.Floors.complexBasis` and the first step of
`New.Floors.map_orbitPoint_cellLaw_top`) and `src/New/Spanning/Frames/RealPlaceGauge.lean`
(`New.Floors.RealPlaceSizes.complexData`). There `μ` is the Haar measure and the sizes satisfy the
numerical hypotheses of one application; here `μ` is any invariant probability measure and the
sizes are arbitrary.
-/

public section

open MeasureTheory Matrix
open scoped MeasureTheory Matrix.Norms.L2Operator

namespace TauCeti

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### The hyperbolic basis of the middle space -/

/-- The hyperbolic basis of `X₀ ⊕ ℂ z`, for the form `diag(1_κ, -1)`: the hyperbolic pair
`(1 + i) / 2 • (x_{k₀} + z)`, `(1 + i) / 2 • (x_{k₀} - z)` and the orthonormal vectors `x_i`,
`i ≠ k₀`. -/
noncomputable def complexHyperbolicBasis (k₀ : κ) :
    HyperbolicBasis (middleGram (κ := κ) (1 : ℂ)) {i // i ≠ k₀} 0 where
  basisMatrix := of fun i ↦ Sum.elim (fun _ ↦ (1 + Complex.I) / 2 * Sum.elim (Pi.single k₀ 1) 1 i)
    (Sum.elim (Sum.elim Fin.elim0 (Sum.elim (fun j ↦ if i = .inl j.val then 1 else 0) Fin.elim0))
      fun _ ↦ (1 + Complex.I) / 2 * Sum.elim (Pi.single k₀ 1) (-1) i)
  gram_eq := by
    -- the products of the columns, entry by entry; there are no further hyperbolic pairs
    ext (a | (i | i | i) | a) (b | (j | j | j) | b)
    all_goals try exact Fin.elim0 ‹Fin 0›
    all_goals simp [Matrix.mul_apply, Pi.single_apply, Matrix.one_apply]
    all_goals grind [Complex.I_sq]
  card_eq := by
    have := Fintype.card_pos_iff.2 ⟨k₀⟩
    simp
    omega

/-- The columns of the hyperbolic basis of `X₀ ⊕ ℂ z`. -/
theorem complexHyperbolicBasis_basisMatrix (k₀ : κ) :
    (complexHyperbolicBasis k₀).basisMatrix = of fun i ↦
      Sum.elim (fun _ ↦ (1 + Complex.I) / 2 * Sum.elim (Pi.single k₀ 1) 1 i)
        (Sum.elim (Sum.elim Fin.elim0
          (Sum.elim (fun j ↦ if i = .inl j.val then 1 else 0) Fin.elim0))
            fun _ ↦ (1 + Complex.I) / 2 * Sum.elim (Pi.single k₀ 1) (-1) i) := (rfl)

/-- The determinant of `diag(1_κ, -1)` is `-1`, a unit of modulus `1`. -/
private theorem exists_det_middleGram_one_eq :
    ∃ u : ℂˣ, (middleGram (κ := κ) (1 : ℂ)).det = u ∧ distribHaarChar ℂ u = 1 := by
  have h : middleGram (κ := κ) (1 : ℂ) = fromBlocks 1 0 0 (-1) := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp
  exact ⟨-1, by simp [h], by simp [distribHaarChar_complex_eq]⟩

/-- **The quadric measures of the top floor are the hyperboloid measures.** For the hyperbolic basis
`TauCeti.complexHyperbolicBasis k₀` and a right-invariant probability measure `μ` on `U(κ)`, the
quadric measure of the top floor with skew parameter `β` is the hyperboloid measure on
`h(v, v) = 2 Im β`. -/
theorem floorQuadricMeasure_complexHyperbolicBasis (ϱ : ℕ) (k₀ : κ)
    [MeasurableSpace (unitaryGroup κ ℂ)] [OpensMeasurableSpace (unitaryGroup κ ℂ)]
    (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (β : skewAdjoint ℂ) :
    (complexHyperbolicBasis k₀).floorQuadricMeasure HermitianPlace.complex ϱ ϱ β =
      hyperboloidMeasure ϱ k₀ μ (2 * (β : ℂ).im) := by
  obtain ⟨u, hu, h_mod⟩ := exists_det_middleGram_one_eq (κ := κ)
  -- both families disintegrate Lebesgue measure on `X₀ ⊕ ℂ z` along the split form
  have h := isDisintegration_hyperboloidMeasure ϱ k₀ μ
  rw [← floorVolume_top] at h
  exact congrFun (((complexHyperbolicBasis k₀).isDisintegration_floorQuadricMeasure
    HermitianPlace.complex le_rfl hu h_mod).unique _ h) β

/-! ### The place datum -/

namespace PlaceData

variable (ϱ : ℕ) (k₀ : κ) [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]
  (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
  [μ.IsInvInvariant] (ρ : ℝ)

/-- **The place datum at `ℂ`** for the split form with middle block `diag(1_κ, -1)`, an index
`k₀ ∈ κ`, an invariant probability measure `μ` on `U(κ)`, such as its Haar measure, and a radius
`ρ`. The level is `1`, the close pairs are those with `|ω₁|² + |ω₂|² < 1`, the box is the ball of
radius `ρ` for the operator norm, and all elements of the group are positions. The measure of `H`
is the image of `μ`, and the measure of the top floor is the law of the boosts convolved with it. -/
noncomputable def complex : PlaceData HermitianPlace.complex ϱ
    (isHermitian_middleGram (κ := κ) (star_one ℂ)) {i // i ≠ k₀} 0 where
  toHyperbolicBasis := complexHyperbolicBasis k₀
  exists_det_eq := exists_det_middleGram_one_eq
  topFloorMeasure := floorChartLaw ϱ k₀ ϱ ∗ₘ μ.map (splitInclusion ϱ 1)
  ae_topFloorMeasure_mem_floorFixingSubgroup :=
    Measure.ae_mem_mconv_of_ae_mem (isClosed_floorFixingSubgroup _ ϱ).measurableSet
      (coe_mul_coe _).subset (ae_floorChartLaw_top_mem_floorFixingSubgroup ϱ k₀)
      ((ae_map_splitInclusion_mem_besselH μ).mono
        fun _ h ↦ floorFixingSubgroup_antitone ϱ.le_succ h)
  map_topFloorMeasure := by
    rw [floorQuadricMeasure_complexHyperbolicBasis ϱ k₀ μ]
    convert map_inv_mulVec_single_z_floorChartLaw_top_mconv ϱ k₀ μ using 2
    · ext σ
      simp [frameOrbitPoint_def]
    · simp
  measureH := μ.map (splitInclusion ϱ 1)
  ae_measureH_mem_besselH := ae_map_splitInclusion_mem_besselH μ
  map_mul_right_measureH _ hs := map_mul_right_map_splitInclusion isRegular_one.left μ hs
  level := 1
  star_level := by simp
  closePairs := euclideanClosePairs (BesselIndex ϱ κ) ℂ
  isOpen_closePairs := isOpen_euclideanClosePairs _ _
  zero_mem_closePairs := by simp
  isCompact_closure_closePairs := isCompact_closure_euclideanClosePairs _ _
  box := {x | ‖((x : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)‖ ≤ ρ}
  isCompact_box := unitaryGroupOf.isCompact_setOf_norm_le
    (IsUnit.of_mul_eq_one _ splitGram_middleGram_one_mul_self) ρ
  measureH_setOf_mul_mem_le_one _ := prob_le_one
  positions := .univ
  measurableSet_positions := .univ

@[simp]
theorem complex_toHyperbolicBasis :
    (complex ϱ k₀ μ ρ).toHyperbolicBasis = complexHyperbolicBasis k₀ := (rfl)

theorem complex_topFloorMeasure : (complex ϱ k₀ μ ρ).topFloorMeasure =
    floorChartLaw ϱ k₀ ϱ ∗ₘ μ.map (splitInclusion ϱ 1) := (rfl)

@[simp]
theorem complex_measureH :
    (complex ϱ k₀ μ ρ).measureH = μ.map (splitInclusion ϱ 1) := (rfl)

@[simp]
theorem complex_level : (complex ϱ k₀ μ ρ).level = 1 := (rfl)

@[simp]
theorem complex_closePairs :
    (complex ϱ k₀ μ ρ).closePairs = euclideanClosePairs (BesselIndex ϱ κ) ℂ := (rfl)

@[simp]
theorem mem_complex_box {x : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))} :
    x ∈ (complex ϱ k₀ μ ρ).box ↔
      ‖((x : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)‖ ≤ ρ :=
  Iff.rfl

@[simp]
theorem complex_positions : (complex ϱ k₀ μ ρ).positions = .univ := (rfl)

end PlaceData

end TauCeti
