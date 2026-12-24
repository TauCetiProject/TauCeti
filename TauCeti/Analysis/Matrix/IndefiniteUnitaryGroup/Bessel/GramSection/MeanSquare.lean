/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.MeanValue
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.Frame.Chart
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.Haar
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Block
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.TotalMass
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# Mean squares over a set of Gram matrices

Let `G = U(J)` be the unitary group of the split form `J` of `diag(1_κ, -1)`, let `n = ϱ + 1`, and
let `γ_Z = TauCeti.besselGramSection k Z` be the Gram section over the open cell of complex `n × n`
matrices. For a measurable set `Q` of matrices that are bounded in the open cell by `P` and have
`c ≤ gramDisc 1 Z`, and a function `w ≥ 0` on `G` invariant under left translation by the Bessel
subgroup, this file bounds the integral over `Z ∈ Q` of the mean of `w(γ_Z (u ι(h))⁻¹)` over the
fixer `U⁰ ι(U(κ))` of the Bessel frame, weighted by `besselOpenCellConstant * c ^ (|κ| - 1)`, by
`(2 P²) ^ (2 n²)` times the integral of `w` over `U \ G`.

The proof inserts the orbit cutoff of `U⁰`, restricted to the Gram matrices in `Q`; along the orbit
of the fixer only the cutoff varies, and inversion on the fixer preserves its measure
(`TauCeti.measurePreserving_semidirectGraphAction_inv_inv_besselU0Volume_prod`). The mean value
inequality over the Gram matrix of two frames
(`TauCeti.lintegral_besselOpenCellConstant_mul_le`) then bounds the integral by one over `G`,
and the bound for the entries of the frame block in the cell
(`TauCeti.norm_submatrix_besselFrame_le_sq`) turns it into one over `U \ G`.

## Main results

* `TauCeti.splitInclusion_mem_frameFixingSubgroup`: `ι(U(κ))` fixes the Bessel frame.
* `TauCeti.lintegral_setLIntegral_besselGramSection_le`: the bound.

## References

* Adapted from `New.RealPlace.lintegral_lintegral_gramSection_le` in
  `src/New/Spanning/Bessel/SobolevBound.lean` of the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC).
-/

public section

open Matrix Matrix.unitaryGroupOf MeasureTheory Set Fin TauCeti.Matrix
open scoped ENNReal Real Nat Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "T₁" => middleGram (κ := κ) (1 : ℂ)
local notation "J" => splitGram ϱ (middleGram (κ := κ) (1 : ℂ))
local notation "M" => Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ
local notation "ℚ₀" => besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)) × unitaryGroup κ ℂ
local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

/-- The image of `U(κ)` fixes the Bessel frame. -/
theorem splitInclusion_mem_frameFixingSubgroup (h : unitaryGroup κ ℂ) :
    splitInclusion ϱ 1 h ∈ frameFixingSubgroup ϱ T₁ := by
  rw [mem_frameFixingSubgroup_iff_mul_frameColumns, ← besselFrameMatrix_eq_submatrix,
    splitInclusion_mul_besselFrameMatrix]

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]

/-- Along the orbit of the fixer through `γ_Z r`, for `Z ∈ Q` in the open cell and `r` in the
fixer, only the cutoff `χ` varies, and its integral is `1`. -/
private theorem lintegral_indicator_mul_fixer_orbit (k : κ) (μ : Measure (unitaryGroup κ ℂ))
    [IsProbabilityMeasure μ] {Q : Set M} {χ w : unitaryGroupOf J → ℝ≥0∞} (hχ : Measurable χ)
    (hχ_orbit : ∀ y, ∫⁻ u : besselU0 ϱ T₁, χ (u.val * y) ∂besselU0Volume ϱ κ 1 = 1)
    (hw_inv : ∀ s ∈ besselS ϱ T₁, ∀ y, w (s * y) = w y) {Z : M} (hZ : Z ∈ Q)
    (hZ_cell : Z ∈ besselOpenCell ℂ ϱ) {r : unitaryGroupOf J}
    (hr : r ∈ frameFixingSubgroup ϱ T₁) :
    ∫⁻ q : ℚ₀, {y : unitaryGroupOf J | frameGram T₁ mat(y) ∈ Q}.indicator χ
        (q.1.val * splitInclusion ϱ 1 q.2 * besselGramSection k Z * r) *
        w (q.1.val * splitInclusion ϱ 1 q.2 * besselGramSection k Z * r)
          ∂(besselU0Volume ϱ κ 1).prod μ = w (besselGramSection k Z * r) := by
  have hpt (q : ℚ₀) : {y : unitaryGroupOf J | frameGram T₁ mat(y) ∈ Q}.indicator χ
        (q.1.val * splitInclusion ϱ 1 q.2 * besselGramSection k Z * r) *
        w (q.1.val * splitInclusion ϱ 1 q.2 * besselGramSection k Z * r) =
      χ (q.1.val * (splitInclusion ϱ 1 q.2 * (besselGramSection k Z * r))) *
        w (besselGramSection k Z * r) := by
    have hfix : q.1.val * splitInclusion ϱ 1 q.2 ∈ frameFixingSubgroup ϱ T₁ :=
      mul_mem (besselU0_le_frameFixingSubgroup _ _ q.1.property)
        (splitInclusion_mem_frameFixingSubgroup q.2)
    have hS : q.1.val * splitInclusion ϱ 1 q.2 ∈ besselS ϱ T₁ :=
      mul_mem (besselU_le_partialUnitriangularSubgroup _
        (besselU0_le_besselU _ _ q.1.property)) (splitInclusion_mem_besselS 1 q.2)
    have hmem : frameGram T₁ mat(q.1.val * splitInclusion ϱ 1 q.2 * besselGramSection k Z * r) ∈
        Q := by
      rwa [frameGram_mul_of_mem_frameFixingSubgroup hfix hr, frameGram_besselGramSection k hZ_cell]
    rw [indicator_of_mem (s := {y : unitaryGroupOf J | frameGram T₁ mat(y) ∈ Q}) hmem,
      mul_assoc _ _ r, hw_inv _ hS, mul_assoc q.1.val]
  have hmeas : Measurable fun q : ℚ₀ ↦
      χ (q.1.val * (splitInclusion ϱ 1 q.2 * (besselGramSection k Z * r))) :=
    hχ.comp (Continuous.measurable (by fun_prop))
  simp_rw [hpt]
  rw [lintegral_mul_const _ hmeas, lintegral_prod_symm _ hmeas.aemeasurable]
  simp [hχ_orbit]

/-- At one `Z ∈ Q` with `c ≤ gramDisc 1 Z`, the mean of `w(γ_Z (u ι(h))⁻¹)` over the fixer is at
most the double integral over the fixer of the integrand of the mean value inequality, for `w`
times the orbit cutoff `χ` restricted to the Gram matrices in `Q`. -/
private theorem mul_lintegral_besselGramSection_inv_le (k : κ) (μ : Measure (unitaryGroup κ ℂ))
    [IsProbabilityMeasure μ] [μ.IsInvInvariant] {c : ℝ} (hc : 0 ≤ c) {Q : Set M}
    (hQ : MeasurableSet Q) {χ w : unitaryGroupOf J → ℝ≥0∞} (hχ : Measurable χ)
    (hχ_orbit : ∀ y, ∫⁻ u : besselU0 ϱ T₁, χ (u.val * y) ∂besselU0Volume ϱ κ 1 = 1)
    (hw : Measurable w) (hw_inv : ∀ s ∈ besselS ϱ T₁, ∀ y, w (s * y) = w y) {Z : M}
    (hZ : Z ∈ Q) (hZ_cell : Z ∈ besselOpenCell ℂ ϱ) (hdisc : c ≤ gramDisc 1 Z) :
    ENNReal.ofReal (besselOpenCellConstant ϱ (Fintype.card κ) * c ^ (Fintype.card κ - 1)) *
        ∫⁻ q : ℚ₀, w (besselGramSection k Z * (q.1.val * splitInclusion ϱ 1 q.2)⁻¹)
          ∂(besselU0Volume ϱ κ 1).prod μ ≤
      ENNReal.ofReal (besselOpenCellConstant ϱ (Fintype.card κ) *
        gramDisc 1 Z ^ (Fintype.card κ - 1)) *
        ∫⁻ q' : ℚ₀, ∫⁻ q : ℚ₀,
          (fun y ↦ {y : unitaryGroupOf J | frameGram T₁ mat(y) ∈ Q}.indicator χ y * w y)
          (q'.1.val * splitInclusion ϱ 1 q'.2 * besselGramSection k Z *
          (q.1.val * splitInclusion ϱ 1 q.2)) ∂(besselU0Volume ϱ κ 1).prod μ
          ∂(besselU0Volume ϱ κ 1).prod μ := by
  have hS : MeasurableSet {y : unitaryGroupOf J | frameGram T₁ mat(y) ∈ Q} := by
    refine hQ.preimage (Continuous.measurable ?_)
    simp_rw [← frameColumns_gram]
    fun_prop
  have hjoint : Measurable fun p : ℚ₀ × ℚ₀ ↦
      (fun y ↦ {y : unitaryGroupOf J | frameGram T₁ mat(y) ∈ Q}.indicator χ y * w y)
        (p.1.1.val * splitInclusion ϱ 1 p.1.2 * besselGramSection k Z *
          (p.2.1.val * splitInclusion ϱ 1 p.2.2)) :=
    ((hχ.indicator hS).mul hw).comp (Continuous.measurable (by fun_prop))
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  have horbit (q : ℚ₀) := lintegral_indicator_mul_fixer_orbit k μ hχ hχ_orbit hw_inv hZ hZ_cell
    (mul_mem (besselU0_le_frameFixingSubgroup _ _ q.1.property)
      (splitInclusion_mem_frameFixingSubgroup q.2))
  -- Inversion on the fixer preserves `du dh`.
  have hinv := (measurePreserving_semidirectGraphAction_inv_inv_besselU0Volume_prod (ϱ := ϱ)
    (N := (1 : ℂ)) μ).lintegral_comp (hw.comp (Continuous.measurable (by fun_prop) :
      Measurable fun q : ℚ₀ ↦ besselGramSection k Z * (q.1.val * splitInclusion ϱ 1 q.2)))
  have hT_inv (q : ℚ₀) : ((besselU0 ϱ T₁).semidirectGraphAction (splitInclusion ϱ 1)
      splitInclusion_mem_normalizer_besselU0 q.2⁻¹ q.1⁻¹).val * splitInclusion ϱ 1 q.2⁻¹ =
        (q.1.val * splitInclusion ϱ 1 q.2)⁻¹ := by
    rw [Subgroup.semidirectGraphAction_apply_val, inv_mul_cancel_right, map_inv,
      _root_.mul_inv_rev, Subgroup.coe_inv]
  simp only [Function.comp_apply, hT_inv] at hinv
  simp only [horbit, ← hinv]
  have h0 := (besselOpenCellConstant_pos ϱ (Fintype.card κ)).le
  gcongr

/-- **Mean squares over a set of Gram matrices.** Let `Q` be a measurable set of complex
`n × n` matrices, each bounded in the open cell by `P` with `c ≤ gramDisc 1 Z` for some `c ≥ 0`, and
let `w ≥ 0` be measurable on `G = U(J)` and invariant under left translation by the Bessel subgroup.
For the Haar measure `μG` of `G` normalised by the Cayley measure, the integral over `Z ∈ Q` of
`besselOpenCellConstant * c ^ (|κ| - 1)` times the integral of `w(γ_Z (u ι(h))⁻¹)` over
`(u, h) ∈ U⁰ × U(κ)` is at most `(2 P²) ^ (2 n²)` times the integral of `w` over `U \ G`
(`μG.cosetMeasure`). -/
theorem lintegral_setLIntegral_besselGramSection_le {N : ℕ} (e : BesselIndex ϱ κ ≃ Fin N) (k : κ)
    (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {P c : ℝ} (hc : 0 ≤ c) {Q : Set M}
    (hQ : MeasurableSet Q) (hdisc : ∀ Z ∈ Q, c ≤ gramDisc 1 Z)
    (hcell : ∀ Z ∈ Q, Z.IsBoundedInCell P) {w : unitaryGroupOf J → ℝ≥0∞} (hw : Measurable w)
    (hw_inv : ∀ s ∈ besselS ϱ T₁, ∀ y, w (s * y) = w y)
    {μG : Measure (unitaryGroupOf J)} [μG.IsHaarMeasure]
    (hμG : μG = (ENNReal.ofReal (unitaryGroupVolume N))⁻¹ • cayleyMeasure J
      ((skewHermitianLebesgue N).map (reindexSkewAdjoint ℝ e.symm)))
    [MeasurableSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]
    [BorelSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))] :
    ∫⁻ Z in Q, ENNReal.ofReal (besselOpenCellConstant ϱ (Fintype.card κ) *
        c ^ (Fintype.card κ - 1)) *
        ∫⁻ q : ℚ₀, w (besselGramSection k Z * (q.1.val * splitInclusion ϱ 1 q.2)⁻¹)
          ∂(besselU0Volume ϱ κ 1).prod μ ≤
      ENNReal.ofReal ((2 * P ^ 2) ^ (2 * (ϱ + 1) ^ 2)) *
        ∫⁻ y, w y ∂μG.cosetMeasure (besselUVolume ϱ κ 1) (besselU ϱ T₁).subtype := by
  classical
  have := (isClosedEmbedding_val (isUnit_one : IsUnit (1 : Matrix κ κ ℂ))).locallyCompactSpace
  have := Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  let χ : unitaryGroupOf J → ℝ≥0∞ := (besselU0Volume ϱ κ 1).orbitCutoff
  have hχ := (besselU0Volume ϱ κ (1 : ℂ)).isOrbitCutoff_orbitCutoff (X := unitaryGroupOf J)
  have hχ_orbit (y : unitaryGroupOf J) :
      ∫⁻ u : besselU0 ϱ T₁, χ (u.val * y) ∂besselU0Volume ϱ κ 1 = 1 := hχ.lintegral_smul y
  let S : Set (unitaryGroupOf J) := {y | frameGram T₁ mat(y) ∈ Q}
  have hS : MeasurableSet S := by
    refine hQ.preimage (Continuous.measurable ?_)
    simp_rw [← frameColumns_gram]
    fun_prop
  have hf : Measurable fun y ↦ S.indicator χ y * w y := (hχ.measurable.indicator hS).mul hw
  have hsub : Q ⊆ besselOpenCell ℂ ϱ := fun Z hZ ↦ (isBoundedInCell_iff.1 (hcell Z hZ)).1
  calc
    _ ≤ _ := setLIntegral_mono' hQ fun Z hZ ↦ mul_lintegral_besselGramSection_inv_le k μ hc hQ
      hχ.measurable hχ_orbit hw hw_inv hZ (hsub hZ) (hdisc Z hZ)
    _ ≤ _ := lintegral_mono_set hsub
    _ ≤ ∫⁻ y, S.indicator χ y * w y ∂μG := by
      rw [hμG, lintegral_smul_measure, smul_eq_mul]
      exact lintegral_besselOpenCellConstant_mul_le e k μ hf
    _ ≤ 1 * _ * _ := by
      refine lintegral_mul_le_cosetMeasure_besselU_of_norm_frame_le (star_one ℂ) μG
        (hχ.measurable.indicator hS) hw (fun u hu y ↦ hw_inv u
          (besselU_le_partialUnitriangularSubgroup _ hu) y) (K := 1) (R := P ^ 2) (fun y ↦ ?_)
        fun y hy u hu huy a b ↦ ?_
      · exact (lintegral_mono fun u ↦ indicator_le_self _ χ _).trans_eq (hχ_orbit y)
      · exact (norm_apply_le_l2_opNorm (mat(u).submatrix besselFrame besselFrame) a b).trans
          (norm_submatrix_besselFrame_le_sq hu (hcell _ (show y ∈ S from
            mem_of_indicator_ne_zero hy)) (hcell _ (show u * y ∈ S from
              mem_of_indicator_ne_zero huy)))
    _ = _ := by rw [one_mul]

end TauCeti
