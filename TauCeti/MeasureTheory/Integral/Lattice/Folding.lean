/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints
import TauCeti.Analysis.Fourier.Torus.Projection
import TauCeti.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Folding integrals onto a cell of a cubic lattice

For `c ≠ 0` the translates of a half-open cube of side `|c|` by the points `c • latticePoint j`,
`j : ι → ℤ`, tile `EuclideanSpace ℝ ι`, so an integral over the whole space is the integral over
the cube of the sum over the translates. In particular an integrable function is summable over the
translates of almost every point.

For `c = 1` the cube is explicit:
`TauCeti.UnitAddTorus.lintegral_eq_setLIntegral_tsum_add_latticePoint`.

## Main results

* `TauCeti.exists_lintegral_eq_setLIntegral_tsum_add_smul_latticePoint`: folding onto a cell of
  `c • ℤ^ι`, for `c ≠ 0`.
* `TauCeti.ae_summable_comp_add_smul_latticePoint`: an integrable function is summable over
  the translates `ω + c • latticePoint j` of almost every `ω`.
* `TauCeti.setLIntegral_tsum_add_le_lintegral`: if countably many translates of a measurable set are
  pairwise disjoint, the integral over the set of the sum over the translates is at most the
  integral over the whole space, for a right invariant measure on a group.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} {c : ℝ} [Fintype ι]

/-- **Folding onto a cell of the lattice `c • ℤ^ι`.** For `c ≠ 0` there is a measurable cell `s` of
the lattice `c • ℤ^ι` such that the integral over the whole space of every almost everywhere
measurable `φ ≥ 0` is the integral over `s` of the sum of `φ` over the translates
`ω + c • latticePoint j`. -/
theorem exists_lintegral_eq_setLIntegral_tsum_add_smul_latticePoint (hc : c ≠ 0) :
    ∃ s : Set (EuclideanSpace ℝ ι), MeasurableSet s ∧
      ∀ φ : EuclideanSpace ℝ ι → ℝ≥0∞, AEMeasurable φ →
        ∫⁻ ω, φ ω = ∫⁻ ω in s, ∑' j, φ (ω + c • latticePoint j) := by
  set cube := {v : EuclideanSpace ℝ ι | ∀ i, v i ∈ Ioc (0 : ℝ) 1}
  have hcube : MeasurableSet cube := PiLp.measurableSet_setOf_forall_mem fun _ ↦ measurableSet_Ioc
  have hs : MeasurableSet ((c⁻¹ • ·) ⁻¹' cube) := hcube.preimage (measurable_const_smul _)
  refine ⟨(c⁻¹ • ·) ⁻¹' cube, hs, fun φ hφ ↦ ?_⟩
  -- Dilate by `c` and fold onto the unit cube.
  have hdil (g : EuclideanSpace ℝ ι → ℝ≥0∞) := Measure.lintegral_comp_inv_smul volume
    (fun v ↦ g (c • v)) hc
  simp only [smul_inv_smul₀ hc] at hdil
  have hφc : AEMeasurable fun v ↦ φ (c • v) :=
    hφ.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hc)
  rw [← lintegral_indicator hs, hdil φ, hdil (indicator _ _),
    UnitAddTorus.lintegral_eq_setLIntegral_tsum_add_latticePoint hφc, ← lintegral_indicator hcube]
  congr 1
  refine lintegral_congr fun v ↦ ?_
  simp only [indicator, mem_preimage, inv_smul_smul₀ hc, smul_add, cube]

/-- For `c ≠ 0` an integrable function is summable over the translates `ω + c • latticePoint j`,
`j : ι → ℤ`, of almost every point `ω`. -/
theorem ae_summable_comp_add_smul_latticePoint (hc : c ≠ 0) {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E]
    {ψ : EuclideanSpace ℝ ι → E} (hψ : Integrable ψ) :
    ∀ᵐ ω, Summable fun j ↦ ψ (ω + c • latticePoint j) := by
  obtain ⟨s, -, hfold⟩ := exists_lintegral_eq_setLIntegral_tsum_add_smul_latticePoint (ι := ι) hc
  set Φ := fun ω ↦ ∑' j, ENNReal.ofReal ‖ψ (ω + c • latticePoint j)‖
  have hΦm : AEMeasurable Φ := AEMeasurable.tsum fun j ↦
    (hψ.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_right volume _)).norm.aemeasurable.ennreal_ofReal
  have hper (ω : EuclideanSpace ℝ ι) (k : ι → ℤ) : Φ (ω + c • latticePoint k) = Φ ω :=
    tsum_add_smul_latticePoint (fun v ↦ ENNReal.ofReal ‖ψ v‖) ω k
  -- `Φ` has finite integral over the cell, and the set where it is infinite is periodic.
  have hs : ∀ᵐ ω ∂volume.restrict s, Φ ω < ∞ := ae_lt_top' hΦm.restrict <| by
    rw [← hfold _ hψ.aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal]
    exact hψ.norm.lintegral_lt_top.ne
  have hnull : volume {ω | Φ ω = ∞} = 0 := by
    have hm : NullMeasurableSet {ω | Φ ω = ∞} := hΦm.nullMeasurable (measurableSet_singleton ∞)
    rw [← lintegral_indicator_one₀ hm,
      hfold ({ω | Φ ω = ∞}.indicator 1) (aemeasurable_one.indicator₀ hm)]
    refine (lintegral_congr_ae (hs.mono fun ω hω ↦ ?_)).trans lintegral_zero
    refine tsum_eq_zero_iff.2 fun j ↦ indicator_of_notMem ?_ _
    simpa only [mem_ofPred_eq, hper] using hω.ne
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
  refine Summable.of_norm ?_
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal (f := fun j ↦
    ENNReal.ofReal ‖ψ (ω + c • latticePoint j)‖) hω

/-- **Packing.** If the translates of a measurable set `s` by the vectors `v k`, for `k` in a
countable type, are pairwise disjoint, then the integral over `s` of the sum of `φ ≥ 0` over these
translates is at most the integral of `φ` over the whole space. -/
theorem setLIntegral_tsum_add_le_lintegral {G κ : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] {μ : Measure G} [μ.IsAddRightInvariant] [Countable κ] {s : Set G}
    (hs : MeasurableSet s) {v : κ → G}
    (hd : Pairwise fun k l ↦ Disjoint ((· + v k) '' s) ((· + v l) '' s)) {φ : G → ℝ≥0∞}
    (hφ : AEMeasurable φ μ) :
    ∫⁻ x in s, ∑' k, φ (x + v k) ∂μ ≤ ∫⁻ x, φ x ∂μ := by
  have hemb (k : κ) : MeasurableEmbedding (· + v k) := measurableEmbedding_addRight (v k)
  have hpres (k : κ) := measurePreserving_add_right μ (v k)
  have hm (k : κ) : AEMeasurable (fun x ↦ φ (x + v k)) (μ.restrict s) :=
    (hφ.comp_quasiMeasurePreserving (hpres k).quasiMeasurePreserving).restrict
  rw [lintegral_tsum hm]
  simp_rw [fun k ↦ (hpres k).setLIntegral_comp_emb (hemb k) φ s]
  rw [← lintegral_iUnion (fun k ↦ (hemb k).measurableSet_image.2 hs) hd]
  exact setLIntegral_le_lintegral _ _

end TauCeti
