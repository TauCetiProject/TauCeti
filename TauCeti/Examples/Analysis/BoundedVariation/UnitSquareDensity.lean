/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.BlowUp
public import TauCeti.Examples.Analysis.BoundedVariation.QuarterDisc
public import TauCeti.MeasureTheory.Measure.Haar.HalfSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Check: densities of the unit square at a corner and at an edge

In the plane `ℂ`, let `s = (0, 1)²` be the open unit square
(`TauCeti.Examples.QuarterDisc.unitSquare`). These examples show that density `1/2` is special
to reduced-boundary points:

* at the corner `0` the density of `s` is `1/4` (`hasDensityAt_unitSquare_zero`): near `0` the
  square is the open quadrant `{0 < re, 0 < im}`, and the reflection `z ↦ -conj z` in the
  imaginary axis splits the upper half of each closed disc about `0` into two quadrants of equal
  area (`volume_quadrant_inter_closedBall`);
* so the corner is not a point of the reduced boundary (`zero_notMem_reducedBoundary_unitSquare`),
  where the density is `1/2` (`TauCeti.hasDensityAt_of_mem_reducedBoundary_of_two_le_finrank`);
* at the midpoint `1/2` of the bottom edge the density is `1/2`
  (`hasDensityAt_unitSquare_half`): near it the square is the upper half-plane, whose density
  is `TauCeti.hasDensityAt_setOf_inner_lt`.

Both densities pass from a model set to the square through
`TauCeti.HasDensityAt.congr_of_eventuallyEq`.
-/

public section

open Complex MeasureTheory Metric Set TopologicalSpace Filter
open scoped ENNReal Topology ComplexConjugate

namespace TauCeti.Examples.UnitSquareDensity

open TauCeti.Examples.QuarterDisc

/-- The open quadrant `{0 < re, 0 < im}`. -/
def quadrant : Set ℂ := {z | 0 < z.re ∧ 0 < z.im}

/-- `quadrant` is the open quadrant `{0 < re, 0 < im}`. -/
theorem quadrant_def : quadrant = {z | 0 < z.re ∧ 0 < z.im} :=
  (rfl)

/-- Membership in the open quadrant. -/
@[simp]
theorem mem_quadrant {z : ℂ} : z ∈ quadrant ↔ 0 < z.re ∧ 0 < z.im :=
  Iff.rfl

/-- The open upper half-plane is the strict half-space `{⟪z, -i⟫ < 0}`. -/
private theorem setOf_inner_neg_I_lt_zero : {z : ℂ | inner ℝ z (-I) < 0} = {z | 0 < z.im} := by
  ext z
  simp [Complex.inner]

/-- The real part is the inner product with `1`. -/
private theorem setOf_inner_one_eq_zero : {z : ℂ | inner ℝ z 1 = 0} = {z | z.re = 0} := by
  ext z
  simp [Complex.inner]

/-- **A quadrant of a disc about its corner has a quarter of its area.** -/
theorem volume_quadrant_inter_closedBall (r : ℝ) :
    volume (quadrant ∩ closedBall (0 : ℂ) r) = volume (closedBall (0 : ℂ) r) / 4 := by
  set B := closedBall (0 : ℂ) r
  set A := quadrant ∩ B
  -- the reflection `z ↦ -conj z` in the imaginary axis preserves area and the disc
  set ρ : ℂ → ℂ := fun z ↦ -conj z
  have hρ : MeasurePreserving ρ volume volume :=
    (Measure.measurePreserving_neg volume).comp conjLIE.measurePreserving
  set A' := ρ ⁻¹' A
  have hA : MeasurableSet A :=
    ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_const continuous_im)).measurableSet.inter measurableSet_closedBall
  have hAA' : volume A' = volume A := hρ.measure_preimage hA.nullMeasurableSet
  -- the upper half-disc is `A ∪ A'` up to the null segment on the imaginary axis
  have hhalf : volume ({z : ℂ | 0 < z.im} ∩ B) = volume B / 2 := by
    rw [← setOf_inner_neg_I_lt_zero]
    exact Measure.addHaar_setOf_inner_lt_inter_closedBall volume (neg_ne_zero.mpr I_ne_zero)
      (by simp)
  have hnull : volume {z : ℂ | z.re = 0} = 0 := by
    rw [← setOf_inner_one_eq_zero]
    exact Measure.addHaar_setOf_inner_eq volume one_ne_zero 0
  have hsplit : ({z : ℂ | 0 < z.im} ∩ B) \ {z | z.re = 0} = A ∪ A' := by
    ext z
    simp only [A, A', ρ, mem_quadrant, B, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_union,
      mem_preimage, mem_closedBall, dist_zero_right, neg_re, neg_im, conj_re, conj_im, norm_neg,
      Complex.norm_conj]
    constructor
    · rintro ⟨⟨him, hr⟩, hre⟩
      rcases lt_or_gt_of_ne hre with h | h
      · exact .inr ⟨⟨by linarith, by linarith⟩, hr⟩
      · exact .inl ⟨⟨h, him⟩, hr⟩
    · rintro (⟨⟨hre, him⟩, hr⟩ | ⟨⟨hre, him⟩, hr⟩)
      · exact ⟨⟨him, hr⟩, hre.ne'⟩
      · exact ⟨⟨by linarith, hr⟩, by linarith⟩
  have hdisj : Disjoint A A' := by
    rw [disjoint_left]
    rintro z ⟨⟨hre, -⟩, -⟩ ⟨⟨hre', -⟩, -⟩
    simp only [ρ, neg_re, conj_re] at hre'
    linarith
  have h2 : volume A + volume A = volume B / 2 := by
    rw [← hhalf, ← measure_sdiff_null (s := {z : ℂ | 0 < z.im} ∩ B) hnull, hsplit,
      measure_union hdisj (hA.preimage hρ.measurable), hAA']
  rw [← two_mul, ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top, ← mul_assoc] at h2
  rw [ENNReal.eq_div_iff (by norm_num) (by norm_num), ← h2]
  norm_num

/-- **The density of the open quadrant at its corner is `1/4`.** -/
theorem hasDensityAt_quadrant_zero : HasDensityAt volume quadrant 0 (1 / 4) := by
  refine hasDensityAt_iff.2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_measure_closedBall_ne_zero_ne_top volume (0 : ℂ)] with r hμ
  rw [volume_quadrant_inter_closedBall, ENNReal.div_right_comm, ENNReal.div_self hμ.1 hμ.2]

/-- **The density of the unit square at its corner is `1/4`.** -/
theorem hasDensityAt_unitSquare_zero : HasDensityAt volume unitSquare 0 (1 / 4) := by
  refine hasDensityAt_quadrant_zero.congr_of_eventuallyEq (eventuallyEqSet_iff.2 ?_)
  filter_upwards [closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  exact mem_quadrant.trans (mem_unitSquare_iff_of_norm_le (mem_closedBall_zero_iff.1 hz)).symm

/-- **The corner of the unit square is not a point of its reduced boundary**: there the density
is `1/4`, while points of the reduced boundary have density `1/2`. -/
theorem zero_notMem_reducedBoundary_unitSquare : (0 : ℂ) ∉ reducedBoundary volume ⊤ unitSquare := by
  intro h
  have h2 := hasDensityAt_of_mem_reducedBoundary_of_two_le_finrank
    (by simp [Complex.finrank_real_complex]) h
  have h4 := hasDensityAt_unitSquare_zero
  have := h4.unique h2
  norm_num [ENNReal.div_eq_inv_mul] at this

/-- **The density of the unit square at the midpoint of an edge is `1/2`.** -/
theorem hasDensityAt_unitSquare_half : HasDensityAt volume unitSquare (1 / 2 : ℂ) (1 / 2) := by
  have h := hasDensityAt_setOf_inner_lt (μ := volume) (neg_ne_zero.mpr I_ne_zero)
    (x := (1 / 2 : ℂ)) (c := 0) (by simp [Complex.inner])
  rw [setOf_inner_neg_I_lt_zero] at h
  refine h.congr_of_eventuallyEq (eventuallyEqSet_iff.2 ?_)
  filter_upwards [ball_mem_nhds (1 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  rw [mem_ball, dist_eq_norm] at hz
  have h1 := abs_lt.mp ((abs_re_le_norm _).trans_lt hz)
  have h2 := abs_lt.mp ((abs_im_le_norm _).trans_lt hz)
  simp only [sub_re, sub_im, div_ofNat_re, div_ofNat_im, one_re, one_im] at h1 h2
  simp only [mem_unitSquare, mem_Ioo]
  constructor
  · exact fun him => ⟨⟨by linarith, by linarith⟩, him, by linarith⟩
  · exact fun h => h.2.1

end TauCeti.Examples.UnitSquareDensity
