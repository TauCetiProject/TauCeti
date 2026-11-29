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
(`TauCeti.Examples.QuarterDisc.unitSquare`). This is the third Check of the blow-up at
reduced-boundary points:

* at the corner `0` the density of `s` is `1/4` (`hasDensityAt_unitSquare_zero`): near `0` the
  square is the open quadrant `{0 < re, 0 < im}`, and the reflection `z ↦ -conj z` in the
  imaginary axis splits the upper half of each closed disc about `0` into two quadrants of equal
  area (`volume_quadrant_inter_closedBall`);
* so the corner is not a point of the reduced boundary (`zero_notMem_reducedBoundary_unitSquare`),
  where the density is `1/2` (`TauCeti.hasDensityAt_of_mem_reducedBoundary`);
* at the midpoint `1/2` of the bottom edge the density is `1/2`
  (`hasDensityAt_unitSquare_half`): near it the square is the upper half-plane.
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
    simp only [A, A', ρ, quadrant, B, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_union,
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
  have h2' : volume A = volume B / 2 / 2 := by
    rw [← h2, ← two_mul, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  rw [h2', div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
    ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

/-- The ratio `μ(s ∩ closedBall x r) / μ(closedBall x r)` is eventually the constant `d` when
`μ(s ∩ closedBall x r) = μ(closedBall x r) * d` for all small `r > 0`. -/
private theorem hasDensityAt_of_eventually_eq {s : Set ℂ} {x : ℂ} {d : ℝ≥0∞}
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), volume (s ∩ closedBall x r) = volume (closedBall x r) * d) :
    HasDensityAt volume s x d := by
  refine hasDensityAt_iff.mpr (tendsto_const_nhds.congr' ?_)
  filter_upwards [h, self_mem_nhdsWithin] with r hr hr0
  have h0 : volume (closedBall x r) ≠ 0 := (measure_closedBall_pos volume x hr0).ne'
  have htop : volume (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
  rw [hr, mul_comm, ENNReal.mul_div_cancel_right h0 htop]

/-- **The density of the unit square at its corner is `1/4`.** -/
theorem hasDensityAt_unitSquare_zero : HasDensityAt volume unitSquare 0 (1 / 4) := by
  refine hasDensityAt_of_eventually_eq ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
  have hsq : unitSquare ∩ closedBall 0 r = quadrant ∩ closedBall 0 r := by
    ext z
    simp only [mem_unitSquare, quadrant, mem_inter_iff, mem_Ioo, mem_ofPred_eq,
      mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, h2, -⟩, hz⟩
      exact ⟨⟨h1, h2⟩, hz⟩
    · rintro ⟨⟨h1, h2⟩, hz⟩
      have hz1 : ‖z‖ < 1 := hz.trans_lt hr.2
      exact ⟨⟨⟨h1, (le_abs_self _).trans_lt ((abs_re_le_norm z).trans_lt hz1)⟩, h2,
        (le_abs_self _).trans_lt ((abs_im_le_norm z).trans_lt hz1)⟩, hz⟩
  rw [hsq, volume_quadrant_inter_closedBall, ENNReal.div_eq_inv_mul, mul_comm, one_div]

/-- **The corner of the unit square is not a point of its reduced boundary**: there the density
is `1/4`, while points of the reduced boundary have density `1/2`. -/
theorem zero_notMem_reducedBoundary_unitSquare : (0 : ℂ) ∉ reducedBoundary volume ⊤ unitSquare := by
  intro h
  have h2 := hasDensityAt_of_mem_reducedBoundary (by simp [Complex.finrank_real_complex]) h
  have h4 := hasDensityAt_unitSquare_zero
  have := h4.unique h2
  norm_num [ENNReal.div_eq_inv_mul] at this

/-- **The density of the unit square at the midpoint of an edge is `1/2`.** -/
theorem hasDensityAt_unitSquare_half : HasDensityAt volume unitSquare (1 / 2 : ℂ) (1 / 2) := by
  refine hasDensityAt_of_eventually_eq ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
  have hsq : unitSquare ∩ closedBall (1 / 2) r = {z : ℂ | 0 < z.im} ∩ closedBall (1 / 2) r := by
    ext z
    simp only [mem_unitSquare, mem_inter_iff, mem_Ioo, mem_ofPred_eq, mem_closedBall]
    have hre : |z.re - 1 / 2| ≤ dist z (1 / 2) := by
      rw [dist_eq_norm]; simpa using abs_re_le_norm (z - 1 / 2)
    have him : |z.im| ≤ dist z (1 / 2) := by
      rw [dist_eq_norm]; simpa using abs_im_le_norm (z - 1 / 2)
    constructor
    · rintro ⟨⟨-, h2, -⟩, hz⟩
      exact ⟨h2, hz⟩
    · rintro ⟨h2, hz⟩
      have h1 := abs_lt.mp (hre.trans_lt (hz.trans_lt hr.2))
      have h3 := abs_lt.mp (him.trans_lt (hz.trans_lt hr.2))
      exact ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2, by linarith [h3.2]⟩, hz⟩
  rw [hsq, ← setOf_inner_neg_I_lt_zero, Measure.addHaar_setOf_inner_lt_inter_closedBall volume
    (neg_ne_zero.mpr I_ne_zero) (by simp [Complex.inner]), ENNReal.div_eq_inv_mul, mul_comm]
  norm_num

end TauCeti.Examples.UnitSquareDensity
