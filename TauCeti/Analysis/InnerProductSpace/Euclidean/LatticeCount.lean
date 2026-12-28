/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Counting integer points in Euclidean balls

The number of integer vectors of Euclidean norm at most `R`, divided by `R ^ d`, tends
to the volume of the Euclidean unit ball. This gives the leading coefficient when counting
Fourier frequencies on a torus by length. We apply Mathlib's
`ZLattice.covolume.tendsto_card_le_div'` to the integer span of the standard orthonormal basis.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace TauCeti

/-- The points with integer coordinates are the integer span of the standard basis. -/
theorem range_latticePoint {ι : Type*} [Fintype ι] :
    range (latticePoint (ι := ι)) =
      (Submodule.span ℤ (range (EuclideanSpace.basisFun ι ℝ).toBasis) :
        Set (EuclideanSpace ℝ ι)) := by
  ext x
  rw [SetLike.mem_coe, (EuclideanSpace.basisFun ι ℝ).toBasis.mem_span_iff_repr_mem ℤ]
  simp [PiLp.ext_iff, Classical.skolem]

/-- The leading coefficient of the number of integer points in expanding Euclidean balls
is the volume of the unit ball. -/
theorem tendsto_ncard_norm_latticePoint_le_div_pow (ι : Type*) [Fintype ι] :
    Tendsto (fun R : ℝ ↦ ({k : ι → ℤ | ‖latticePoint k‖ ≤ R}.ncard : ℝ) / R ^ Fintype.card ι)
      atTop (𝓝 (volume.real (ball (0 : EuclideanSpace ℝ ι) 1))) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hball := (nonempty_ball.2 one_pos :
      (ball (0 : EuclideanSpace ℝ ι) 1).Nonempty)
    simp [measureReal_def, volume_eq_one_of_subsingleton hball, Subsingleton.elim
      (latticePoint (ι := ι)) (fun _ ↦ 0), hR]
  | inr h =>
    let b := EuclideanSpace.basisFun ι ℝ
    let L := Submodule.span ℤ (range b.toBasis)
    have hcov : ZLattice.covolume L = 1 := by
      rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
        (ZSpan.isAddFundamentalDomain b.toBasis volume), b.volume_real_fundamentalDomain]
    have hn := Fintype.card_ne_zero (α := ι)
    have hball (R : ℝ) (hR : 0 ≤ R) :
        {x : EuclideanSpace ℝ ι | x ∈ univ ∧ ‖x‖ ^ Fintype.card ι ≤ R ^ Fintype.card ι} =
          closedBall 0 R := by
      ext x
      simp [pow_le_pow_iff_left₀ (norm_nonneg x) hR hn]
    have hunit := hball 1 zero_le_one
    rw [one_pow] at hunit
    have key := ZLattice.covolume.tendsto_card_le_div' L (X := univ)
      (F := fun x ↦ ‖x‖ ^ Fintype.card ι) (fun _ _ _ _ ↦ mem_univ _)
      (fun x r hr ↦ by rw [finrank_euclideanSpace, norm_smul, Real.norm_of_nonneg hr, mul_pow])
      (hunit ▸ isBounded_closedBall) (hunit ▸ measurableSet_closedBall)
      (hunit ▸ (convex_closedBall _ _).addHaar_frontier volume)
    rw [hunit, hcov, div_one, measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball] at key
    refine (key.comp (tendsto_pow_atTop hn)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [Function.comp_apply, hball R hR, Nat.card_coe_set_eq, ← range_latticePoint]
    rw [← Set.image_preimage_eq_inter_range, ncard_image_of_injective _ latticePoint_injective]
    simp [Set.preimage, mem_closedBall]

end TauCeti
