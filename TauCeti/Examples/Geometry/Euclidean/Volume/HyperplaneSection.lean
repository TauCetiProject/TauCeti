/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Volume.HyperplaneSection
import TauCeti.MeasureTheory.Constructions.PiLp

/-!
# The central section of the cube by a coordinate hyperplane

Let `X` be uniformly distributed on the cube `[-1/2, 1/2]ⁿ` in `ℝⁿ`. Its coordinate `X i` is
uniformly distributed on `[-1/2, 1/2]`, so the indicator of this interval is a density of `X i`. It
is continuous at `0`, with value `1`. By the identification of hyperplane sections with marginal
densities, the section of the cube by the hyperplane `{x | x i = 0}` has `(n - 1)`-dimensional
volume `1`. This tests the normalization of `μHE[n - 1]`: the unnormalized Hausdorff measure
`μH[n - 1]` of the section is different for `n ≥ 3`.
-/

public section

open MeasureTheory Module Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.Examples.HyperplaneSection

variable {ι : Type*} [Fintype ι]

/-- The central section of the cube `[-1/2, 1/2]^ι` by a coordinate hyperplane has volume `1`. -/
theorem euclideanHausdorffMeasure_cube_inter_hyperplane_eq_one [DecidableEq ι] (i : ι) :
    μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1]
      ({x : EuclideanSpace ℝ ι | ∀ j, x j ∈ Icc (-(1 / 2) : ℝ) (1 / 2)} ∩
        {x | ⟪x, EuclideanSpace.single i 1⟫ = 0}) = 1 := by
  set s := {x : EuclideanSpace ℝ ι | ∀ j, x j ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}
  have hs : Convex ℝ s := by
    intro x hx y hy a b ha hb hab j
    exact convex_Icc (-(1 / 2) : ℝ) (1 / 2) (hx j) (hy j) ha hb hab
  -- The `i`-th coordinate maps Lebesgue measure on the cube to Lebesgue measure on `[-1/2, 1/2]`.
  have hmp := PiLp.measurePreserving_apply_restrict_map_toLp_pi (p := 2) (fun _ : ι ↦ volume)
    (t := fun _ ↦ Icc (-(1 / 2) : ℝ) (1 / 2)) (i := i)
    fun _ _ ↦ by rw [Real.volume_Icc]; norm_num
  rw [← volume_pi, (PiLp.volume_preserving_toLp ι).map_eq] at hmp
  have hvol : volume s = 1 := by
    have h := hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
    simp only [preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc] at h
    rw [h]
    norm_num
  have h0 : (0 : EuclideanSpace ℝ ι) ∈ interior s := by
    refine mem_interior.2 ⟨{x | ∀ j, x j ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)},
      fun x hx j ↦ Ioo_subset_Icc_self (hx j), ?_, fun j ↦ by simp⟩
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (by fun_prop)
  have hX : pdf.IsUniform id s volume[|s] := HasLaw.id
  -- The indicator of `[-1/2, 1/2]` is a density of the `i`-th coordinate.
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ ι ↦ ⟪id x, EuclideanSpace.single i 1⟫)
      (volume.withDensity ((Icc (-(1 / 2) : ℝ) (1 / 2)).indicator 1)) volume[|s] := by
    rw [withDensity_indicator_one measurableSet_Icc, ProbabilityTheory.cond, hvol, inv_one,
      one_smul]
    simpa [s, EuclideanSpace.inner_single_right] using hmp.hasLaw
  have hmem : Icc (-(1 / 2) : ℝ) (1 / 2) ∈ nhds 0 := Icc_mem_nhds (by norm_num) (by norm_num)
  have hcont : ContinuousAt ((Icc (-(1 / 2) : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ≥0∞)) 0 :=
    (continuousAt_const (y := (1 : ℝ≥0∞))).congr <|
      Filter.mem_of_superset hmem fun t ht ↦ (indicator_of_mem ht 1).symm
  have h := hs.eq_inv_mul_euclideanHausdorffMeasure_of_hasLaw_inner (by simp) hX
    (measurable_one.indicator measurableSet_Icc).aemeasurable hlaw h0 (by simpa using hcont)
  simpa [hvol] using h.symm

end TauCeti.Examples.HyperplaneSection
