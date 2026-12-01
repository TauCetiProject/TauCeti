/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.PieriCone
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Basic
import Mathlib.Algebra.Field.GeomSum
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Index

/-!
# The complete flag index in the Pieri volume formula

In exponent coordinates, the Pieri region of a Frobenius cycle occupies the fraction
of each degree slab given by the reciprocal of the complete flag index. The index is
in the general linear group of the source local ring; lower triangularity is expressed
by using the order dual `(Fin k)ᵒᵈ` for both rows and columns.

This identifies the flag factor used in `New.FrobeniusCycle.index_mul_finrank_defectConditions_le`
in `New/UpperBound/ElementaryDivisors/DefectCount.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/DefectCount.lean
-/

public section

open MeasureTheory Set Finset

namespace TauCeti.FrobeniusCycle

/-- Multiplying the volume of the step-image of the Pieri cone in a degree slab by the
index of the lower-triangular Iwahori recovers the volume of the full slab. -/
theorem index_iwahori_mul_volume_real_inter_degreeSlab
    {W : Type*} [CommRing W] [IsLocalRing W] {R : Type*} [CommRing R] {N k : ℕ}
    (T : FrobeniusCycle W R N) (D : ZMod N → ℝ) :
    letI := T.neZero
    ((iwahori (Fin k)ᵒᵈ W).index : ℝ) *
      volume.real (pieriStepMap T.isEven (T.P : ℝ) 1 '' pieriCone T.isEven T.P ∩ degreeSlab k D) =
        volume.real (degreeSlab k D) := by
  have := T.neZero
  have := T.finite_residueField
  have hP₀ : 1 < T.P := lt_of_lt_of_le (by decide) T.five_le_P
  have hP : 1 < (T.P : ℝ) := by exact_mod_cast hP₀
  have hq : (T.P : ℝ) ^ N ≠ 1 := (one_lt_pow₀ hP (NeZero.ne N)).ne'
  have hindex : ((iwahori (Fin k)ᵒᵈ W).index : ℝ) =
      ∏ i : Fin k, (((T.P : ℝ) ^ N) ^ (i.val + 1) - 1) / ((T.P : ℝ) ^ N - 1) := by
    rw [index_iwahori_eq_prod_geom_sum]
    simp only [Fintype.card_orderDual, Fintype.card_fin, T.card_residueField_eq_q, T.q_def,
      Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Fin.prod_univ_eq_prod_range,
      geom_sum_eq hq]
  let f := pieriStepMap (k := k) T.isEven (T.P : ℝ) 1
  have hPabs : |(T.P : ℝ)| ≠ 1 := by
    simpa only [abs_of_pos (zero_lt_one.trans hP)] using hP.ne'
  have hdet : IsUnit f.det := isUnit_iff_ne_zero.mpr (det_pieriStepMap_ne_zero T.isEven hPabs 1)
  have hinj : Function.Injective f := by
    simpa only [← LinearEquiv.coe_coe, LinearMap.coe_equivOfIsUnitDet] using
      (f.equivOfIsUnitDet hdet).injective
  rw [hindex]
  exact prod_mul_volume_real_inter_degreeSlab hP D (hinj.preimage_image _)

end TauCeti.FrobeniusCycle
